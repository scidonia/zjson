/-
Concrete witnesses: every precondition split, every call site, the abstract
tape relation, and both writer projections are instantiated at concrete
memories, argument records and phase states, so no statement of this item is
hypothesis-free.

The memory below marks the bytes of a two-entry escape table, so the
sortedness and cursor clauses are exercised rather than made vacuously true by
an empty table. The scalar site uses its own one-byte memory so its input
length can stay `1`.
-/
import Zjson.ParserProof.Consume.ExternPost
import Zjson.ParserProof.Consume.WriterProjection
import Zjson.Writer.Callers.Witness

namespace Zjson.ParserProof.Consume

open Zjson.Core
open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.Semantics.Model
open Zjson.Writer
open Zjson.Writer.Callers
open Zjson.JsonSurface.Writer (packedWord writerHeap writerRecDesc writerCountDesc)

/-! ## Memories and phase states -/

/-- Every access is permitted; the bytes of the two-entry escape table at `300`
are `1`. -/
def witnessMem : Mem :=
  { byte := fun i => if 300 ≤ i ∧ i < 308 then 1 else 0
    readable := fun _ => True
    writable := fun _ => True }

/-- Every access is permitted; only byte `300` is `1`, so the scalar site's
entry reads `1` while its input length stays `1`. -/
def gapWitnessMem : Mem :=
  { byte := fun i => if i = 300 then 1 else 0
    readable := fun _ => True
    writable := fun _ => True }

/-- A four-byte document and window with an empty tape. -/
def witnessState : PhaseState :=
  { doc := [0x31, 0x32, 0x33, 0x34]
    win := [0x31, 0x32, 0x33, 0x34]
    scratch := []
    tape := []
    count := 0
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

/-- Four input bytes, a twelve-entry staging array, and a two-entry escape
table. -/
def witnessInput : PhaseInput :=
  { n := 4
    ep := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    xp := [1, 1]
    nxp := 2
    depthLimit := 520 }

def witnessPre : PhasePre witnessInput witnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

/-- A one-byte input, a nine-entry staging array, and a one-entry escape
table. -/
def witnessScalarBase : PhaseInput :=
  { n := 1
    ep := [1, 1, 1, 1, 1, 1, 1, 1, 1]
    xp := [1]
    nxp := 1
    depthLimit := 520 }

/-- A scalar at position `0` whose entry end is `1`. -/
def witnessScalarInput : ScalarInput :=
  { base := witnessScalarBase, p := 0, ip := 1, k := 0 }

def witnessScalarState : PhaseState :=
  { doc := [0x31]
    win := [0x31]
    scratch := []
    tape := []
    count := 0
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

def witnessScalarPhasePre : PhasePre witnessScalarBase witnessScalarState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

def witnessScalarPre : scalarAtContract.pre witnessScalarInput witnessScalarState :=
  ⟨witnessScalarPhasePre, by decide, by decide, by decide, by decide⟩

/-- The `walkBody` input shared by the four body sites; `close = 2` and
`quote = 0` give a body length of one. -/
def witnessBodyInput : BodyInput :=
  { base := witnessInput, quote := 0, close := 2, isKey := false }

def witnessBodyPre : walkBodyContract.pre witnessBodyInput witnessState :=
  ⟨witnessPre, by decide, by decide⟩

/-! ## `walkBody` sites -/

def witnessValidateBodyArgs : ValidateBodyArgs :=
  { win := 100, quote := 0, close := 2, xp := 300, xj := 208, nxp := 2,
    reason := 216, off := 224 }

def witnessValidateBodyMemPre :
    ValidateBodyMemPre witnessMem witnessValidateBodyArgs := by
  refine ⟨trivial, trivial, ⟨⟨75, by decide⟩, ⟨2, by decide⟩⟩, ?_,
    by decide, ?_, trivial, trivial, trivial, trivial,
    ⟨⟨26, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨54, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨28, by decide⟩, ⟨1, by decide⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hj2 : j < 2 := hj
    have hi : i = 0 := by omega
    have hj1 : j = 1 := by omega
    rw [hi, hj1]
    decide
  · intro k hk hk2
    have hk2' : k < 2 := hk2
    have h0 : witnessMem.word64 witnessValidateBodyArgs.xj = 0 := by decide
    rw [h0] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> decide
  · refine ⟨?_, ?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl
      unfold Region.disjoint
      decide
    · intro s hs
      simp only [List.mem_nil_iff] at hs
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)

def validateBodySite : ValidateBodySite witnessBodyInput :=
  { mem := witnessMem
    arg := witnessValidateBodyArgs
    quoteEq := rfl
    closeEq := rfl
    call := ⟨308, "walkBody", "llzig_validate_body"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    callLine := rfl
    memPre := witnessValidateBodyMemPre }

def witnessBodyScanArgs : BodyScanArgs :=
  { p := 101, n := 1, nc := 208, sur := 216 }

def witnessBodyScanMemPre : BodyScanMemPre witnessMem witnessBodyScanArgs := by
  refine ⟨trivial, trivial, trivial,
    ⟨⟨26, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨27, by decide⟩, ⟨1, by decide⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl
      unfold Region.disjoint
      decide
    · intro s hs
      simp only [List.mem_nil_iff] at hs
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl
    unfold Region.disjoint
    decide
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl
    unfold Region.disjoint
    decide

def bodyScanSite : BodyScanSite witnessBodyInput :=
  { mem := witnessMem
    arg := witnessBodyScanArgs
    nEq := rfl
    call := ⟨319, "walkBody", "llzig_body_scan"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 319
    lineEq := rfl
    memPre := witnessBodyScanMemPre }

def bodyScanSite₂ : BodyScanSite witnessBodyInput :=
  { mem := witnessMem
    arg := witnessBodyScanArgs
    nEq := rfl
    call := ⟨366, "walkBody", "llzig_body_scan"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 366
    lineEq := rfl
    memPre := witnessBodyScanMemPre }

def bodyScanSite₃ : BodyScanSite witnessBodyInput :=
  { mem := witnessMem
    arg := witnessBodyScanArgs
    nEq := rfl
    call := ⟨391, "walkBody", "llzig_body_scan"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 391
    lineEq := rfl
    memPre := witnessBodyScanMemPre }

def witnessStringBodyArgs : StringBodyArgs :=
  { base := 100, n := 4, p := 101, len := 1, dst := 0, outn := 400,
    xp := 300, xj := 408, nxp := 2, errOff := 416, quote := 0, close := 2 }

def witnessStringBodyMemPre :
    StringBodyMemPre witnessMem witnessStringBodyArgs := by
  refine ⟨trivial, trivial, trivial, ⟨⟨75, by decide⟩, ⟨2, by decide⟩⟩, ?_,
    by decide, ?_, by decide, trivial, trivial, trivial, trivial,
    ⟨⟨50, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨51, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨52, by decide⟩, ⟨1, by decide⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hj2 : j < 2 := hj
    have hi : i = 0 := by omega
    have hj1 : j = 1 := by omega
    rw [hi, hj1]
    decide
  · intro k hk hk2
    have hk2' : k < 2 := hk2
    have h0 : witnessMem.word64 witnessStringBodyArgs.xj = 0 := by decide
    rw [h0] at hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> decide
  · unfold Region.disjoint
    decide
  · unfold Region.disjoint
    decide
  · refine ⟨?_, ?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl
      unfold Region.disjoint
      decide
    · intro s hs
      simp only [List.mem_nil_iff] at hs
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (unfold Region.disjoint; decide)

def stringBodySite : StringBodySite witnessBodyInput :=
  { mem := witnessMem
    arg := witnessStringBodyArgs
    quoteEq := rfl
    closeEq := rfl
    nEq := rfl
    geom := by unfold StringBodyGeomPre; decide
    call := ⟨347, "walkBody", "llzig_string_body"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    callLine := rfl
    memPre := witnessStringBodyMemPre }

def witnessSourceOffsetArgs : SourceOffsetArgs :=
  { b := 100, n := 4, quote := 0, close := 2, d := 0, decodedLen := 0,
    sourceOf := fun _ => 1 }

def witnessSourceOffsetMemPre :
    SourceOffsetMemPre witnessMem witnessSourceOffsetArgs :=
  ⟨trivial, by
    intro i hi
    have hz : witnessSourceOffsetArgs.decodedLen = 0 := rfl
    rw [hz] at hi
    exact absurd hi (by omega)⟩

def sourceOffsetSite : SourceOffsetSite witnessBodyInput :=
  { mem := witnessMem
    arg := witnessSourceOffsetArgs
    quoteEq := rfl
    closeEq := rfl
    nEq := rfl
    call := ⟨373, "walkBody", "llzig_source_offset"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    callLine := rfl
    memPre := witnessSourceOffsetMemPre }

/-! ## The `scalarAt` site -/

def witnessGapRecoverArgs : GapRecoverArgs :=
  { b := 100, n := 1, ix := 300, nix := 2 ^ 64 - 1, k := 0, pos := 0,
    hasErr := 208, errOff := 216, ixLen := 9 }

def witnessGapRecoverEntryPre :
    GapRecoverEntryPre gapWitnessMem witnessGapRecoverArgs := by
  unfold GapRecoverEntryPre
  decide

def witnessGapRecoverMemPre :
    GapRecoverMemPre gapWitnessMem witnessGapRecoverArgs := by
  refine ⟨trivial, trivial, trivial, trivial,
    ⟨⟨52, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨27, by decide⟩, ⟨1, by decide⟩⟩,
    ⟨⟨75, by decide⟩, ⟨9, by decide⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl
      unfold Region.disjoint
      decide
    · intro s hs
      simp only [List.mem_nil_iff] at hs
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)
  · intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> (unfold Region.disjoint; decide)

def gapRecoverSite : GapRecoverSite witnessScalarInput :=
  { mem := gapWitnessMem
    arg := witnessGapRecoverArgs
    posEq := rfl
    nEq := rfl
    kEq := rfl
    ixLenEq := by decide
    kLtNix := by decide
    entryPre := witnessGapRecoverEntryPre
    call := ⟨707, "scalarAt", "llzig_gap_recover"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 707
    lineEq := rfl
    memPre := witnessGapRecoverMemPre }

def gapRecoverSite₂ : GapRecoverSite witnessScalarInput :=
  { mem := gapWitnessMem
    arg := witnessGapRecoverArgs
    posEq := rfl
    nEq := rfl
    kEq := rfl
    ixLenEq := by decide
    kLtNix := by decide
    entryPre := witnessGapRecoverEntryPre
    call := ⟨735, "scalarAt", "llzig_gap_recover"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 735
    lineEq := rfl
    memPre := witnessGapRecoverMemPre }

def gapRecoverSite₃ : GapRecoverSite witnessScalarInput :=
  { mem := gapWitnessMem
    arg := witnessGapRecoverArgs
    posEq := rfl
    nEq := rfl
    kEq := rfl
    ixLenEq := by decide
    kLtNix := by decide
    entryPre := witnessGapRecoverEntryPre
    call := ⟨744, "scalarAt", "llzig_gap_recover"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 744
    lineEq := rfl
    memPre := witnessGapRecoverMemPre }

/-! ## Site witnesses -/

theorem validateBodySite_witness :
    walkBodyContract.pre witnessBodyInput witnessState ∧
      ValidateBodyPre validateBodySite.mem validateBodySite.arg :=
  ⟨witnessBodyPre, validateBodySite.contractPre witnessBodyPre⟩

theorem bodyScanSites_witness :
    (walkBodyContract.pre witnessBodyInput witnessState ∧
      BodyScanPre bodyScanSite.mem bodyScanSite.arg) ∧
    (walkBodyContract.pre witnessBodyInput witnessState ∧
      BodyScanPre bodyScanSite₂.mem bodyScanSite₂.arg) ∧
    (walkBodyContract.pre witnessBodyInput witnessState ∧
      BodyScanPre bodyScanSite₃.mem bodyScanSite₃.arg) :=
  ⟨⟨witnessBodyPre, bodyScanSite.contractPre witnessBodyPre⟩,
   ⟨witnessBodyPre, bodyScanSite₂.contractPre witnessBodyPre⟩,
   ⟨witnessBodyPre, bodyScanSite₃.contractPre witnessBodyPre⟩⟩

theorem stringBodySite_witness :
    walkBodyContract.pre witnessBodyInput witnessState ∧
      StringBodyPre stringBodySite.mem stringBodySite.arg :=
  ⟨witnessBodyPre, stringBodySite.contractPre witnessBodyPre⟩

theorem sourceOffsetSite_witness :
    walkBodyContract.pre witnessBodyInput witnessState ∧
      SourceOffsetPre sourceOffsetSite.mem sourceOffsetSite.arg :=
  ⟨witnessBodyPre, sourceOffsetSite.contractPre witnessBodyPre⟩

theorem gapRecoverSites_witness :
    (scalarAtContract.pre witnessScalarInput witnessScalarState ∧
      GapRecoverPre gapRecoverSite.mem gapRecoverSite.arg) ∧
    (scalarAtContract.pre witnessScalarInput witnessScalarState ∧
      GapRecoverPre gapRecoverSite₂.mem gapRecoverSite₂.arg) ∧
    (scalarAtContract.pre witnessScalarInput witnessScalarState ∧
      GapRecoverPre gapRecoverSite₃.mem gapRecoverSite₃.arg) :=
  ⟨⟨witnessScalarPre, gapRecoverSite.contractPre witnessScalarPre⟩,
   ⟨witnessScalarPre, gapRecoverSite₂.contractPre witnessScalarPre⟩,
   ⟨witnessScalarPre, gapRecoverSite₃.contractPre witnessScalarPre⟩⟩

/-! ## Writer witnesses -/

/-- A tape linked to the writer fixture's heap: one initialised word, count
one. -/
def writerWitnessState : PhaseState :=
  { doc := []
    win := []
    scratch := []
    tape := [0]
    count := 1
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

theorem pushRec_heapProjection_witness :
    ∃ (h' : Heap),
      PushRecPost writerHeap h' writerRecDesc writerCountDesc 2 10 11 1 [0] ∧
      TapePrefix h' writerRecDesc ([0] ++ [packedWord 2 10 11]) ∧
      Ptr.read? writerCountDesc h' 0 = .ok (1 + 1) ∧
      Ptr.read? writerRecDesc h' 1 = .ok (packedWord 2 10 11) ∧
      (∀ i, i < 1 → Ptr.read? writerRecDesc h' i = Ptr.read? writerRecDesc writerHeap i) ∧
      (∀ id off, ¬ (InElem writerRecDesc 1 id off ∨ InElem writerCountDesc 0 id off) →
        h'.byte? id off = writerHeap.byte? id off ∧
        Heap.initialized h' id off = Heap.initialized writerHeap id off) := by
  obtain ⟨h', _, hpost, _, _⟩ := openObject_witness
  have hp :=
    pushRec_heapProjection hpost pushRecPre_witness.«prefix» pushRecPre_witness.prefixLen
  exact ⟨h', hpost, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

theorem pushRec_tapeRep_witness :
    ∃ (h' : Heap),
      PushRecPost writerHeap h' writerRecDesc writerCountDesc 2 10 11 1 [0] ∧
      TapeRep h' writerRecDesc
        { writerWitnessState with tape := [0, packedWord 2 10 11], count := 2 } := by
  obtain ⟨h', _, hpost, _, _⟩ := openObject_witness
  have hrep : TapeRep writerHeap writerRecDesc writerWitnessState :=
    ⟨pushRecPre_witness.«prefix», rfl⟩
  have hws : writerWitnessState.tape = [0] := rfl
  have hpush : TapePush writerWitnessState
      { writerWitnessState with tape := [0, packedWord 2 10 11], count := 2 } 2 10 11 :=
    ⟨rfl, rfl⟩
  exact ⟨h', hpost, pushRec_tapeRep hpost pushRecPre_witness.prefixLen hrep hws hpush⟩

#print axioms witnessPre
#print axioms witnessScalarPre
#print axioms validateBodySite_witness
#print axioms bodyScanSites_witness
#print axioms stringBodySite_witness
#print axioms sourceOffsetSite_witness
#print axioms gapRecoverSites_witness
#print axioms pushRec_heapProjection_witness
#print axioms pushRec_tapeRep_witness

end Zjson.ParserProof.Consume
