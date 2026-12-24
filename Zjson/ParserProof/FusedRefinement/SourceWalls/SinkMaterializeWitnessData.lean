/-
Concrete non-vacuity witnesses for `sink.materializeWith` over the pinned
CPython environment, `m1Alloc` and concrete `SinkWalkOps`/extern oracles.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkMaterializeCore

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (PtrDesc AllocId Ty)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Concrete non-vacuity witness data -/

/-- The pinned CPython environment imported for concrete witnesses. -/
def sinkWitnessEnv : Env := Zjson.CPython.pinnedEnv

theorem sinkWitnessEnv_sequence :
    sinkWitnessEnv.layout.sequence.Assumptions := by
  unfold sinkWitnessEnv Zjson.CPython.pinnedEnv
    Zjson.CPython.CpythonLayout.pinned
  dsimp only
  simp [Zjson.CPython.PySequenceLayout.Assumptions]

def sinkWitnessDocumentBytes (bs : List UInt8) : Nat → UInt8 :=
  fun i => bs.getD i 0

def sinkWitnessDocumentCell (bs : List UInt8) : Cell :=
  { gen := 0
    extent := bs.length
    bytes := fun j => bs.getD j 0
    init := fun j => decide (j < bs.length)
    refs := 0
    borrows := 0
    owner := .borrowed }

def sinkWitnessOutcomeCell : Cell :=
  { gen := 0
    extent := 24
    bytes := fun _ => 0
    init := fun j => decide (j < 24)
    refs := 0
    borrows := 0
    owner := .cpython }

def sinkWitnessMem (bs : List UInt8) : Mem :=
  { cells := fun id =>
      if id = 0 then some (sinkWitnessDocumentCell bs)
      else if id = 1 then some sinkWitnessOutcomeCell
      else none
    gens := fun _ => 0
    nextId := 2
    freeList := [] }

def sinkWitnessDoc : Ptr :=
  { prov := { id := 0, gen := 0 }
    offset := 0
    width := 1
    isConst := true
    borrowed := true }

def sinkWitnessOutDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u8, isConst := false, many := false }

theorem sinkFailingAlloc_admissible : sinkFailingAlloc.Admissible := by
  unfold AllocOp.Admissible
  intro m n p m' hwf halloc
  simp [sinkFailingAlloc] at halloc

def sinkWitnessSetRoot (st : FusedDomState) : FusedDomState :=
  { st with
      base := { st.base with
        refs := { st.base.refs with root := some 3 } } }

def sinkWitnessRootSettingOps : SinkOps FusedDomState where
  beginObject := fun st => (st, .ok ())
  beginArray := fun st => (st, .ok ())
  endObject := fun st => (sinkWitnessSetRoot st, .ok ())
  endArray := fun st => (sinkWitnessSetRoot st, .ok ())
  key := fun st _ _ => (st, .ok ())
  string := fun st _ _ => (sinkWitnessSetRoot st, .ok ())
  number := fun st _ _ => (sinkWitnessSetRoot st, .ok ())
  boolean := fun st _ => (sinkWitnessSetRoot st, .ok ())
  nullValue := fun st => (sinkWitnessSetRoot st, .ok ())

def sinkWitnessIdentityOps : SinkOps FusedDomState where
  beginObject := fun st => (st, .ok ())
  beginArray := fun st => (st, .ok ())
  endObject := fun st => (st, .ok ())
  endArray := fun st => (st, .ok ())
  key := fun st _ _ => (st, .ok ())
  string := fun st _ _ => (st, .ok ())
  number := fun st _ _ => (st, .ok ())
  boolean := fun st _ => (st, .ok ())
  nullValue := fun st => (st, .ok ())

def sinkWitnessFinishError (e : Fail) : Fail :=
  match e with
  | .badTape => .badTape
  | .noMemory => .noMemory
  | .pyError => .pyError
  | .other _ => .pyError

/-- The source `Fused.finishValue` transition: a non-empty frame stack is
`BadTape`, a pending construction failure returns that failure, a missing root
is `BadTape`, and a present root is returned after clearing it. -/
def sinkWitnessFinishValue (st : FusedDomState) (m : Mem) :
    FusedDomState × (Except Fail (Option ObjId) × Mem) :=
  if st.base.frames.length ≠ 0 then
    (st, (.error .badTape, m))
  else
    match st.base.pending with
    | some e => (st, (.error (sinkWitnessFinishError e), m))
    | none =>
        match st.base.refs.root with
        | none => (st, (.error .badTape, m))
        | some root =>
            let st' :=
              { st with
                  base := { st.base with
                    refs := { st.base.refs with root := none } } }
            (st', (.ok (some root), m))

def sinkWitnessPendingState (e : Fail) : FusedDomState :=
  { witnessRootSink with
      base := { witnessRootSink.base with pending := some e } }

def sinkWitnessSinkOps :
    SinkWalkOps sampleSingletons sinkWitnessEnv where
  init := fun m _ _ => (witnessRootSink, m)
  deinit := fun st m => FusedDeinitDenotes m st
  finishValue := sinkWitnessFinishValue
  ops := sinkWitnessRootSettingOps
  walkExterns := witnessPassExterns
  gap := witnessNoGap

def sinkWitnessSinkFailOps :
    SinkWalkOps sampleSingletons sinkWitnessEnv where
  init := fun m _ _ => (witnessRootSink, m)
  deinit := fun st m => FusedDeinitDenotes m st
  finishValue := sinkWitnessFinishValue
  ops := sinkWitnessIdentityOps
  walkExterns := witnessPassExterns
  gap := witnessNoGap

def sinkWitnessSinkNoMemOps :
    SinkWalkOps sampleSingletons sinkWitnessEnv where
  init := fun m _ _ => (sinkWitnessPendingState .noMemory, m)
  deinit := fun st m => FusedDeinitDenotes m st
  finishValue := sinkWitnessFinishValue
  ops := sinkWitnessIdentityOps
  walkExterns := witnessPassExterns
  gap := witnessNoGap

def sinkWitnessNoncharSinkOps :
    SinkWalkOps sampleSingletons sinkWitnessEnv where
  init := fun m _ _ => (witnessRootSink, m)
  deinit := fun st m => FusedDeinitDenotes m st
  finishValue := sinkWitnessFinishValue
  ops := sinkWitnessRootSettingOps
  walkExterns := witnessNoncharExterns 0
  gap := witnessNoGap

def sinkWitnessS1Masks (sc : SinkS1Carry) :
    SinkS1Masks × SinkS1Carry :=
  ({ quote := 0, delim := 0, in_string := 0, ws := 0,
     backslash := 0, ctl := 0 }, sc)

def sinkWitnessEscapeList (_bs _ctl _im _blk0 : Nat)
    (xp : Nat → Nat) (nxp : Nat) (xcarry : Nat × Nat) :
    SinkEscapeListResult :=
  { xp := xp, nxp := nxp, xcarry0 := xcarry.1, xcarry1 := xcarry.2 }

def sinkWitnessEntryAuto (entries : List Nat) (_ent : Nat → Nat)
    (_blk0 _nblk : Nat) (ep : Nat → Nat) (_k0 : Nat) :
    SinkEntryAutoResult :=
  { k := entries.length
    ep := fun j =>
      match entries[j]? with
      | some v => v
      | none => ep j }

def sinkWitnessUtf8 (win : Nat → UInt8) (n : Nat) (_ungated : Nat) : Nat :=
  if sinkUtf8Valid win n then 0 else 1

def sinkWitnessExternOpsFor (entries : List Nat) :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv where
  s1_masks := fun _block sc => sinkWitnessS1Masks sc
  escape_list := sinkWitnessEscapeList
  entry_auto := sinkWitnessEntryAuto entries
  utf8 := sinkWitnessUtf8

def sinkWitnessExternOps : SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor [0, 1]

def sinkWitnessNestedExternOps :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor [0, 1, 3, 4, 5, 6, 7, 8, 9]

def sinkWitnessPaddedExternOps (closePos : Nat) :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor [0, closePos]

def sinkWitnessDeepExternOps :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor (List.range 1025)

def sinkWitnessNonAsciiExternOps :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor [0, 3]

def sinkWitnessNoncharExternOps :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor [0, 4]

def sinkWitnessUtf8FailExternOps :
    SinkMaterializeExternOps sampleSingletons sinkWitnessEnv :=
  sinkWitnessExternOpsFor [0, 1]

def sinkSortedStrictB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && sinkSortedStrictB (b :: rest)

theorem sinkSortedStrictB_sound : ∀ l : List Nat,
    sinkSortedStrictB l = true →
    ∀ j, j + 1 < l.length → l.getD j 0 < l.getD (j + 1) 0 := by
  intro l
  induction l with
  | nil =>
      intro h j hj
      have hj' : j + 1 < 0 := by simpa using hj
      omega
  | cons a rest ih =>
      cases rest with
      | nil =>
          intro h j hj
          have hj' : j + 1 < 1 := by simpa using hj
          omega
      | cons b rest' =>
          intro h j hj
          simp only [sinkSortedStrictB, Bool.and_eq_true,
            decide_eq_true_eq] at h
          rcases h with ⟨hab, htail⟩
          cases j with
          | zero => simpa using hab
          | succ j =>
              have hj' : j + 1 < (b :: rest').length := by simpa using hj
              simpa using ih htail j hj'

theorem sinkAllLtB_sound (l : List Nat) (bound : Nat)
    (h : l.all (fun x => decide (x < bound)) = true) :
    ∀ v ∈ l, v < bound := by
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

theorem sinkWitnessExternOpsFor_spec (entries : List Nat)
    (hlen : entries.length < 2 ^ 64)
    (hval : ∀ v ∈ entries, v < 2 ^ 32)
    (hsorted : ∀ j, j + 1 < entries.length ->
      entries.getD j 0 < entries.getD (j + 1) 0) :
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessExternOpsFor entries) := by
  have hcomp : SinkCompilerAssumptionMember := by
    unfold SinkCompilerAssumptionMember
    refine ⟨⟨.zigCompilerLLVM,
        "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"⟩,
      ?_, rfl, by simp [sinkCompilerAssumption]⟩
    simp [Zjson.MemoryBridge.externalAssumptions]
  have hplat : SinkPlatformAllocatorAssumptionMember := by
    unfold SinkPlatformAllocatorAssumptionMember
    refine ⟨⟨.platformAllocatorLibc,
        "malloc/free and the platform allocator satisfy the M1 local allocation and free contract"⟩,
      ?_, rfl, by simp [sinkPlatformAllocatorAssumptionText]⟩
    simp [Zjson.MemoryBridge.externalAssumptions]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa [SinkExternBoundaryRow.Member, SinkCompilerAssumptionMember,
        sinkS1MasksRow] using hcomp
    · simpa [sinkS1MasksRow, sinkLLVMHelperCallBoundary] using
        And.intro hcomp (externCallOracleBoundary 1000)
  · refine ⟨?_, ?_⟩
    · simpa [SinkExternBoundaryRow.Member, SinkCompilerAssumptionMember,
        sinkEscapeListRow] using hcomp
    · simpa [sinkEscapeListRow, sinkLLVMHelperCallBoundary] using
        And.intro hcomp (externCallOracleBoundary 1000)
  · refine ⟨?_, ?_⟩
    · simpa [SinkExternBoundaryRow.Member, SinkCompilerAssumptionMember,
        sinkEntryAutoRow] using hcomp
    · simpa [sinkEntryAutoRow, sinkLLVMHelperCallBoundary] using
        And.intro hcomp (externCallOracleBoundary 1000)
  · refine ⟨?_, ?_⟩
    · simpa [SinkExternBoundaryRow.Member, SinkCompilerAssumptionMember,
        sinkUtf8Row] using hcomp
    · simpa [sinkUtf8Row] using
        And.intro fused_leanllvm_json_utf8_external_discharge.1 hcomp
  · refine ⟨?_, ?_⟩
    · simpa [SinkExternBoundaryRow.Member,
        SinkPlatformAllocatorAssumptionMember, sinkMallocRow] using hplat
    · simpa [sinkMallocRow] using hplat
  · refine ⟨?_, ?_⟩
    · simpa [SinkExternBoundaryRow.Member,
        SinkPlatformAllocatorAssumptionMember, sinkFreeRow] using hplat
    · simpa [sinkFreeRow] using hplat
  · intro block sc h1 h2 h3
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    dsimp only [sinkWitnessExternOpsFor, sinkWitnessS1Masks]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro bs ctl im blk0 xp nxp xcarry hbs hctl him hblk0 hnxp hxp hxc0 hxc1
    dsimp only [sinkWitnessExternOpsFor, sinkWitnessEscapeList]
    refine ⟨Nat.le_refl _, hnxp, ?_, ?_, hxc0, hxc1⟩
    · intro j hj; rfl
    · intro j; exact hxp j
  · intro ent blk0 nblk ep k0 hblk0 hnblk hk0 hpre
    dsimp only [sinkWitnessExternOpsFor, sinkWitnessEntryAuto]
    refine ⟨hlen, ?_, ?_⟩
    · intro j
      cases he : entries[j]? with
      | none => simpa [he] using hpre j
      | some v => simpa [he] using hval v (List.mem_of_getElem? he)
    · intro j hj
      have hj0 : j < entries.length := by omega
      have hj1 : j + 1 < entries.length := hj
      have h0 : entries[j]? = some (entries.getD j 0) := by
        rw [List.getElem?_eq_getElem hj0, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj0]
        rfl
      have h1 : entries[j + 1]? = some (entries.getD (j + 1) 0) := by
        rw [List.getElem?_eq_getElem hj1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj1]
        rfl
      simp only [sinkWitnessExternOpsFor, sinkWitnessEntryAuto, h0, h1]
      exact hsorted j hj
  · intro win n ungated
    cases hb : sinkUtf8Valid win n <;>
      simp [sinkWitnessExternOpsFor, sinkWitnessUtf8, hb]

theorem sinkWitnessFailRefinement : sinkFailProgram.wf = true := by
  simpa [Zjson.Theory.ZigSubset.SourceClosure.sinkFailProgram] using sinkFail_program_wf

theorem SinkEntryAutoResult.ext {a b : SinkEntryAutoResult}
    (hk : a.k = b.k) (hep : a.ep = b.ep) : a = b := by
  cases a; cases b; simp_all

theorem sinkWitnessExternOpsFor_spec' (entries : List Nat)
    (hlen : entries.length < 2 ^ 64)
    (hvalB : entries.all (fun x => decide (x < 2 ^ 32)) = true)
    (hsortedB : sinkSortedStrictB entries = true) :
    SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv
      (sinkWitnessExternOpsFor entries) :=
  sinkWitnessExternOpsFor_spec entries hlen
    (sinkAllLtB_sound entries (2 ^ 32) hvalB)
    (sinkSortedStrictB_sound entries hsortedB)

theorem sinkWitnessMem_wf (bs : List UInt8) :
    (sinkWitnessMem bs).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sinkWitnessMem]
  · intro id h; simp [sinkWitnessMem] at h
  · intro id c hc
    by_cases h0 : id = 0
    · subst id
      have hc' : sinkWitnessDocumentCell bs = c := by
        simpa [sinkWitnessMem] using hc
      subst c
      simp [sinkWitnessDocumentCell, sinkWitnessMem]
    · by_cases h1 : id = 1
      · subst id
        have hc' : sinkWitnessOutcomeCell = c := by
          simpa [sinkWitnessMem, h0] using hc
        subst c
        simp [sinkWitnessOutcomeCell, sinkWitnessMem]
      · have hnone : (sinkWitnessMem bs).cells id = none := by
          simp [sinkWitnessMem, h0, h1]
        rw [hnone] at hc
        cases hc
  · intro id h; simp [sinkWitnessMem] at h
  · intro id hne
    by_cases h0 : id = 0
    · subst id; simp [sinkWitnessMem]
    · by_cases h1 : id = 1
      · subst id; simp [sinkWitnessMem]
      · have hnone : (sinkWitnessMem bs).cells id = none := by
          simp [sinkWitnessMem, h0, h1]
        exact absurd hnone hne
  · intro id hid
    by_cases h0 : id = 0
    · subst id; simp [sinkWitnessMem] at hid
    · by_cases h1 : id = 1
      · subst id; simp [sinkWitnessMem] at hid
      · simp [sinkWitnessMem, h0, h1]

theorem sinkWitnessDoc_live (bs : List UInt8) :
    sinkWitnessDoc.Live (sinkWitnessMem bs) := by
  refine ⟨sinkWitnessDocumentCell bs, ?_, rfl⟩
  have hdoc : sinkWitnessDoc.prov.id = 0 := rfl
  simp [sinkWitnessMem, hdoc]

theorem sinkWitnessDoc_readable (bs : List UInt8) {n : Nat}
    (hn : n ≤ bs.length) :
    ∀ i, i < n → sinkWitnessDoc.Readable (sinkWitnessMem bs) i := by
  intro i hi
  refine ⟨sinkWitnessDocumentCell bs, ?_, rfl, ?_, ?_⟩
  · simp [sinkWitnessMem, sinkWitnessDoc]
  · simp [sinkWitnessDoc, sinkWitnessDocumentCell]; omega
  · intro k hk
    have hk0 : k < 1 := by simpa [sinkWitnessDoc] using hk
    have hk' : k = 0 := by omega
    subst k
    simp [sinkWitnessDoc, sinkWitnessDocumentCell]
    omega

theorem sinkWitnessOutDesc_hout (bs : List UInt8) :
    sinkWitnessOutDesc.isConst = false ∧
    sinkWitnessOutDesc.alloc ≠ sinkWitnessDoc.prov.id ∧
    ∃ c : Cell, (sinkWitnessMem bs).cells sinkWitnessOutDesc.alloc = some c ∧
      sinkWitnessOutDesc.offset + 24 ≤ c.extent := by
  refine ⟨rfl, by decide, ?_⟩
  refine ⟨sinkWitnessOutcomeCell, ?_, by decide⟩
  simp [sinkWitnessMem, sinkWitnessOutDesc]

theorem sinkListOccurs_append (l1 l2 : List ObjId) (o : ObjId) :
    (l1 ++ l2).occurs o = l1.occurs o + l2.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

theorem sinkTrackedOccurs_eq_components (st : FusedDomState) (o : ObjId) :
    st.trackedOccurs o =
      st.base.refs.stackIds.occurs o + rootOccurs st.base.refs.root o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds rootOccurs
  rw [sinkListOccurs_append, sinkListOccurs_append]
  cases st.base.keyCache <;> rfl

theorem sinkWitnessRootSink_domInv_mem (m : Mem) (hwf : m.WF) :
    FusedDomInv sampleSingletons m witnessRootSink := by
  unfold witnessRootSink
  have hvalid : FusedBuilderValid sampleSingletons m
      (witnessSink [] []).base := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨witness_sampleInvocation_multiSafe, ?_⟩
      unfold FusedRefs.OwnedBound
      intro o
      simp [witnessSink, FusedRefs.stackIds, rootOccurs, List.occurs]
    · simp [witnessSink]
    · simpa [witnessSink] using (by decide : fusedInlineNodes ≤ maxUsize)
    · simp [witnessSink]
    · intro f hf; simp [witnessSink] at hf
    · simp [witnessSink, ScratchState.WF, ScratchState.empty]
    · intro kc hkc; simp [witnessSink] at hkc
  refine ⟨hwf, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessSink, List.Pairwise]
  · intro hon; simp [witnessSink] at hon
  · intro _; exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [witnessSink]
    · intro kc hkc; simp [witnessSink] at hkc
  · rfl
  · intro o
    rw [sinkTrackedOccurs_eq_components]
    simp [witnessSink, FusedRefs.stackIds, rootOccurs, List.occurs]
  · intro sp cp hsp; simp [witnessSink] at hsp
  · intro sp q hsp; simp [witnessSink] at hsp
  · intro cp q hcp; simp [witnessSink] at hcp

theorem sinkWitnessSetRoot_domInv_mem (m : Mem) (hwf : m.WF) :
    FusedDomInv sampleSingletons m (sinkWitnessSetRoot witnessRootSink) := by
  have hOwned : ∀ o : ObjId,
      rootOccurs (some (3 : ObjId)) o ≤ sampleInvocation.owned.occurs o := by
    intro o
    by_cases h3 : (3 : ObjId) = o
    · have h1 : rootOccurs (some (3 : ObjId)) o = 1 := by
        simp [rootOccurs, List.occurs, h3]
      have h2 : sampleInvocation.owned.occurs o = 1 := by
        simp [sampleInvocation, List.occurs, h3]
      omega
    · have h1 : rootOccurs (some (3 : ObjId)) o = 0 := by
        simp [rootOccurs, List.occurs, h3]
      have h2 : sampleInvocation.owned.occurs o = 0 := by
        simp [sampleInvocation, List.occurs, h3]
      omega
  have hvalid : FusedBuilderValid sampleSingletons m
      (sinkWitnessSetRoot witnessRootSink).base := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨witness_sampleInvocation_multiSafe, ?_⟩
      unfold FusedRefs.OwnedBound
      intro o
      have ho := hOwned o
      simpa [sinkWitnessSetRoot, witnessRootSink, witnessSink,
        FusedRefs.stackIds, rootOccurs, sampleInvocation, List.occurs] using ho
    · simp [sinkWitnessSetRoot, witnessRootSink, witnessSink]
    · simpa [sinkWitnessSetRoot, witnessRootSink, witnessSink] using
        (by decide : fusedInlineNodes ≤ maxUsize)
    · simp [sinkWitnessSetRoot, witnessRootSink, witnessSink]
    · intro f hf
      simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hf
    · simp [sinkWitnessSetRoot, witnessRootSink, witnessSink,
        ScratchState.WF, ScratchState.empty]
    · intro kc hkc
      simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hkc
  refine ⟨hwf, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sinkWitnessSetRoot, witnessRootSink, witnessSink, List.Pairwise]
  · intro hon
    simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hon
  · intro _; exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [sinkWitnessSetRoot, witnessRootSink, witnessSink]
    · intro kc hkc
      simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hkc
  · rfl
  · intro o
    rw [sinkTrackedOccurs_eq_components]
    have ho := hOwned o
    simpa [sinkWitnessSetRoot, witnessRootSink, witnessSink,
      FusedRefs.stackIds, rootOccurs, List.occurs] using ho
  · intro sp cp hsp
    simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hsp
  · intro sp q hsp
    simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hsp
  · intro cp q hcp
    simp [sinkWitnessSetRoot, witnessRootSink, witnessSink] at hcp

theorem sinkWitnessPending_domInv_mem (m : Mem) (hwf : m.WF) :
    FusedDomInv sampleSingletons m (sinkWitnessPendingState .noMemory) := by
  have hroot := sinkWitnessRootSink_domInv_mem m hwf
  obtain ⟨hwf', hvalid, hframes, hstack, hinline, hcache, hrefs, htrack,
    hsc, hss, hcs⟩ := hroot
  refine ⟨hwf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold FusedBuilderValid at hvalid ⊢
    simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hvalid
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hframes
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hstack
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hinline
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hcache
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hrefs
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink, FusedDomState.trackedOccurs, FusedDomState.trackedIds] using htrack
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hsc
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hss
  · simpa [sinkWitnessPendingState, witnessRootSink, witnessSink] using hcs

theorem sinkFusedDomInv_clear_root {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st) :
    FusedDomInv S m
      { st with base := { st.base with
          refs := { st.base.refs with root := none } } } := by
  obtain ⟨hwf, hvalid, hframes, hstack, hinline, hcache, hrefs, htrack,
    hsc, hss, hcs⟩ := hst
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hvalidRefs, hlen, hcap, hflen, hstart, hscratch, hkc⟩ := hvalid
    refine ⟨?_, hlen, hcap, hflen, hstart, hscratch, hkc⟩
    obtain ⟨hmulti, hbound⟩ := hvalidRefs
    refine ⟨hmulti, ?_⟩
    unfold FusedRefs.OwnedBound at hbound ⊢
    intro o
    have hb := hbound o
    simp only [FusedRefs.stackIds] at hb ⊢
    have h0 : rootOccurs none o = 0 := by simp [rootOccurs, List.occurs]
    rw [h0]
    omega
  · simpa using hframes
  · simpa [FusedDomStackCell, FusedDomCacheCell] using hstack
  · simpa using hinline
  · simpa [FusedDomStackCell, FusedDomCacheCell] using hcache
  · simpa using hrefs
  · intro o
    have ht := htrack o
    have h0 : rootOccurs none o = 0 := by simp [rootOccurs, List.occurs]
    rw [sinkTrackedOccurs_eq_components] at ht
    rw [sinkTrackedOccurs_eq_components, h0]
    change st.base.refs.stackIds.occurs o + rootOccurs none o +
      (match st.base.keyCache with
      | none => 0
      | some kc => kc.ids.occurs o) ≤ st.base.refs.inv.owned.occurs o
    rw [h0]
    omega
  · simpa using hsc
  · simpa using hss
  · simpa using hcs

theorem sinkWitnessFinishValue_contract {m : Mem} {st st' : FusedDomState}
    {res : Except Fail (Option ObjId)} {m' : Mem}
    (hst : FusedDomInv sampleSingletons m st)
    (h : sinkWitnessFinishValue st m = (st', res, m')) :
    m' = m ∧
    st'.stackPtr = st.stackPtr ∧ st'.cachePtr = st.cachePtr ∧
    st'.base.keyCache = st.base.keyCache ∧
    st'.base.scratch = st.base.scratch ∧
    st'.base.onHeap = st.base.onHeap ∧
    st'.base.stackCap = st.base.stackCap ∧
    FusedDomInv sampleSingletons m' st' ∧
    (∀ rootOpt : Option ObjId, res = .ok rootOpt → rootOpt ≠ none) ∧
    (∀ root : ObjId, res = .ok (some root) →
      st'.base.refs.root = none ∧
      root ∈ st.base.refs.inv.owned ∧
      st.base.refs.inv.heap.live root = true) ∧
    (∀ e : Fail, res = .error e →
      e = .badTape ∨ e = .noMemory ∨ e = .pyError) := by
  unfold sinkWitnessFinishValue at h
  by_cases hframes : st.base.frames.length ≠ 0
  · rw [if_pos hframes] at h
    injection h with hstEq hrest
    injection hrest with hres hmem
    rw [← hstEq, ← hres, ← hmem]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hst, ?_, ?_, ?_⟩
    · intro rootOpt hok; cases hok
    · intro root hok; cases hok
    · intro e he
      injection he with hEq
      exact Or.inl hEq.symm
  · rw [if_neg hframes] at h
    try dsimp only at h
    cases hpending : st.base.pending with
    | some e =>
        rw [hpending] at h
        injection h with hstEq hrest
        injection hrest with hres hmem
        rw [← hstEq, ← hres, ← hmem]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hst, ?_, ?_, ?_⟩
        · intro rootOpt hok; cases hok
        · intro root hok; cases hok
        · intro e' he
          injection he with hEq
          rw [← hEq]
          cases e <;> simp [sinkWitnessFinishError]
    | none =>
        rw [hpending] at h
        try dsimp only at h
        cases hroot : st.base.refs.root with
        | none =>
            rw [hroot] at h
            injection h with hstEq hrest
            injection hrest with hres hmem
            rw [← hstEq, ← hres, ← hmem]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hst, ?_, ?_, ?_⟩
            · intro rootOpt hok; cases hok
            · intro root hok; cases hok
            · intro e he
              injection he with hEq
              exact Or.inl hEq.symm
        | some root =>
            rw [hroot] at h
            injection h with hstEq hrest
            injection hrest with hres hmem
            rw [← hstEq, ← hres, ← hmem]
            have hstInv : FusedDomInv sampleSingletons m
                { st with base := { st.base with pending := none, refs := { st.base.refs with root := none } } } := by
              rw [← hpending]
              exact sinkFusedDomInv_clear_root hst
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hstInv, ?_, ?_, ?_⟩
            · intro rootOpt hok
              injection hok with hsome
              have hrootOpt : rootOpt = some root := hsome.symm
              rw [hrootOpt]
              simp
            · intro r hr
              injection hr with hsome
              have hrEq : r = root := (Option.some.inj hsome).symm
              rw [hrEq]
              have hmemOwned : root ∈ st.base.refs.inv.owned := by
                by_cases hnot : root ∈ st.base.refs.inv.owned
                · exact hnot
                · exfalso
                  have hzero := List.occurs_eq_zero_of_not_mem hnot
                  have ht := hst.trackedBound root
                  rw [sinkTrackedOccurs_eq_components, hroot] at ht
                  have hro : rootOccurs (some root) root = 1 := by
                    simp [rootOccurs, List.occurs]
                  rw [hro] at ht
                  omega
              refine ⟨rfl, hmemOwned, ?_⟩
              have hownedAll := hst.valid.1.1.2.2.1
              exact List.all_eq_true.mp hownedAll root hmemOwned
            · intro e he; cases he

theorem sinkWitnessCtxRefinement :
    sinkCtxLayout.lookup "Ctx" ≠ none ∧
      (sinkCtxFields sinkParamTy).length = 15 := by
  have h := sinkCtx_source_refinement
  have hmap : (sinkCtxLayout.lookup "Ctx").map Zjson.Theory.ZigSubset.LayoutEntry.size = some 120 := by
    simpa using h.2.2.2.2.1
  refine ⟨?_, h.1⟩
  intro hnone
  rw [hnone] at hmap
  cases hmap

theorem sinkWitnessDeinitCells_other (m : Mem) (st : FusedDomState)
    (id : AllocId)
    (hstack : ∀ p : Ptr, st.stackPtr = some p → id ≠ p.prov.id)
    (hcache : ∀ p : Ptr, st.cachePtr = some p → id ≠ p.prov.id)
    (hscratch : ∀ q : Ptr, st.base.scratch.ptr = some q → id ≠ q.prov.id) :
    (FusedDeinitDenotes m st).2.cells id = m.cells id := by
  unfold FusedDeinitDenotes
  dsimp only
  have h1 : (freeStackMem st m).cells id = m.cells id := by
    unfold freeStackMem
    by_cases hon : st.base.onHeap = true
    · rw [if_pos hon]
      cases hsp : st.stackPtr with
      | none => rfl
      | some p =>
          exact sinkRawFree_cells_other (m := m) (p := p) (id := id)
            (hstack p hsp)
    · rw [if_neg hon]
  have h2 : (freeCacheMem st (freeStackMem st m)).cells id =
      (freeStackMem st m).cells id := by
    unfold freeCacheMem
    cases hk : st.base.keyCache with
    | none => rfl
    | some kc =>
        cases hcp : st.cachePtr with
        | none => rfl
        | some p =>
            exact sinkRawFree_cells_other (m := freeStackMem st m)
              (p := p) (id := id) (hcache p hcp)
  have h3 : (scratchDeinit (freeCacheMem st (freeStackMem st m))
      st.base.scratch).2.cells id =
      (freeCacheMem st (freeStackMem st m)).cells id := by
    unfold scratchDeinit
    cases hsp : st.base.scratch.ptr with
    | none => rfl
    | some q =>
        exact sinkRawFree_cells_other
          (m := freeCacheMem st (freeStackMem st m)) (p := q) (id := id)
          (hscratch q hsp)
  exact h3.trans (h2.trans h1)

theorem sinkWitnessDeinitContract
    (sinkOps : SinkWalkOps sampleSingletons sinkWitnessEnv)
    (hdeinit : sinkOps.deinit = fun st m => FusedDeinitDenotes m st) :
    ∀ (st : FusedDomState) (m : Mem), FusedDomInv sampleSingletons m st →
      sinkOps.deinit st m = FusedDeinitDenotes m st ∧
      (∀ id : AllocId,
        (∀ p : Ptr, st.stackPtr = some p → id ≠ p.prov.id) →
        (∀ p : Ptr, st.cachePtr = some p → id ≠ p.prov.id) →
        (∀ p : Ptr, st.base.scratch.ptr = some p → id ≠ p.prov.id) →
        (sinkOps.deinit st m).2.cells id = m.cells id) := by
  intro st m hst
  have heq : sinkOps.deinit st m = FusedDeinitDenotes m st := by
    rw [hdeinit]
  refine ⟨heq, ?_⟩
  intro id hstack hcache hscratch
  rw [heq]
  exact sinkWitnessDeinitCells_other m st id hstack hcache hscratch

theorem witnessPassExterns_outcomeWidth :
    SinkWalkExternsOutcomeWidth witnessPassExterns := by
  unfold SinkWalkExternsOutcomeWidth
  refine ⟨?_, ?_⟩
  · intro win quote close xp xj nxp
    dsimp only [witnessPassExterns]
    exact ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩
  · intro body len
    dsimp only [witnessPassExterns]
    exact ⟨Nat.zero_le len, Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩

theorem witnessNoncharExterns_outcomeWidth :
    SinkWalkExternsOutcomeWidth (witnessNoncharExterns 0) := by
  unfold SinkWalkExternsOutcomeWidth
  refine ⟨?_, ?_⟩
  · intro win quote close xp xj nxp
    dsimp only [witnessNoncharExterns]
    exact ⟨Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩
  · intro body len
    dsimp only [witnessNoncharExterns]
    refine ⟨Nat.zero_le len, Nat.two_pow_pos 64, ?_⟩
    decide

theorem sinkWitnessWalkStateContract
    (sinkOps : SinkWalkOps sampleSingletons sinkWitnessEnv)
    (initState : FusedDomState)
    (P : FusedDomState → Prop)
    (hInitEq : ∀ (m : Mem) (doc : Ptr) (n : Nat),
      sinkOps.init m doc n = (initState, m))
    (hPinit : P initState)
    (hPdom : ∀ st, P st → ∀ m : Mem, m.WF →
      FusedDomInv sampleSingletons m st)
    (hPstack : ∀ st, P st → st.stackPtr = none)
    (hPcache : ∀ st, P st → st.cachePtr = none)
    (hPkey : ∀ st, P st → st.base.keyCache = none)
    (hPscratch : ∀ st, P st → st.base.scratch.ptr = none)
    (hpres : ∀ st, P st →
      (∀ out, sinkOps.ops.beginObject st = out → P out.1) ∧
      (∀ out, sinkOps.ops.beginArray st = out → P out.1) ∧
      (∀ out, sinkOps.ops.endObject st = out → P out.1) ∧
      (∀ out, sinkOps.ops.endArray st = out → P out.1) ∧
      (∀ a b out, sinkOps.ops.key st a b = out → P out.1) ∧
      (∀ a b out, sinkOps.ops.string st a b = out → P out.1) ∧
      (∀ a b out, sinkOps.ops.number st a b = out → P out.1) ∧
      (∀ b out, sinkOps.ops.boolean st b = out → P out.1) ∧
      (∀ out, sinkOps.ops.nullValue st = out → P out.1)) :
    ∀ (m : Mem) (doc : Ptr) (n : Nat) (empty policy : Bool) (L : Nat)
      (a : SinkWalkArgs FusedDomState),
      m.WF →
      a.sink = (sinkOps.init m doc n).1 →
      let c := (sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
        empty policy L a).1
      FusedDomInv sampleSingletons m c.sink ∧
      c.sink.stackPtr = none ∧ c.sink.cachePtr = none ∧
      c.sink.base.keyCache = none ∧ c.sink.base.scratch.ptr = none := by
  intro m doc n empty policy L a hmwf ha
  have ha' : a.sink = initState := by
    rw [ha, hInitEq m doc n]
  have hP0 : P a.sink := by
    rw [ha']
    exact hPinit
  have hPmodel := sinkWalkModel_sink_invariant sinkOps.ops
    sinkOps.walkExterns sinkOps.gap P
    (fun st hs => hpres st hs) empty policy L a hP0
  let c := (sinkWalkModel sinkOps.ops sinkOps.walkExterns sinkOps.gap
    empty policy L a).1
  have hPc : P c.sink := by
    simpa [c] using hPmodel
  exact ⟨hPdom c.sink hPc m hmwf, hPstack c.sink hPc, hPcache c.sink hPc,
    hPkey c.sink hPc, hPscratch c.sink hPc⟩

theorem sinkWitnessSinkOpsSpec_of
    (sinkOps : SinkWalkOps sampleSingletons sinkWitnessEnv)
    (initState : FusedDomState)
    (P : FusedDomState → Prop)
    (hInitEq : ∀ (m : Mem) (doc : Ptr) (n : Nat),
      sinkOps.init m doc n = (initState, m))
    (hPinit : P initState)
    (hPdom : ∀ st, P st → ∀ m : Mem, m.WF →
      FusedDomInv sampleSingletons m st)
    (hPstack : ∀ st, P st → st.stackPtr = none)
    (hPcache : ∀ st, P st → st.cachePtr = none)
    (hPkey : ∀ st, P st → st.base.keyCache = none)
    (hPscratch : ∀ st, P st → st.base.scratch.ptr = none)
    (hpres : ∀ st, P st →
      (∀ out, sinkOps.ops.beginObject st = out → P out.1) ∧
      (∀ out, sinkOps.ops.beginArray st = out → P out.1) ∧
      (∀ out, sinkOps.ops.endObject st = out → P out.1) ∧
      (∀ out, sinkOps.ops.endArray st = out → P out.1) ∧
      (∀ a b out, sinkOps.ops.key st a b = out → P out.1) ∧
      (∀ a b out, sinkOps.ops.string st a b = out → P out.1) ∧
      (∀ a b out, sinkOps.ops.number st a b = out → P out.1) ∧
      (∀ b out, sinkOps.ops.boolean st b = out → P out.1) ∧
      (∀ out, sinkOps.ops.nullValue st = out → P out.1))
    (hDeinit : sinkOps.deinit = fun st m => FusedDeinitDenotes m st)
    (hFinish : ∀ st m, sinkOps.finishValue st m = sinkWitnessFinishValue st m)
    (hExternWidth : SinkWalkExternsOutcomeWidth sinkOps.walkExterns)
    (hGap : ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (sinkOps.gap.call b n ep m k pu).2 < 2 ^ 64) :
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkOps := by
  refine ⟨sinkWitnessCtxRefinement, sinkWitnessFailRefinement, ?_, ?_, ?_, ?_,
    hExternWidth, ?_, ?_⟩
  · intro m doc n hmwf
    dsimp only
    rw [hInitEq m doc n]
    exact ⟨rfl, hPdom initState hPinit m hmwf, hPstack initState hPinit,
      hPcache initState hPinit, hPkey initState hPinit,
      hPscratch initState hPinit⟩
  · exact sinkWitnessDeinitContract sinkOps hDeinit
  · intro st m st' res m' hst heq
    have hw : sinkWitnessFinishValue st m = (st', res, m') := by
      rw [← hFinish st m]
      exact heq
    exact sinkWitnessFinishValue_contract hst hw
  · exact sinkWitnessWalkStateContract sinkOps initState P hInitEq hPinit
      hPdom hPstack hPcache hPkey hPscratch hpres
  · intro b n ep m k pu hpu
    exact hGap b n ep m k pu hpu
  · intro empty policy L a hw hwext hsent hL
    exact sinkWalkModel_source_wellFormed sinkOps.ops sinkOps.walkExterns
      sinkOps.gap empty policy L a hw hwext hsent hL

def sinkWitnessRootSettingP (st : FusedDomState) : Prop :=
  st = witnessRootSink ∨ st = sinkWitnessSetRoot witnessRootSink

theorem sinkWitnessRootSettingP_domInv :
    ∀ st, sinkWitnessRootSettingP st → ∀ m : Mem, m.WF →
      FusedDomInv sampleSingletons m st := by
  intro st hs m hmwf
  rcases hs with rfl | rfl
  · exact sinkWitnessRootSink_domInv_mem m hmwf
  · exact sinkWitnessSetRoot_domInv_mem m hmwf

theorem sinkWitnessRootSettingP_pointers :
    ∀ st, sinkWitnessRootSettingP st →
      st.stackPtr = none ∧ st.cachePtr = none ∧
      st.base.keyCache = none ∧ st.base.scratch.ptr = none := by
  intro st hs
  rcases hs with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sinkWitnessRootSettingOps_preserves :
    ∀ st, sinkWitnessRootSettingP st →
      (∀ out, sinkWitnessRootSettingOps.beginObject st = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ out, sinkWitnessRootSettingOps.beginArray st = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ out, sinkWitnessRootSettingOps.endObject st = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ out, sinkWitnessRootSettingOps.endArray st = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ a b out, sinkWitnessRootSettingOps.key st a b = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ a b out, sinkWitnessRootSettingOps.string st a b = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ a b out, sinkWitnessRootSettingOps.number st a b = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ b out, sinkWitnessRootSettingOps.boolean st b = out →
        sinkWitnessRootSettingP out.1) ∧
      (∀ out, sinkWitnessRootSettingOps.nullValue st = out →
        sinkWitnessRootSettingP out.1) := by
  intro st hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro out hout; rw [← hout]; simpa [sinkWitnessRootSettingOps] using hs
  · intro out hout; rw [← hout]; simpa [sinkWitnessRootSettingOps] using hs
  · intro out hout; rw [← hout]
    rcases hs with rfl | rfl <;> (unfold sinkWitnessRootSettingP; right; simp [sinkWitnessRootSettingOps, sinkWitnessSetRoot])
  · intro out hout; rw [← hout]
    rcases hs with rfl | rfl <;> (unfold sinkWitnessRootSettingP; right; simp [sinkWitnessRootSettingOps, sinkWitnessSetRoot])
  · intro a b out hout; rw [← hout]; simpa [sinkWitnessRootSettingOps] using hs
  · intro a b out hout; rw [← hout]
    rcases hs with rfl | rfl <;> (unfold sinkWitnessRootSettingP; right; simp [sinkWitnessRootSettingOps, sinkWitnessSetRoot])
  · intro a b out hout; rw [← hout]
    rcases hs with rfl | rfl <;> (unfold sinkWitnessRootSettingP; right; simp [sinkWitnessRootSettingOps, sinkWitnessSetRoot])
  · intro b out hout; rw [← hout]
    rcases hs with rfl | rfl <;> (unfold sinkWitnessRootSettingP; right; simp [sinkWitnessRootSettingOps, sinkWitnessSetRoot])
  · intro out hout; rw [← hout]
    rcases hs with rfl | rfl <;> (unfold sinkWitnessRootSettingP; right; simp [sinkWitnessRootSettingOps, sinkWitnessSetRoot])

theorem sinkWitnessIdentityOps_preserves (P : FusedDomState → Prop) :
    ∀ st, P st →
      (∀ out, sinkWitnessIdentityOps.beginObject st = out → P out.1) ∧
      (∀ out, sinkWitnessIdentityOps.beginArray st = out → P out.1) ∧
      (∀ out, sinkWitnessIdentityOps.endObject st = out → P out.1) ∧
      (∀ out, sinkWitnessIdentityOps.endArray st = out → P out.1) ∧
      (∀ a b out, sinkWitnessIdentityOps.key st a b = out → P out.1) ∧
      (∀ a b out, sinkWitnessIdentityOps.string st a b = out → P out.1) ∧
      (∀ a b out, sinkWitnessIdentityOps.number st a b = out → P out.1) ∧
      (∀ b out, sinkWitnessIdentityOps.boolean st b = out → P out.1) ∧
      (∀ out, sinkWitnessIdentityOps.nullValue st = out → P out.1) := by
  intro st hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro out hout; cases hout; exact hs
  · intro out hout; cases hout; exact hs
  · intro out hout; cases hout; exact hs
  · intro out hout; cases hout; exact hs
  · intro a b out hout; cases hout; exact hs
  · intro a b out hout; cases hout; exact hs
  · intro a b out hout; cases hout; exact hs
  · intro b out hout; cases hout; exact hs
  · intro out hout; cases hout; exact hs

theorem sinkWitnessNoGap_width :
    ∀ (b : Nat → UInt8) (n : Nat) (ep : Nat → Nat)
      (m k pu : Nat), pu < 2 ^ 64 ->
        (witnessNoGap.call b n ep m k pu).2 < 2 ^ 64 := by
  intro b n ep m k pu hpu
  simpa [witnessNoGap] using hpu

theorem sinkWitnessSinkOps_spec :
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessSinkOps :=
  sinkWitnessSinkOpsSpec_of sinkWitnessSinkOps witnessRootSink
    sinkWitnessRootSettingP (fun _ _ _ => rfl) (Or.inl rfl)
    sinkWitnessRootSettingP_domInv
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).1)
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).2.1)
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).2.2.1)
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).2.2.2)
    sinkWitnessRootSettingOps_preserves rfl (fun _ _ => rfl)
    witnessPassExterns_outcomeWidth sinkWitnessNoGap_width

theorem sinkWitnessSinkFailOps_spec :
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessSinkFailOps :=
  sinkWitnessSinkOpsSpec_of sinkWitnessSinkFailOps witnessRootSink
    (fun st => st = witnessRootSink) (fun _ _ _ => rfl) rfl
    (by intro st hs m hmwf; rcases hs with rfl
        exact sinkWitnessRootSink_domInv_mem m hmwf)
    (by intro st hs; rcases hs with rfl; rfl)
    (by intro st hs; rcases hs with rfl; rfl)
    (by intro st hs; rcases hs with rfl; rfl)
    (by intro st hs; rcases hs with rfl; rfl)
    (sinkWitnessIdentityOps_preserves (fun st => st = witnessRootSink))
    rfl (fun _ _ => rfl) witnessPassExterns_outcomeWidth
    sinkWitnessNoGap_width

theorem sinkWitnessSinkNoMemOps_spec :
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessSinkNoMemOps :=
  sinkWitnessSinkOpsSpec_of sinkWitnessSinkNoMemOps
    (sinkWitnessPendingState .noMemory)
    (fun st => st = sinkWitnessPendingState .noMemory) (fun _ _ _ => rfl) rfl
    (by intro st hs m hmwf; rcases hs with rfl
        exact sinkWitnessPending_domInv_mem m hmwf)
    (by intro st hs; rcases hs with rfl; rfl)
    (by intro st hs; rcases hs with rfl; rfl)
    (by intro st hs; rcases hs with rfl; rfl)
    (by intro st hs; rcases hs with rfl; rfl)
    (sinkWitnessIdentityOps_preserves
      (fun st => st = sinkWitnessPendingState .noMemory))
    rfl (fun _ _ => rfl) witnessPassExterns_outcomeWidth
    sinkWitnessNoGap_width

theorem sinkWitnessNoncharSinkOps_spec :
    SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkWitnessNoncharSinkOps :=
  sinkWitnessSinkOpsSpec_of sinkWitnessNoncharSinkOps witnessRootSink
    sinkWitnessRootSettingP (fun _ _ _ => rfl) (Or.inl rfl)
    sinkWitnessRootSettingP_domInv
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).1)
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).2.1)
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).2.2.1)
    (fun st hs => (sinkWitnessRootSettingP_pointers st hs).2.2.2)
    sinkWitnessRootSettingOps_preserves rfl (fun _ _ => rfl)
    witnessNoncharExterns_outcomeWidth sinkWitnessNoGap_width

def sinkWitnessEmptyArrayDoc : List UInt8 := [0x5B, 0x5D]
def sinkWitnessNestedObjectDoc : List UInt8 :=
  [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x7B, 0x7D, 0x5D, 0x7D]
def sinkWitnessStructuralInvalidDoc : List UInt8 := [0x5B]
def sinkWitnessUnterminatedStringDoc : List UInt8 := [0x22]
def sinkWitnessBomDoc : List UInt8 := [0xEF, 0xBB, 0xBF]
def sinkWitnessBadUtf8Doc : List UInt8 := [0x22, 0x80, 0x22]
def sinkWitnessNonAsciiDoc : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
/-- The quoted UTF-8 encoding of U+FFFE, a Unicode noncharacter; its bytes
also contain `0xBF`, so the source `hasNoncharByte` over-approximation selects
the guarding walk. -/
def sinkWitnessNoncharDoc : List UInt8 := [0x22, 0xEF, 0xBF, 0xBE, 0x22]

def sinkWitnessPaddedArrayDoc (n : Nat) : List UInt8 :=
  0x5B :: (List.replicate (n - 2) 0x20 ++ [0x5D])

def sinkWitnessDeepDoc (depth : Nat) : List UInt8 :=
  List.replicate depth 0x5B ++ List.replicate depth 0x5D

def sinkWitnessRun (A : AllocOp) (hA : A.Admissible)
    (bs : List UInt8) (n : Nat)
    (sinkOps : SinkWalkOps sampleSingletons sinkWitnessEnv)
    (ext : SinkMaterializeExternOps sampleSingletons sinkWitnessEnv) :
    SinkMaterializeWithResult :=
  sinkMaterializeWithSource sampleSingletons A sinkWitnessEnv
    hA sinkWitnessEnv_sequence sinkOps ext (sinkWitnessMem bs)
    sinkWitnessDoc n sinkWitnessOutDesc

def sinkWitnessDefault (bs : List UInt8) (n : Nat)
    (sinkOps : SinkWalkOps sampleSingletons sinkWitnessEnv)
    (ext : SinkMaterializeExternOps sampleSingletons sinkWitnessEnv) :
    SinkMaterializeWithResult :=
  sinkWitnessRun m1Alloc m1Alloc_admissible bs n sinkOps ext

def sinkWitnessValueResult (r : SinkMaterializeWithResult)
    (status reason offset : Nat) : Prop :=
  match r with
  | .value root m' s rs off =>
      s = status ∧ rs = reason ∧ off = offset ∧
      sinkOutcomeField m' sinkWitnessOutDesc 0 = status ∧
      sinkOutcomeField m' sinkWitnessOutDesc 8 = reason ∧
      sinkOutcomeField m' sinkWitnessOutDesc 16 = offset ∧
      m'.WF ∧
      (status = sinkStatusOk →
        ∃ o : ObjId, root = some o ∧
          o ∈ sampleInvocation.owned ∧
          sampleInvocation.heap.live o = true) ∧
      (status ≠ sinkStatusOk → root = none)
  | .fail _ => False

def sinkWitnessFailResult (r : SinkMaterializeWithResult) (e : Fail) : Prop :=
  match r with
  | .fail e' => e' = e
  | .value _ _ _ _ _ => False

def sinkWitnessValueShape (r : SinkMaterializeWithResult)
    (status reason offset : Nat) : Bool :=
  match r with
  | .value root _ s rs off =>
      decide (s = status ∧ rs = reason ∧ off = offset ∧
        (if status = sinkStatusOk then root = some 3 else root = none))
  | .fail _ => false

theorem sinkWitnessValueShape_spec {r : SinkMaterializeWithResult}
    {status reason offset : Nat}
    (h : sinkWitnessValueShape r status reason offset = true) :
    ∃ root m', r = .value root m' status reason offset ∧
      (status = sinkStatusOk → root = some 3) ∧
      (status ≠ sinkStatusOk → root = none) := by
  cases r with
  | fail e => simp [sinkWitnessValueShape] at h
  | value root m' s rs off =>
      unfold sinkWitnessValueShape at h
      have hprop := of_decide_eq_true h
      rcases hprop with ⟨hs, hrs, hoff, hroot⟩
      refine ⟨root, m', ?_, ?_, ?_⟩
      · rw [hs, hrs, hoff]
      · intro hst
        rw [if_pos hst] at hroot
        exact hroot
      · intro hne
        rw [if_neg hne] at hroot
        exact hroot

def sinkWitnessFailShape (r : SinkMaterializeWithResult)
    (e : Fail) : Bool :=
  match r with
  | .fail e' => decide (e' = e)
  | .value _ _ _ _ _ => false

theorem sinkWitnessFailResult_of_shape {r : SinkMaterializeWithResult}
    {e : Fail} (h : sinkWitnessFailShape r e = true) :
    sinkWitnessFailResult r e := by
  cases r with
  | fail e' =>
      unfold sinkWitnessFailShape at h
      have he : e' = e := of_decide_eq_true h
      simpa [sinkWitnessFailResult] using he
  | value _ _ _ _ _ => simp [sinkWitnessFailShape] at h

theorem sinkDenotes_value_readback
    {S : Singletons} {A : AllocOp} {E : Env}
    {hA : A.Admissible} {hL : E.layout.sequence.Assumptions}
    {sinkOps : SinkWalkOps S E} {ext : SinkMaterializeExternOps S E}
    {m : Mem} {doc : Ptr} {n : Nat} {outDesc : PtrDesc}
    {r : SinkMaterializeWithResult}
    (hden : SinkMaterializeWithDenotes S A E hA hL sinkOps ext m doc n
      outDesc r)
    {root : Option ObjId} {m' : Mem} {status reason offset : Nat}
    (hr : r = .value root m' status reason offset) (hmwf : m.WF) :
    m'.WF ∧
    (status = sinkStatusOk ∨ status = sinkStatusInvalid ∨
      status = sinkStatusInputTooLong ∨ status = sinkStatusDepthExceeded ∨
      status = sinkStatusOutOfCapacity) ∧
    sinkOutcomeField m' outDesc 0 = status ∧
    sinkOutcomeField m' outDesc 8 = reason ∧
    sinkOutcomeField m' outDesc 16 = offset ∧
    (status = sinkStatusOk → root ≠ none) ∧
    (status ≠ sinkStatusOk → root = none) := by
  unfold SinkMaterializeWithDenotes at hden
  try dsimp only at hden
  rcases hden with ⟨_, _, _, _, _, _, _, _, _, _, h11, _, _⟩
  exact h11 root m' status reason offset hr hmwf

theorem sinkWitnessValueResult_of_source
    {sinkOps : SinkWalkOps sampleSingletons sinkWitnessEnv}
    (hsink : SinkWalkOps.Spec sampleSingletons sinkWitnessEnv sinkOps)
    {ext : SinkMaterializeExternOps sampleSingletons sinkWitnessEnv}
    (hext : SinkMaterializeExternOps.Spec sampleSingletons sinkWitnessEnv ext)
    (bs : List UInt8) (n : Nat) (r : SinkMaterializeWithResult)
    (hrDef : sinkMaterializeWithSource sampleSingletons m1Alloc sinkWitnessEnv
      m1Alloc_admissible sinkWitnessEnv_sequence sinkOps ext
      (sinkWitnessMem bs) sinkWitnessDoc n sinkWitnessOutDesc = r)
    (status reason offset : Nat)
    (hshape : sinkWitnessValueShape r status reason offset = true)
    (hn : n < 2 ^ 64) (hnlen : n ≤ bs.length) :
    sinkWitnessValueResult r status reason offset := by
  obtain ⟨root, m', hrval, hroot3, hrootNone⟩ :=
    sinkWitnessValueShape_spec hshape
  have hden := sinkMaterializeWith_source_denotation_core
    m1Alloc_admissible sinkWitnessEnv_sequence sinkOps hsink ext hext
    (sinkWitnessMem bs) sinkWitnessDoc n sinkWitnessOutDesc
    (sinkWitnessMem_wf bs) (sinkWitnessDoc_live bs)
    (sinkWitnessDoc_readable bs hnlen) (sinkWitnessOutDesc_hout bs)
    hn r hrDef
  have h11 := sinkDenotes_value_readback hden hrval (sinkWitnessMem_wf bs)
  have h3own : (3 : ObjId) ∈ sampleInvocation.owned := by decide
  have h3live : sampleInvocation.heap.live 3 = true := by decide
  have hrootOk : status = sinkStatusOk →
      ∃ o : ObjId, root = some o ∧
        o ∈ sampleInvocation.owned ∧
        sampleInvocation.heap.live o = true := by
    intro hst
    exact ⟨3, hroot3 hst, h3own, h3live⟩
  rw [hrval]
  exact ⟨rfl, rfl, rfl, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1,
    h11.1, hrootOk, hrootNone⟩

theorem sinkWitnessITResult :
    sinkWitnessValueResult
      (sinkWitnessDefault [] (sinkMaxInput + 1)
        sinkWitnessSinkOps sinkWitnessExternOps)
      sinkStatusInputTooLong sinkRejectNone (sinkMaxInput + 1) := by
  have hIT : sinkMaxInput + 1 > sinkMaxInput ∨
      sinkMaxInput + 1 > sinkInputBound := Or.inl (by decide)
  have hr : sinkMaterializeWithSource sampleSingletons m1Alloc sinkWitnessEnv
      m1Alloc_admissible sinkWitnessEnv_sequence sinkWitnessSinkOps
      sinkWitnessExternOps (sinkWitnessMem []) sinkWitnessDoc
      (sinkMaxInput + 1) sinkWitnessOutDesc =
      .value none
        (sinkWriteOutcome (sinkWitnessMem []) sinkWitnessOutDesc
          sinkStatusInputTooLong sinkRejectNone (sinkMaxInput + 1))
        sinkStatusInputTooLong sinkRejectNone (sinkMaxInput + 1) := by
    unfold sinkMaterializeWithSource
    dsimp only
    rw [if_pos hIT]
  have hout := sinkWitnessOutDesc_hout ([] : List UInt8)
  obtain ⟨cOut, hcOut, houtExt⟩ := hout.2.2
  have hdir := sinkDirect_result_facts (m := sinkWitnessMem [])
    (outDesc := sinkWitnessOutDesc) (cOut := cOut)
    (status := sinkStatusInputTooLong) (reason := sinkRejectNone)
    (offset := sinkMaxInput + 1) (sinkWitnessMem_wf []) hcOut
    (by decide : sinkStatusInputTooLong < 2 ^ 64)
    (by decide : sinkRejectNone < 2 ^ 64)
    (by decide : sinkMaxInput + 1 < 2 ^ 64)
  unfold sinkWitnessDefault sinkWitnessRun
  rw [hr]
  exact ⟨rfl, rfl, rfl, hdir.2.1, hdir.2.2.1, hdir.2.2.2, hdir.1,
    (by intro hbad
        exact absurd hbad
          (by decide : sinkStatusInputTooLong ≠ sinkStatusOk)),
      (by intro _; rfl)⟩

/-- Non-vacuity witnesses for `sink.materializeWith` over concrete documents,
the pinned singletons/environment, `m1Alloc` and concrete `SinkWalkOps`/extern
oracle pairs: every walk result mapping, input-too-long, BOM, bad UTF-8,
malloc failure, block boundaries `63/64/65/128`, valid non-ASCII, and
noncharacter-guarded walk, each with exact status/reason/offset and ownership
and free facts (`m'.WF`, `Outcome` field readbacks, staged cell release).
The source `status_out_of_capacity` mapping arm needs a non-depth walk-limit
reason or a zero-refuse-reason abort; the closed walk model emits only the
depth-exceeded limit and the noncharacter abort, so the reachable refusal arms
are witnessed above. -/
theorem sinkWitnessDeepDoc_getD (i : Nat) :
    (sinkWitnessDeepDoc 1300).getD i 0 =
      (if i < 1300 then (0x5B : UInt8) else
        if i < 2600 then 0x5D else 0) := by
  unfold sinkWitnessDeepDoc
  by_cases h1 : i < 1300
  · have hlen : i < (List.replicate 1300 (0x5B : UInt8)).length := by
      rw [List.length_replicate]
      exact h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
    rw [List.getElem?_replicate]
    simp [h1]
  · have hlen : (List.replicate 1300 (0x5B : UInt8)).length ≤ i := by
      rw [List.length_replicate]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen]
    by_cases h2 : i < 2600
    · have hsub : i - 1300 < 1300 := by omega
      rw [List.getElem?_replicate]
      simp [h1, h2, hsub]
    · have hsub : ¬ i - 1300 < 1300 := by omega
      rw [List.getElem?_replicate]
      simp [h1, h2, hsub]

theorem sinkWitnessDeepDocumentBytes :
    sinkDocumentBytes sinkWitnessDoc
      (sinkWitnessMem (sinkWitnessDeepDoc 1300)) =
      (fun i : Nat => if i < 1300 then (0x5B : UInt8) else
        if i < 2600 then 0x5D else 0) := by
  funext i
  have h := sinkWitnessDeepDoc_getD i
  simpa [sinkDocumentBytes, sinkWitnessMem, sinkWitnessDoc,
    sinkWitnessDocumentCell] using h

theorem sinkWitnessDeepEntryAuto (ent : Nat → Nat)
    (blk0 nblk : Nat) :
    sinkWitnessDeepExternOps.entry_auto ent blk0 nblk (fun _ => 0) 0 =
      { k := 1025, ep := fun j => if j < 1025 then j else 0 } := by
  unfold sinkWitnessDeepExternOps sinkWitnessExternOpsFor sinkWitnessEntryAuto
  refine SinkEntryAutoResult.ext ?_ ?_
  · simp [List.length_range]
  · funext j
    by_cases hj : j < 1025
    · have hget : (List.range 1025)[j]? = some j := by
        simp [List.getElem?_range, hj]
      simp [hget, hj]
    · have hget : (List.range 1025)[j]? = none := by
        simp [List.getElem?_range, hj]
      simp [hget, hj]

theorem sinkWitnessDeepSentinels :
    sinkWriteSentinels (fun j => if j < 1025 then j else 0) 1025 2600 =
      (fun j => if j < 1025 then j else
        if j < 1033 then 2600 else 0) := by
  funext j
  unfold sinkWriteSentinels sinkIsSentinelSlot sinkFlatSentinels
  by_cases h1 : j < 1025
  · have hcond : ¬ (j ≥ 1025 ∧ j < 1025 + 8) := by omega
    have hdec : decide (j ≥ 1025 ∧ j < 1025 + 8) = false :=
      decide_eq_false hcond
    simp [hdec, h1]
  · by_cases h2 : j < 1033
    · have hcond : j ≥ 1025 ∧ j < 1025 + 8 := by omega
      have hdec : decide (j ≥ 1025 ∧ j < 1025 + 8) = true :=
        decide_eq_true hcond
      simp [hdec, h1, h2]
    · have hcond : ¬ (j ≥ 1025 ∧ j < 1025 + 8) := by omega
      have hdec : decide (j ≥ 1025 ∧ j < 1025 + 8) = false :=
        decide_eq_false hcond
      simp [hdec, h1, h2]

theorem sinkRange_getD (n j : Nat) (hj : j < n) :
    (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem?_getD]
  simp [List.getElem?_range, hj]

theorem sinkRangeAllLt (n bound : Nat) (h : n ≤ bound) :
    (List.range n).all (fun x => decide (x < bound)) = true := by
  rw [List.all_eq_true]
  intro x hx
  have hxlt : x < n := List.mem_range.mp hx
  exact decide_eq_true (by omega)

theorem sinkWitnessDeepEntries_sorted :
    ∀ j, j + 1 < (List.range 1025).length →
      (List.range 1025).getD j 0 < (List.range 1025).getD (j + 1) 0 := by
  intro j hj
  have hjlen : j + 1 < 1025 := by simpa using hj
  have h1 := sinkRange_getD 1025 j (by omega)
  have h2 := sinkRange_getD 1025 (j + 1) (by omega)
  rw [h1, h2]
  omega

def sinkWitnessDeepWin : Nat -> UInt8 :=
  fun k => if k < 1300 then 0x5B else if k < 2600 then 0x5D else 0

def sinkWitnessDeepEp : Nat -> Nat :=
  fun j => if j < 1025 then j else if j < 1033 then 2600 else 0

def sinkWitnessDeepArgs (xp : Nat -> Nat) (sink : FusedDomState) :
    SinkWalkArgs FusedDomState where
  win := sinkWitnessDeepWin
  n := 2600
  ep := sinkWitnessDeepEp
  xp := xp
  nxp := 0
  any_hi := false
  max_depth := sinkStagingMaxDepth
  sink := sink
  refuse_reason := 0
  refuse_offset := 0
  sink_error := none

theorem sinkWitnessDeepWindowBody :
    sinkWindowBody (sinkDocumentBytes sinkWitnessDoc
      (sinkWitnessMem (sinkWitnessDeepDoc 1300))) 2600 =
      sinkWitnessDeepWin := by
  funext k
  rw [sinkWitnessDeepDocumentBytes]
  unfold sinkWindowBody sinkStagedWindowView sinkPadBefore sinkPadAfter
    sinkWitnessDeepWin
  have hsub : 3 + k - 3 = k := by omega
  by_cases h1 : k < 1300
  · have hb3 : ¬ 3 + k < 3 := by omega
    have hin : 3 + k < 3 + 2600 := by omega
    simp [h1, hb3, hin, hsub]
  · by_cases h2 : k < 2600
    · have hb3 : ¬ 3 + k < 3 := by omega
      have hin : 3 + k < 3 + 2600 := by omega
      simp [h1, h2, hb3, hin, hsub]
    · have hb3 : ¬ 3 + k < 3 := by omega
      have hnin : ¬ 3 + k < 3 + 2600 := by omega
      by_cases h3 : 3 + k < 3 + 2600 + 128
      · simp [h1, h2, hb3, hnin, h3]
      · simp [h1, h2, hb3, hnin, h3]

theorem sinkWitnessDeepBlocks :
    let blocks := sinkBlockLoop sinkWitnessDeepExternOps sinkWitnessDeepWin 2600
    blocks.nxp = 0 ∧ Nat.land blocks.ascii_or 0x80 = 0 := by
  dsimp only
  decide

theorem sinkDeep_value_limit (m : Nat) (hm : m ≤ 1024) :
    ∀ (c : SinkCtx FusedDomState),
      c.n = 2600 ->
      c.depth_lim = 1024 ->
      (∀ i, 1024 - m ≤ i -> i ≤ 1024 -> c.ep i = i) ->
      (∀ i, 1024 - m ≤ i -> i ≤ 1024 -> c.b i = 0x5B) ->
      let d := 1024 - m
      let out := sinkValueAtTokenAux sinkWitnessRootSettingOps
        witnessPassExterns witnessNoGap true false (5 + 3 * m)
        c d d (d + 1)
      out.2.2 = swWalkLimit ∧ out.1.err_offset = 1024 ∧
        out.1.err_reason = swReasonDepthExceeded := by
  induction m with
  | zero =>
      intro c hn hdl hep hb
      dsimp only
      have hge : ¬ (1024 : Nat) ≥ c.n := by rw [hn]; omega
      have hb0 : c.b 1024 = 0x5B := hb 1024 (by omega) (by omega)
      have hbr : c.b 1024 ≠ 0x7B := by rw [hb0]; decide
      have hlim : (1024 : Nat) ≥ c.depth_lim := by rw [hdl]; omega
      have hout := sinkValueAtTokenAux_array_limit
        sinkWitnessRootSettingOps witnessPassExterns witnessNoGap true false
        4 c 1024 1024 1025 hge hbr hb0 hlim
      rw [hout]
      exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
      intro c hn hdl hep hb
      dsimp only
      let d := 1024 - (m + 1)
      have hd1 : d + 1 = 1024 - m := by omega
      have hd2 : d + 2 = 1024 - m + 1 := by omega
      have hd_n : ¬ d ≥ c.n := by rw [hn]; omega
      have hb_d : c.b d = 0x5B := hb d (by omega) (by omega)
      have hbr_d : c.b d ≠ 0x7B := by rw [hb_d]; decide
      have hd_lim : ¬ d ≥ c.depth_lim := by rw [hdl]; omega
      let c2 : SinkCtx FusedDomState := { c with sink := c.sink, k := d + 1 }
      have hc2_n : c2.n = 2600 := by simpa [c2] using hn
      have hc2_d : c2.depth_lim = 1024 := by simpa [c2] using hdl
      have hc2_ep : ∀ i, 1024 - m ≤ i -> i ≤ 1024 -> c2.ep i = i := by
        intro i hi1 hi2
        simpa [c2] using hep i (by omega) hi2
      have hc2_b : ∀ i, 1024 - m ≤ i -> i ≤ 1024 -> c2.b i = 0x5B := by
        intro i hi1 hi2
        simpa [c2] using hb i (by omega) hi2
      let outV : SinkCtx FusedDomState × Nat × Nat :=
        sinkValueAtTokenAux sinkWitnessRootSettingOps witnessPassExterns
          witnessNoGap true false (5 + 3 * m) c2 (d + 1) (d + 1) (d + 2)
      have hIH := ih (by omega) c2 hc2_n hc2_d hc2_ep hc2_b
      dsimp only at hIH
      have hIH' : outV.2.2 = swWalkLimit ∧ outV.1.err_offset = 1024 ∧
          outV.1.err_reason = swReasonDepthExceeded := by
        simpa [outV, hd1, hd2] using hIH
      obtain ⟨hVcode, hVoff, hVrea⟩ := hIH'
      have hep_d1 : c2.ep (d + 1) = d + 1 := by
        apply hc2_ep (d + 1) <;> omega
      have houtV : sinkValueAtTokenAux sinkWitnessRootSettingOps
          witnessPassExterns witnessNoGap true false (5 + 3 * m)
          c2 (c2.ep (d + 1)) (d + 1) ((d + 1) + 1) = outV := by
        rw [hep_d1]
      have hfail : outV.2.2 ≠ swWalkOk := by
        rw [hVcode]
        decide
      have hstep := sinkArrayStepAux_value_fail sinkWitnessRootSettingOps
        witnessPassExterns witnessNoGap true false (5 + 3 * m) c2 (d + 1)
        (d + 1) outV houtV hfail
      have hstepK : sinkArrayStepAux sinkWitnessRootSettingOps
          witnessPassExterns witnessNoGap true false ((5 + 3 * m) + 1)
          c2 (d + 1) (d + 1) = (outV.1, swWalkLimit) := by
        simpa [hVcode] using hstep
      have hpLoop : ¬ c2.ep c2.k ≥ c2.n := by
        have hk : c2.k = d + 1 := rfl
        rw [hk, hep_d1, hc2_n]
        omega
      have hbLoop : c2.b (c2.ep c2.k) ≠ 0x5D := by
        have hk : c2.k = d + 1 := rfl
        rw [hk, hep_d1]
        have hb1 : c2.b (d + 1) = 0x5B := by
          apply hc2_b (d + 1) <;> omega
        rw [hb1]
        decide
      have hloop : sinkArrayLoopAux sinkWitnessRootSettingOps
          witnessPassExterns witnessNoGap true false ((5 + 3 * m) + 2)
          c2 (d + 1) = (outV.1, swWalkLimit) := by
        have hlv := sinkArrayLoopAux_value sinkWitnessRootSettingOps
          witnessPassExterns witnessNoGap true false ((5 + 3 * m) + 1)
          c2 (d + 1) hpLoop hbLoop
        have hk : c2.k = d + 1 := rfl
        rw [hk] at hlv
        rw [hlv]
        exact hstepK
      have hout := sinkValueAtTokenAux_array_loop_fail
        sinkWitnessRootSettingOps witnessPassExterns witnessNoGap true false
        ((5 + 3 * m) + 2) c d d (d + 1) c.sink outV.1 swWalkLimit
        hd_n hbr_d hb_d hd_lim (by rfl) hloop
        (by decide : swWalkLimit ≠ swWalkOk)
      rw [show 5 + 3 * (m + 1) = ((5 + 3 * m) + 2) + 1 by omega]
      rw [hout]
      exact ⟨rfl, hVoff, hVrea⟩

theorem sinkWitnessDeepParse (xp : Nat -> Nat) (sink : FusedDomState) :
    let a := sinkWitnessDeepArgs xp sink
    let c0 := sinkWalkInitialCtx a
    let c1 : SinkCtx FusedDomState := { c0 with k := 1 }
    sinkParseValueAtAux sinkWitnessRootSettingOps witnessPassExterns
      witnessNoGap true false 3077 c0 0 =
      let out := sinkValueAtTokenAux sinkWitnessRootSettingOps
        witnessPassExterns witnessNoGap true false 3077 c1 0 0 1
      ({ out.1 with k := out.2.1 }, out.2.2) := by
  dsimp only
  rw [sinkParseValueAtAux_eq]
  dsimp only
  let a := sinkWitnessDeepArgs xp sink
  let c0 := sinkWalkInitialCtx a
  let c1 : SinkCtx FusedDomState := { c0 with k := 1 }
  have hk0 : c0.k = 0 := rfl
  have hb : c0.ep c0.k = 0 := by
    change sinkWitnessDeepEp 0 = 0
    simp [sinkWitnessDeepEp]
  try simp only [hk0, hb]
  rfl

set_option maxHeartbeats 950000

theorem sinkWitnessDeepWalk_limit (xp : Nat -> Nat)
    (sink : FusedDomState) :
    let wr := sinkWalkModel sinkWitnessRootSettingOps witnessPassExterns
      witnessNoGap true false 1025 (sinkWitnessDeepArgs xp sink)
    wr.2 = swWalkLimit ∧ wr.1.err_offset = 1024 ∧
      wr.1.err_reason = swReasonDepthExceeded := by
  dsimp only
  let a := sinkWitnessDeepArgs xp sink
  let c0 := sinkWalkInitialCtx a
  let c1 : SinkCtx FusedDomState := { c0 with k := 1 }
  have hc1_n : c1.n = 2600 := rfl
  have hc1_d : c1.depth_lim = 1024 := by
    change swDepthLim sinkStagingMaxDepth = 1024
    decide
  have hc1_ep : ∀ i, 1024 - 1024 ≤ i -> i ≤ 1024 -> c1.ep i = i := by
    intro i hi1 hi2
    have hlt : i < 1025 := by omega
    change sinkWitnessDeepEp i = i
    simp [sinkWitnessDeepEp, hlt]
  have hc1_b : ∀ i, 1024 - 1024 ≤ i -> i ≤ 1024 -> c1.b i = 0x5B := by
    intro i hi1 hi2
    have hi : i < 1300 := by omega
    change sinkWitnessDeepWin i = 0x5B
    simp [sinkWitnessDeepWin, hi]
  have hV := sinkDeep_value_limit 1024 (Nat.le_refl 1024) c1 hc1_n hc1_d hc1_ep hc1_b
  dsimp only at hV
  have hfuel : swWalkFuel 1025 a = 3077 := by
    have hD : swDepthLim sinkStagingMaxDepth = 1024 := by decide
    have hmax : a.max_depth = sinkStagingMaxDepth := rfl
    unfold swWalkFuel swFuelV
    rw [hmax, hD]
    decide
  let tok := sinkValueAtTokenAux sinkWitnessRootSettingOps
    witnessPassExterns witnessNoGap true false 3077 c1 0 0 1
  have hcode : tok.2.2 = swWalkLimit := hV.1
  have hoff : tok.1.err_offset = 1024 := hV.2.1
  have hrea : tok.1.err_reason = swReasonDepthExceeded := hV.2.2
  have hparseEq : sinkParseValueAtAux sinkWitnessRootSettingOps
      witnessPassExterns witnessNoGap true false 3077 c0 0 =
      ({ tok.1 with k := tok.2.1 }, swWalkLimit) := by
    rw [sinkWitnessDeepParse xp sink]
    dsimp only
    rw [hcode]
  have hmodel : sinkWalkModel sinkWitnessRootSettingOps witnessPassExterns
      witnessNoGap true false 1025 (sinkWitnessDeepArgs xp sink) =
      ({ tok.1 with k := tok.2.1 }, swWalkLimit) := by
    unfold sinkWalkModel
    rw [hfuel]
    exact sinkWalk_parse_fail sinkWitnessRootSettingOps witnessPassExterns
      witnessNoGap true false 3077 a ({ tok.1 with k := tok.2.1 })
      swWalkLimit hparseEq (by decide : swWalkLimit ≠ swWalkOk)
  rw [hmodel]
  exact ⟨rfl, hoff, hrea⟩
end Zjson.ParserProof.FusedRefinement
