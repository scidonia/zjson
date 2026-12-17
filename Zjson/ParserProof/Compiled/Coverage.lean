/-
# The composed access coverage at one staged state

This module connects the two existing halves of the selected Zig entry's
entry-buffer access story at one staged state, and states the gap that remains.

The walk half is `WalkHeapSafe` (`ReleaseFast/Public/Walk.lean`), the
repository's existing access conjunction for the walk; the entry-buffer half is
I1's producer/consumer result (`ParserProof/Compiled/Production.lean`).  The
composition is the identity `st.ep = entryArray st.doc st.n`, the `Spec`-unfolded
form of the existing `staged_ep_spec`.  `JSONAccessSafe` conjoins the walk half,
that identity, the staging `xp` bound, the producer run, the entry-buffer
representation, and I1's per-index read and guard facts on `[0, K_m + 8)`, where
`K_m = (stage1Positions (docU8 st.doc st.n)).length`.

`jsonAccessSafe_of_premises` derives the predicate from exactly `AdapterPre`,
`StageRun`, `InitLink`, `st.n = c.n`, `EntriesBase` and `MaskWords`.

## Boundary

The one typed obligation about a compiled unit's behavior beyond these modeled
rows is `MaskWords`: the linked classifier publishes the specification's four
mask words.  It is a hypothesis because no Lean term executes the linked
object.  The other five rows a whole-entry claim would still need are register
facts, not proofs of the units: a typed correspondence for a unit with no Lean
term would be vacuous or a new axiom
(`ParserProof/Consume/Assumptions.lean`).  `CoverageObligation` names them and
maps the five that have one to their `TrustedRow`; the fallback mapping names
the nearest register row, not an identity of propositions.

No `Ptr.read?`, `CheckedPtrRead` or `flatEpLoad` fact about the entry buffer is
claimed at or past `K_m + 8`.  `modeledRows_cutoff` shows the modeled read row is
false at that slot, and `modeledRows_stream_undetermined` shows the modeled words
do not fix the published stream without `MaskWords`.  The walk half's `st.n + 8`
quantification and `EntriesRep.writable`'s `cap`-wide write-fault-freedom are
separate modeled facts about the model array and the heap, not read facts past
the cutoff.

No claim is made for any of the following: a consumer cursor invariant (Q2);
the compiled emitter's returned cursor (Q8(a)); a compiled/native
correspondence, ABI fidelity or compiler/link refinement; the residual C units'
semantics; physical-store fidelity; any whole-JSON or whole-entry access claim.
-/
import Zjson.ParserProof.Compiled.Production
import Zjson.ReleaseFast.Body.Fixtures
import Zjson.ReleaseFast.Public.Walk
import Zjson.ParserProof.Consume.Assumptions
import Zjson.ReleaseFast.Boundary.Register
import Zjson.ReleaseFast.Safety.Boundary

set_option autoImplicit false

namespace Zjson.ParserProof.Compiled

open LeanLLVM
open LeanLLVM.JSON
open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Provenance
open Zjson.ParserProof.Consume
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Public
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin

/-! ## The staged entry array is the model's entry array -/

/-- The staged entry array is the model's entry array, in the spelling of the
existing `Spec` relation: the `Spec`-unfolded form of `staged_ep_spec`, not a
new fact. -/
theorem staged_ep_entryArray {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) :
    st.ep = entryArray st.doc st.n := by
  simpa [Spec] using staged_ep_spec h

/-! ## The same slot, both spellings -/

theorem staged_ep_getD_eq_entryArray {st : Staged}
    (hep : st.ep = entryArray st.doc st.n) {k : Nat}
    (hk : k < (stage1Positions (docU8 st.doc st.n)).length + 8) :
    st.ep.getD k 0 = (entryArray st.doc st.n).getD k st.n := by
  rw [hep, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by
      rw [entryArray_length]
      have hle := stage1Positions_docU8_length_le st.doc st.n
      omega)]
  rfl

/-! ## The modeled-rows predicate -/

/-- The modeled access rows at one staged state. The walk half is the repository's
existing `WalkHeapSafe`, not a second convention. -/
def JSONAccessSafe (st : Staged) (h : Heap) (c : Ctor) (p : PtrDesc) (cap : Nat)
    (h' : Heap) : Prop :=
  WalkHeapSafe st h c (armConfig (dispatchArm st.nxp st.anyHi)) ∧
  st.ep = entryArray st.doc st.n ∧
  st.nxp ≤ st.xp.length ∧
  flatProducer p h st.n (stage1Positions (docU8 st.doc st.n)) = .ok h' ∧
  EntriesRep h' p cap st.n (stage1Positions (docU8 st.doc st.n)) ∧
  (∀ k, k < (stage1Positions (docU8 st.doc st.n)).length →
    Ptr.read? p h' k = .ok ((entryArray st.doc st.n).getD k st.n) ∧
      CheckedPtrRead p h' k) ∧
  (∀ k, (stage1Positions (docU8 st.doc st.n)).length ≤ k →
    k < (stage1Positions (docU8 st.doc st.n)).length + 8 →
    Ptr.read? p h' k = .ok ((entryArray st.doc st.n).getD k st.n) ∧
      CheckedPtrRead p h' k) ∧
  (∀ k, k < (stage1Positions (docU8 st.doc st.n)).length →
    flatEpLoad p h' st.n k = some ((entryArray st.doc st.n).getD k st.n)) ∧
  (∀ k, (stage1Positions (docU8 st.doc st.n)).length ≤ k →
    k < (stage1Positions (docU8 st.doc st.n)).length + 8 →
    flatEpLoad p h' st.n k = none)

/-! ## Derivation from the exact existing premises -/

theorem jsonAccessSafe_of_premises
    {a : AdapterInput} {st : Staged} {h : Heap} {c : Ctor} {p : PtrDesc} {cap : Nat}
    (q d im sp : Nat → BitVec 64)
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hlink : InitLink h c (stagedState st)) (hn : st.n = c.n)
    (hbase : EntriesBase h p cap st.n)
    (hmask : MaskWords (docU8 st.doc st.n) q d im sp) :
    ∃ h' : Heap, JSONAccessSafe st h c p cap h' := by
  obtain ⟨h', hrun', hrep⟩ :=
    emitted_entriesRep_stage1 (doc := st.doc) (n := st.n) q d im sp hbase hmask
  exact ⟨h', walkAdmitted_memSafe hpre hrun hlink hn,
    staged_ep_entryArray hrun, (staged_fields hrun).xpLen, hrun', hrep,
    fun k hk => emitted_read_entry (doc := st.doc) (n := st.n) hrep hk,
    fun k hk hk' => emitted_read_sentinel (doc := st.doc) (n := st.n) hrep hk hk',
    fun k hk => emitted_flatGuard_entry (doc := st.doc) (n := st.n) hrep hk,
    fun k hk hk' => emitted_flatGuard_sentinel (doc := st.doc) (n := st.n) hrep hk hk'⟩

/-! ## The entry-buffer half is I1's producer-consumer result -/

theorem jsonAccessSafe_entryBuffer
    {st : Staged} {h : Heap} {c : Ctor} {p : PtrDesc} {cap : Nat} {h' : Heap}
    (hsafe : JSONAccessSafe st h c p cap h') {k : Nat}
    (hk : k < (stage1Positions (docU8 st.doc st.n)).length) :
    flatProducer p h st.n (stage1Positions (docU8 st.doc st.n)) = .ok h' ∧
    Ptr.read? p h' k = .ok ((entryArray st.doc st.n).getD k st.n) ∧
    flatEpLoad p h' st.n k = some ((entryArray st.doc st.n).getD k st.n) ∧
    CheckedPtrRead p h' k := by
  unfold JSONAccessSafe at hsafe
  obtain ⟨-, -, -, hprod, -, hread, -, hguard, -⟩ := hsafe
  exact ⟨hprod, (hread k hk).1, hguard k hk, (hread k hk).2⟩

/-! ## The sentinel window at the staged array -/

theorem jsonAccessSafe_sentinelWindow
    {st : Staged} {h : Heap} {c : Ctor} {p : PtrDesc} {cap : Nat} {h' : Heap}
    (hsafe : JSONAccessSafe st h c p cap h') {k : Nat}
    (hk : (stage1Positions (docU8 st.doc st.n)).length ≤ k)
    (hk' : k < (stage1Positions (docU8 st.doc st.n)).length + 8) :
    Ptr.read? p h' k = .ok ((entryArray st.doc st.n).getD k st.n) ∧
      CheckedPtrRead p h' k ∧
    flatEpLoad p h' st.n k = none := by
  unfold JSONAccessSafe at hsafe
  obtain ⟨-, -, -, -, -, -, hread, -, hguard⟩ := hsafe
  exact ⟨(hread k hk hk').1, (hread k hk hk').2, hguard k hk hk'⟩

/-! ## The missing obligations, named -/

/-- The obligations a whole-entry access claim would still need. The only typed
obligation about a compiled unit's behavior this tree cannot discharge is the mask
row; for a unit with no Lean term a typed correspondence proposition would be
vacuous or a new axiom, so the row is named in the repository's register idiom and
mapped to its `TrustedRow`. -/
inductive CoverageObligation where
  | classifierMasks
  | fallbackSemantics
  | escapeExpandSemantics
  | externBodies
  | compiledNativeCorrespondence
  | compilerRefinement
deriving Repr, DecidableEq

def CoverageObligation.statement : CoverageObligation → String
  | .classifierMasks =>
      "the linked classifier publishes the specification's four mask words"
  | .fallbackSemantics =>
      "the committed fallback `leanllvm_json_tape` satisfies the producer contract on the `cap < n` or `max_tokens < n` branch"
  | .escapeExpandSemantics =>
      "the escape expander `leanllvm_json_escape_expand` refines the model's string-body step"
  | .externBodies =>
      "the five llzig_* extern bodies satisfy their recorded contracts"
  | .compiledNativeCorrespondence =>
      "the model's extents, bytes and scalars agree with the compiled pinned state, and the calling convention is as recorded"
  | .compilerRefinement =>
      "the pinned Zig/C sources compile and link to the selected objects"

/-- The nearest register row for each of the five mapped obligations. The fallback
mapping names the branch's only register entry, not an identity of propositions: the row states a
compile-time selection with no runtime fallback, while the obligation asks for the
committed fallback body's producer contract. -/
def CoverageObligation.row : CoverageObligation → Option TrustedRow
  | .classifierMasks => none
  | .fallbackSemantics => some (.safety .noFallback)
  | .escapeExpandSemantics => some .escapeListRepresentation
  | .externBodies => some (.safety .externBodyTrust)
  | .compiledNativeCorrespondence => some (.safety .cMemoryAbiFidelity)
  | .compilerRefinement => some (.safety .stockZigTranscription)

def coverageObligations : List CoverageObligation :=
  [.classifierMasks, .fallbackSemantics, .escapeExpandSemantics, .externBodies,
   .compiledNativeCorrespondence, .compilerRefinement]

/-! ## The register is complete, named, and inside `walkEntryRows` -/

theorem coverageObligations_complete (o : CoverageObligation) :
    o ∈ coverageObligations := by
  cases o <;> decide

theorem coverageObligations_named :
    coverageObligations.all (fun o => decide (o.statement ≠ "")) = true := by
  decide

theorem coverageObligation_rows {o : CoverageObligation} {r : TrustedRow}
    (h : o.row = some r) : r ∈ walkEntryRows := by
  cases o with
  | classifierMasks => simp [CoverageObligation.row] at h
  | fallbackSemantics =>
      simp only [CoverageObligation.row, Option.some.injEq] at h
      subst r
      decide
  | escapeExpandSemantics =>
      simp only [CoverageObligation.row, Option.some.injEq] at h
      subst r
      decide
  | externBodies =>
      simp only [CoverageObligation.row, Option.some.injEq] at h
      subst r
      decide
  | compiledNativeCorrespondence =>
      simp only [CoverageObligation.row, Option.some.injEq] at h
      subst r
      decide
  | compilerRefinement =>
      simp only [CoverageObligation.row, Option.some.injEq] at h
      subst r
      decide

/-! ## The obligations structure -/

/-- What a whole-entry access claim needs beyond the modeled rows. -/
structure WholeEntryObligations (st : Staged) (q d im sp : Nat → BitVec 64) : Prop where
  masks : MaskWords (docU8 st.doc st.n) q d im sp
  externBodies : TrustedExterns
  abi : CForeignABI
  pins : ExternPins
  fallbackRow : CoverageObligation.fallbackSemantics ∈ coverageObligations
  escapeExpandRow : CoverageObligation.escapeExpandSemantics ∈ coverageObligations
  compiledNativeRow : CoverageObligation.compiledNativeCorrespondence ∈ coverageObligations
  compilerRefinementRow : CoverageObligation.compilerRefinement ∈ coverageObligations

theorem wholeEntryObligations_mask_only {st : Staged} {q d im sp : Nat → BitVec 64}
    (hmask : MaskWords (docU8 st.doc st.n) q d im sp) :
    WholeEntryObligations st q d im sp := by
  exact ⟨hmask, trustedExterns, cForeignABI, externPins,
    by decide, by decide, by decide, by decide⟩

/-! ## The modeled words do not determine the stream -/

theorem modeledRows_stream_undetermined :
    emittedPositions (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (docU8 [0x5B, 0x30, 0x5D] 3) ≠
      emittedPositions (maskQuote (docU8 [0x5B, 0x30, 0x5D] 3))
        (maskDelim (docU8 [0x5B, 0x30, 0x5D] 3))
        (maskInStr (docU8 [0x5B, 0x30, 0x5D] 3))
        (maskSpace (docU8 [0x5B, 0x30, 0x5D] 3))
        (docU8 [0x5B, 0x30, 0x5D] 3) := by
  rw [emittedPositions_eq_stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)
    (maskQuote (docU8 [0x5B, 0x30, 0x5D] 3))
    (maskDelim (docU8 [0x5B, 0x30, 0x5D] 3))
    (maskInStr (docU8 [0x5B, 0x30, 0x5D] 3))
    (maskSpace (docU8 [0x5B, 0x30, 0x5D] 3))
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩]
  exact emitted_mask_row_load_bearing

/-! ## The modeled read row is false at the cutoff slot -/

theorem modeledRows_cutoff {doc : List Nat} {n : Nat}
    (hnb : n < 2 ^ 30) (hn : 0 < n)
    (hk : (stage1Positions (docU8 doc n)).length < n) :
    ∃ h' : Heap,
      flatProducer (epWitnessPtr n) (epPreHeap n) n
          (stage1Positions (docU8 doc n)) = .ok h' ∧
      Ptr.read? (epWitnessPtr n) h'
          ((stage1Positions (docU8 doc n)).length + 8) ≠
        .ok ((entryArray doc n).getD
          ((stage1Positions (docU8 doc n)).length + 8) n) := by
  obtain ⟨h', hrun, hget, hread⟩ := emitted_cutoff_tight hnb hn hk
  refine ⟨h', hrun, ?_⟩
  rw [hread, hget]
  intro h
  cases h

/-! ## The separation result, in one theorem -/

theorem jsonAccessSafe_separation :
    (emittedPositions (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (docU8 [0x5B, 0x30, 0x5D] 3) ≠
      emittedPositions (maskQuote (docU8 [0x5B, 0x30, 0x5D] 3))
        (maskDelim (docU8 [0x5B, 0x30, 0x5D] 3))
        (maskInStr (docU8 [0x5B, 0x30, 0x5D] 3))
        (maskSpace (docU8 [0x5B, 0x30, 0x5D] 3))
        (docU8 [0x5B, 0x30, 0x5D] 3)) ∧
    (∃ h' : Heap,
      flatProducer (epWitnessPtr 3) (epPreHeap 3) 3
          (stage1Positions (docU8 [0x5B] 3)) = .ok h' ∧
      Ptr.read? (epWitnessPtr 3) h'
          ((stage1Positions (docU8 [0x5B] 3)).length + 8) ≠
        .ok ((entryArray [0x5B] 3).getD
          ((stage1Positions (docU8 [0x5B] 3)).length + 8) 3)) := by
  exact ⟨modeledRows_stream_undetermined,
    modeledRows_cutoff (doc := [0x5B]) (n := 3)
      (by decide) (by decide) (by decide)⟩

/-! ## Non-triviality witnesses -/

def abcAlloc5 : Alloc :=
  ⟨5, fun i => UInt8.ofNat (abcData.getD i 0), fun i => decide (i < 5)⟩

def covHeap : Heap :=
  Heap.setAlloc
    (Heap.setAlloc (Heap.setAlloc Heap.empty 0 (epPreAlloc 5)) 1 abcAlloc5) 2 abcAlloc5

def covCtor : Ctor := ⟨false, false, 600, 5, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩⟩

theorem covInitLink : InitLink covHeap covCtor (stagedState stAbc) := by
  have hlook1 : covHeap.lookup 1 = some abcAlloc5 := by
    simp [covHeap, Heap.lookup, Heap.setAlloc, Heap.empty]
  have hlook2 : covHeap.lookup 2 = some abcAlloc5 := by
    simp [covHeap, Heap.lookup, Heap.setAlloc, Heap.empty]
  refine ⟨rfl, rfl, ⟨abcAlloc5, hlook1, ?_⟩, ⟨abcAlloc5, hlook2, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      have hi5 : i < 5 := by simpa [covCtor] using hi
      simp [abcAlloc5, hi5]
    · intro i hi
      have hi5 : i < 5 := by simpa [covCtor] using hi
      match i with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
      | k + 5 => omega
  · refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      have hi5 : i < 5 := by simpa [covCtor] using hi
      simp [abcAlloc5, hi5]
    · intro i hi
      have hi5 : i < 5 := by simpa [covCtor] using hi
      match i with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
      | k + 5 => omega
  · intro i hi
    have hi5 : i < 5 := by simpa [covCtor] using hi
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | k + 5 => omega
  · have hlen : (stagedState stAbc).doc.length = 5 := by
      simp [stagedState, stAbc, abcData]
    rw [hlen]
    decide
  · have hlen : (stagedState stAbc).win.length = 133 := by
      simp [stagedState, stAbc, paddedWindow, abcData, padAfter]
    rw [hlen]
    decide

theorem covEntriesBase :
    EntriesBase covHeap (epWitnessPtr 5) (blockCount 5 * 64 + 8) 5 := by
  have hlook : covHeap.lookup (epWitnessPtr 5).alloc = some (epPreAlloc 5) := by
    simp [covHeap, epWitnessPtr, Heap.lookup, Heap.setAlloc, Heap.empty]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨epPreAlloc 5, hlook⟩, ?_, rfl, by decide⟩
  intro a ha
  rw [hlook] at ha
  have haa : a = epPreAlloc 5 := by simpa using ha.symm
  rw [haa]
  simp only [epWitnessPtr, epPreAlloc, Ty.bytes_u32]
  omega

theorem covMaskWords :
    MaskWords (docU8 stAbc.doc stAbc.n)
      (maskQuote (docU8 stAbc.doc stAbc.n)) (maskDelim (docU8 stAbc.doc stAbc.n))
      (maskInStr (docU8 stAbc.doc stAbc.n)) (maskSpace (docU8 stAbc.doc stAbc.n)) := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem jsonAccessSafe_witness :
    ∃ h' : Heap,
      JSONAccessSafe stAbc covHeap covCtor (epWitnessPtr 5)
        (blockCount 5 * 64 + 8) h' := by
  exact jsonAccessSafe_of_premises
    (maskQuote (docU8 stAbc.doc stAbc.n)) (maskDelim (docU8 stAbc.doc stAbc.n))
    (maskInStr (docU8 stAbc.doc stAbc.n)) (maskSpace (docU8 stAbc.doc stAbc.n))
    aAbc_pre stAbc_run covInitLink rfl covEntriesBase covMaskWords

/-! ## The closed instances behind the witnesses -/

example : stAbc.ep = entryArray stAbc.doc stAbc.n :=
  staged_ep_entryArray stAbc_run

example :
    stAbc.ep.getD 2 0 = (entryArray stAbc.doc stAbc.n).getD 2 stAbc.n :=
  staged_ep_getD_eq_entryArray (staged_ep_entryArray stAbc_run) (k := 2) (by decide)

example :
    ∃ h' : Heap,
      JSONAccessSafe stAbc covHeap covCtor (epWitnessPtr 5)
          (blockCount 5 * 64 + 8) h' ∧
      flatProducer (epWitnessPtr 5) covHeap stAbc.n
          (stage1Positions (docU8 stAbc.doc stAbc.n)) = .ok h' ∧
      Ptr.read? (epWitnessPtr 5) h' 0 = .ok 0 ∧
      flatEpLoad (epWitnessPtr 5) h' stAbc.n 0 = some 0 ∧
      CheckedPtrRead (epWitnessPtr 5) h' 0 := by
  obtain ⟨h', hsafe⟩ := jsonAccessSafe_witness
  obtain ⟨hrun, hread, hguard, hchecked⟩ :=
    jsonAccessSafe_entryBuffer hsafe (k := 0) (by decide)
  refine ⟨h', hsafe, hrun, ?_, ?_, hchecked⟩
  · rw [hread]
    rfl
  · rw [hguard]
    rfl

example :
    ∃ h' : Heap,
      JSONAccessSafe stAbc covHeap covCtor (epWitnessPtr 5)
          (blockCount 5 * 64 + 8) h' ∧
      Ptr.read? (epWitnessPtr 5) h' 2 = .ok 5 ∧
      CheckedPtrRead (epWitnessPtr 5) h' 2 ∧
      flatEpLoad (epWitnessPtr 5) h' stAbc.n 2 = none := by
  obtain ⟨h', hsafe⟩ := jsonAccessSafe_witness
  obtain ⟨hread, hchecked, hguard⟩ :=
    jsonAccessSafe_sentinelWindow hsafe (k := 2) (by decide) (by decide)
  refine ⟨h', hsafe, ?_, hchecked, hguard⟩
  rw [hread]
  rfl

example :
    WholeEntryObligations stAbc
      (maskQuote (docU8 stAbc.doc stAbc.n)) (maskDelim (docU8 stAbc.doc stAbc.n))
      (maskInStr (docU8 stAbc.doc stAbc.n)) (maskSpace (docU8 stAbc.doc stAbc.n)) :=
  wholeEntryObligations_mask_only covMaskWords

end Zjson.ParserProof.Compiled

#print axioms Zjson.ParserProof.Compiled.staged_ep_entryArray
#print axioms Zjson.ParserProof.Compiled.staged_ep_getD_eq_entryArray
#print axioms Zjson.ParserProof.Compiled.jsonAccessSafe_of_premises
#print axioms Zjson.ParserProof.Compiled.jsonAccessSafe_entryBuffer
#print axioms Zjson.ParserProof.Compiled.jsonAccessSafe_sentinelWindow
#print axioms Zjson.ParserProof.Compiled.coverageObligations_complete
#print axioms Zjson.ParserProof.Compiled.coverageObligations_named
#print axioms Zjson.ParserProof.Compiled.coverageObligation_rows
#print axioms Zjson.ParserProof.Compiled.wholeEntryObligations_mask_only
#print axioms Zjson.ParserProof.Compiled.modeledRows_stream_undetermined
#print axioms Zjson.ParserProof.Compiled.modeledRows_cutoff
#print axioms Zjson.ParserProof.Compiled.jsonAccessSafe_separation
#print axioms Zjson.ParserProof.Compiled.covInitLink
#print axioms Zjson.ParserProof.Compiled.covEntriesBase
#print axioms Zjson.ParserProof.Compiled.covMaskWords
#print axioms Zjson.ParserProof.Compiled.jsonAccessSafe_witness
