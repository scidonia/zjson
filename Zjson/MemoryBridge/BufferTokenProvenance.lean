/-
Unique buffer-token provenance and exact single-record `PyBuffer_Release`.

The C3 `objectGetBuffer` pre-state requires a fresh token (`lookupBufferToken
s tok = none`) and the
`BufferInvariant` (in `Zjson.CPython.BufferProtocol`) requires the active
export tokens to be noduplicate.  Under that invariant, acquisition inserts
one new record with the fresh token, and a successful `PyBuffer_Release` of a
token removes exactly that one export record: it discharges one owned
occurrence of its view object, removes the token from the ledger, preserves
every other owned id, and no other record is dropped.

This is a conditional prerequisite model; the `arbitraryC3Token` wall row
remains exact in `RawPayloadBridge`.  It assumes `BufferInvariant` and does not
prove that shipped source paths establish or maintain that invariant; the
existing duplicate-token counterexample remains a witness that the API post
alone does not imply uniqueness. -/
import Zjson.MemoryBridge.C3Walls
import Zjson.CPython.BufferProtocolChecks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython

/-! ## Lookup and membership helpers -/

theorem lookupBufferTokenList_eq_some_of_mem_nodup {l : List BufferExport}
    {b : BufferExport}
    (hnd : (l.map (fun x => x.token)).Nodup) (hb : b ∈ l) :
    lookupBufferTokenList l b.token = some b := by
  induction l with
  | nil => cases hb
  | cons x rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnotmem, hndrest⟩ := hnd
      rcases List.mem_cons.mp hb with hxb | hrest
      · subst hxb
        simp [lookupBufferTokenList]
      · by_cases h : x.token = b.token
        · exfalso
          have hmem : b.token ∈ rest.map (fun x => x.token) :=
            List.mem_map_of_mem (f := fun x => x.token) hrest
          apply hnotmem
          simpa [h] using hmem
        · simp [lookupBufferTokenList, h, ih hndrest hrest]

theorem lookupBufferToken_eq_some_of_mem_nodup {s : Invocation}
    {b : BufferExport} (hnd : (s.buffers.map (fun x => x.token)).Nodup)
    (hb : b ∈ s.buffers) :
    lookupBufferToken s b.token = some b :=
  lookupBufferTokenList_eq_some_of_mem_nodup hnd hb

/-! ## Acquisition preserves unique tokens -/

theorem acquireBuffer_token_ledger {s : Invocation} {o tok flags : Nat}
    {d : BufferDescriptor} :
    (s.acquireBuffer o tok flags d).buffers =
      { token := tok, viewObj := o, descriptor := d, flags := flags } ::
        s.buffers := rfl

theorem acquireBuffer_preserves_token_nodup {s : Invocation} {o tok flags : Nat}
    {d : BufferDescriptor} (hinv : BufferInvariant s)
    (htok : lookupBufferToken s tok = none) :
    ((s.acquireBuffer o tok flags d).buffers.map (fun b => b.token)).Nodup := by
  rw [acquireBuffer_token_ledger, List.map_cons]
  refine List.nodup_cons.mpr ⟨?_, hinv.1⟩
  intro hmem
  rcases List.mem_map.mp hmem with ⟨b, hb, hbeq⟩
  have hbnot : tok ∉ s.buffers.map (fun b => b.token) :=
    lookupBufferToken_none_not_mem_tokens htok
  have hbtok : b.token = tok := hbeq
  have hm : b.token ∈ s.buffers.map (fun b => b.token) :=
    List.mem_map_of_mem (f := fun b => b.token) hb
  exact hbnot (by simpa [hbtok] using hm)

theorem acquireBuffer_old_records_preserved {s : Invocation} {o tok flags : Nat}
    {d : BufferDescriptor} {b : BufferExport} (hb : b ∈ s.buffers)
    (htok : lookupBufferToken s tok = none) :
    b ∈ (s.acquireBuffer o tok flags d).buffers ∧ b.token ≠ tok := by
  refine ⟨?_, ?_⟩
  · rw [acquireBuffer_token_ledger]; exact List.mem_cons_of_mem _ hb
  · intro hbt
    have hm : tok ∈ s.buffers.map (fun x => x.token) := by
      have h := List.mem_map_of_mem (f := fun x => x.token) hb
      simpa [hbt] using h
    exact (lookupBufferToken_none_not_mem_tokens htok) hm

/-! ## Release removes exactly one record under unique tokens -/

theorem bufferRelease_unique_record {s : Invocation} {tok : Nat} {b : BufferExport}
    (hinv : BufferInvariant s) (htok : lookupBufferToken s tok = some b) :
    (∀ b' ∈ s.buffers, b'.token = tok → b' = b) ∧
      b.viewObj ∈ s.owned ∧
      (s.releaseBufferToken tok).buffers =
        s.buffers.filter (fun x => decide (x.token ≠ tok)) ∧
      b ∉ (s.releaseBufferToken tok).buffers ∧
      (∀ b' ∈ s.buffers, b' ≠ b → b' ∈ (s.releaseBufferToken tok).buffers) ∧
      (s.releaseBufferToken tok).owned = s.owned.removeFirstOwned b.viewObj ∧
      ∀ o, (s.releaseBufferToken tok).owned.occurs o =
        s.owned.occurs o - (if o = b.viewObj then 1 else 0) := by
  have hmemB : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  have hbtok : b.token = tok := (lookupBufferToken_mem htok).2
  have hownB : b.viewObj ∈ s.owned := (hinv.2 b hmemB).1
  refine ⟨?_, hownB, releaseBufferToken_buffers htok, ?_, ?_,
    releaseBufferToken_owned htok, ?_⟩
  · intro b' hb' hb'tok
    have hlook := lookupBufferToken_eq_some_of_mem_nodup hinv.1 hb'
    rw [hb'tok] at hlook
    exact Option.some.inj (hlook.symm.trans htok)
  · intro hbRel
    rw [releaseBufferToken_buffers htok] at hbRel
    have hmem := List.mem_filter.mp hbRel
    have hne : decide (b.token ≠ tok) = true := hmem.2
    rw [decide_eq_true_eq] at hne
    exact hne hbtok
  · intro b' hb' hne
    rw [releaseBufferToken_buffers htok]
    refine List.mem_filter.mpr ⟨hb', ?_⟩
    rw [decide_eq_true_eq]
    intro htok'
    apply hne
    have hlook := lookupBufferToken_eq_some_of_mem_nodup hinv.1 hb'
    rw [htok'] at hlook
    exact Option.some.inj (hlook.symm.trans htok)
  · intro o
    rw [releaseBufferToken_owned htok]
    by_cases ho : o = b.viewObj
    · rw [if_pos ho, ho]
      exact List.occurs_removeFirstOwned hownB
    · rw [if_neg ho]
      have h1 : (s.owned.removeFirstOwned b.viewObj).occurs o = s.owned.occurs o :=
        List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := b.viewObj)
          (x := o) ho
      rw [h1, Nat.sub_zero]

/-! ## Non-vacuity witness -/

@[reducible] def uniqueTokenInvocation : Invocation :=
  { heap := bufferCheckHeap, owned := [14], borrowed := [], err := none,
    buffers :=
      [ { token := 7, viewObj := 14, flags := PyBUF_CONTIG_RO,
          descriptor :=
            { dataOwner := 14, offset := 0, ptr := bufferPtrRepr 14 0,
              len := 2, readonly := true, contiguous := true } } ] }

theorem witness_uniqueTokenInvocation_invariant :
    BufferInvariant uniqueTokenInvocation := by
  constructor
  · decide
  · intro b hb
    simp only [uniqueTokenInvocation, List.mem_singleton] at hb
    subst hb
    refine ⟨by decide, ?_, by decide, ?_⟩
    · decide
    · refine ⟨{ obj := .bytes bufferCheckBytes, refcnt := 1, immortal := false },
        (2 : Int), ?_, ?_, by decide, by decide, by decide⟩
      · rfl
      · decide

theorem witness_bufferRelease_unique_record :
    let b : BufferExport :=
      { token := 7, viewObj := 14, flags := PyBUF_CONTIG_RO,
        descriptor :=
          { dataOwner := 14, offset := 0, ptr := bufferPtrRepr 14 0,
            len := 2, readonly := true, contiguous := true } }
    lookupBufferToken uniqueTokenInvocation 7 = some b ∧
      b.viewObj ∈ uniqueTokenInvocation.owned ∧
      (uniqueTokenInvocation.releaseBufferToken 7).buffers = [] ∧
      (uniqueTokenInvocation.releaseBufferToken 7).owned = [] ∧
      BufferInvariant uniqueTokenInvocation := by
  refine ⟨rfl, by decide, by decide, by decide,
    witness_uniqueTokenInvocation_invariant⟩

#print axioms bufferRelease_unique_record
#print axioms acquireBuffer_preserves_token_nodup
#print axioms witness_bufferRelease_unique_record

end Zjson.MemoryBridge
