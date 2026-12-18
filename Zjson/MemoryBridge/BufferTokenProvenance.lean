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

The unique-token caller precondition is carried by both C3 contracts
(`Invocation.tokensNodup` in `objectGetBuffer.pre` and `bufferRelease.pre`):
acquisition preserves token uniqueness, and a successful `PyBuffer_Release` of
a token removes exactly its one ledger record and preserves uniqueness.  This
closes the `arbitraryC3Token` boundary row in `RawPayloadBridge`; the
`lastReferenceRelease` and `arbitraryC3Pointer` rows are also closed there, so
`rawPayloadResidualWalls` is empty.  The duplicate-token invocation witness
remains as evidence that the uniqueness precondition is necessary. -/
import Zjson.MemoryBridge.C3Walls
import Zjson.CPython.BufferProtocolChecks
import Zjson.CPython.MultiRelease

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

theorem acquireBuffer_preserves_tokensNodup {s : Invocation} {o tok flags : Nat}
    {d : BufferDescriptor} (hnd : s.tokensNodup)
    (htok : lookupBufferToken s tok = none) :
    (s.acquireBuffer o tok flags d).tokensNodup := by
  have hnd' : (s.buffers.map (fun b => b.token)).Nodup := hnd
  have htokNot : tok ∉ s.buffers.map (fun b => b.token) :=
    lookupBufferToken_none_not_mem_tokens htok
  unfold Invocation.tokensNodup
  rw [acquireBuffer_token_ledger, List.map_cons]
  refine List.nodup_cons.mpr ⟨?_, hnd'⟩
  intro hmem
  rcases List.mem_map.mp hmem with ⟨b, hb, hbeq⟩
  exact htokNot (by simpa [hbeq] using
    List.mem_map_of_mem (f := fun b => b.token) hb)

theorem releaseBufferToken_preserves_tokensNodup {s : Invocation} {tok : Nat}
    (hnd : s.tokensNodup) :
    (s.releaseBufferToken tok).tokensNodup := by
  have hnd' : (s.buffers.map (fun b => b.token)).Nodup := hnd
  unfold Invocation.releaseBufferToken
  cases h : lookupBufferToken s tok with
  | none => exact hnd
  | some b =>
      unfold Invocation.tokensNodup
      dsimp only
      rw [List.map_filter_of_function (fun b : BufferExport => b.token)
        (fun x => decide (x.token ≠ tok)) (fun t => decide (t ≠ tok))
        s.buffers (fun _ => rfl)]
      exact List.nodup_filter (fun t => decide (t ≠ tok)) hnd'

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

theorem bufferRelease_unique_matching {s : Invocation} {tok : Nat}
    {b : BufferExport} (hnd : s.tokensNodup)
    (htok : lookupBufferToken s tok = some b) :
    ∀ b' ∈ s.buffers, b'.token = tok → b' = b := by
  have hnd' : (s.buffers.map (fun x => x.token)).Nodup := hnd
  intro b' hb' hb'tok
  have hlook := lookupBufferToken_eq_some_of_mem_nodup hnd' hb'
  rw [hb'tok] at hlook
  exact Option.some.inj (hlook.symm.trans htok)

/-- Under a unique-token ledger, releasing `tok` removes exactly the one
matching record, keeps every other record, and discharges one owned occurrence
of its view object. -/
theorem bufferRelease_exact_single_record {s : Invocation} {tok : Nat}
    {b : BufferExport} (hnd : s.tokensNodup)
    (htok : lookupBufferToken s tok = some b) (hown : b.viewObj ∈ s.owned) :
    (∀ b' ∈ s.buffers, b'.token = tok → b' = b) ∧
      b ∈ s.buffers ∧
      b ∉ (s.releaseBufferToken tok).buffers ∧
      (s.releaseBufferToken tok).buffers =
        s.buffers.filter (fun x => decide (x.token ≠ tok)) ∧
      (∀ b' ∈ s.buffers, b' ≠ b → b' ∈ (s.releaseBufferToken tok).buffers) ∧
      (s.releaseBufferToken tok).owned = s.owned.removeFirstOwned b.viewObj ∧
      (s.releaseBufferToken tok).owned.occurs b.viewObj =
        s.owned.occurs b.viewObj - 1 ∧
      ∀ o, o ≠ b.viewObj →
        (s.releaseBufferToken tok).owned.occurs o = s.owned.occurs o := by
  have hmemB : b ∈ s.buffers := (lookupBufferToken_mem htok).1
  have hbtok : b.token = tok := (lookupBufferToken_mem htok).2
  have hrem := releaseBufferToken_removes_matching htok hown
  refine ⟨bufferRelease_unique_matching hnd htok, hmemB, ?_, hrem.1, ?_,
    hrem.2.2.1, hrem.2.2.2.1, hrem.2.2.2.2⟩
  · intro hbRel
    rw [hrem.1] at hbRel
    have hmem := List.mem_filter.mp hbRel
    have hne : decide (b.token ≠ tok) = true := hmem.2
    rw [decide_eq_true_eq] at hne
    exact hne hbtok
  · intro b' hb' hne
    rw [hrem.1]
    refine List.mem_filter.mpr ⟨hb', ?_⟩
    rw [decide_eq_true_eq]
    intro htok'
    exact hne (bufferRelease_unique_matching hnd htok b' hb' htok')

/-- The strengthened `objectGetBuffer` contract carries a unique-token ledger
as an explicit caller precondition and preserves it through acquisition. -/
theorem objectGetBuffer_contract_tokensNodup {E : Env} {s t : Invocation}
    {o : ObjId} {tok flags : Int} {r : ApiResult} {out : List Arg}
    (hpre : (objectGetBuffer E).pre s [.obj (some o), .num tok, .num flags])
    (hpost : (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags]
      r out t) :
    t.tokensNodup := by
  unfold objectGetBuffer at hpre hpost
  obtain ⟨-, hnd, -, -, -, htok⟩ := hpre
  obtain ⟨-, -, d, hd, hcontig, -, -, ht⟩ := hpost
  subst ht
  exact acquireBuffer_preserves_tokensNodup hnd htok

/-- The strengthened `PyBuffer_Release` contract carries a unique-token ledger
as an explicit caller precondition, preserves it, and removes exactly the one
matching record. -/
theorem bufferRelease_contract_exact {E : Env} {s t : Invocation} {tok : Int}
    {r : ApiResult} {out : List Arg}
    (hpre : (bufferRelease E).pre s [.num tok])
    (hpost : (bufferRelease E).postOk s [.num tok] r out t) :
    t.tokensNodup ∧
      ∃ b, lookupBufferToken s tok.toNat = some b ∧
        (∀ b' ∈ s.buffers, b'.token = tok.toNat → b' = b) ∧
        b ∈ s.buffers ∧
        b ∉ t.buffers ∧
        t.buffers = s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) ∧
        (∀ b' ∈ s.buffers, b' ≠ b → b' ∈ t.buffers) ∧
        t.owned = s.owned.removeFirstOwned b.viewObj ∧
        t.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1 ∧
        (∀ o, o ≠ b.viewObj →
          t.owned.occurs o = s.owned.occurs o) ∧
        t = s.releaseBufferToken tok.toNat := by
  rw [bufferRelease_pre_exact] at hpre
  rw [bufferRelease_post_exact] at hpost
  obtain ⟨-, hnd, b, htok, hown, herr⟩ := hpre
  obtain ⟨-, b', htok', hown', herr', -, -, ht⟩ := hpost
  subst ht
  have hex := bufferRelease_exact_single_record hnd htok hown
  exact ⟨releaseBufferToken_preserves_tokensNodup hnd, b, htok, hex.1, hex.2.1,
    hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2, rfl⟩

/-- The one-occurrence `PyBuffer_Release` wrapper carries the same unique-token
caller precondition and exact single-record removal. -/
theorem bufferReleaseOne_contract_exact {E : Env} {s t : Invocation}
    {tok : Int} {r : ApiResult} {out : List Arg}
    (hpre : (bufferReleaseOne E).pre s [.num tok])
    (hpost : (bufferReleaseOne E).postOk s [.num tok] r out t) :
    t.tokensNodup ∧
      ∃ b, lookupBufferToken s tok.toNat = some b ∧
        (∀ b' ∈ s.buffers, b'.token = tok.toNat → b' = b) ∧
        b ∈ s.buffers ∧
        b ∉ t.buffers ∧
        t.buffers = s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) ∧
        (∀ b' ∈ s.buffers, b' ≠ b → b' ∈ t.buffers) ∧
        t.owned = s.owned.removeFirstOwned b.viewObj ∧
        t.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1 ∧
        (∀ o, o ≠ b.viewObj →
          t.owned.occurs o = s.owned.occurs o) ∧
        t = s.releaseBufferToken tok.toNat := by
  unfold bufferReleaseOne at hpre hpost
  obtain ⟨-, hnd, b, htok, hown, herr⟩ := hpre
  obtain ⟨-, b', htok', hown', herr', -, -, ht⟩ := hpost
  subst ht
  have hex := bufferRelease_exact_single_record hnd htok hown
  exact ⟨releaseBufferToken_preserves_tokensNodup hnd, b, htok, hex.1, hex.2.1,
    hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2, rfl⟩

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

theorem witness_bufferRelease_contract_exact {E : Env} :
    let b : BufferExport :=
      { token := 7, viewObj := 14, flags := PyBUF_CONTIG_RO,
        descriptor :=
          { dataOwner := 14, offset := 0, ptr := bufferPtrRepr 14 0,
            len := 2, readonly := true, contiguous := true } }
    (bufferRelease E).pre uniqueTokenInvocation [.num (7 : Int)] ∧
      (bufferRelease E).postOk uniqueTokenInvocation [.num (7 : Int)]
        .null [] (uniqueTokenInvocation.releaseBufferToken 7) ∧
      (uniqueTokenInvocation.releaseBufferToken 7).tokensNodup ∧
      b ∈ uniqueTokenInvocation.buffers ∧
      b ∉ (uniqueTokenInvocation.releaseBufferToken 7).buffers ∧
      (∀ b' ∈ uniqueTokenInvocation.buffers, b'.token = 7 → b' = b) ∧
      (uniqueTokenInvocation.releaseBufferToken 7).buffers = [] := by
  dsimp only
  let w : BufferExport :=
    { token := 7, viewObj := 14, flags := PyBUF_CONTIG_RO,
      descriptor :=
        { dataOwner := 14, offset := 0, ptr := bufferPtrRepr 14 0,
          len := 2, readonly := true, contiguous := true } }
  have hpre : (bufferRelease E).pre uniqueTokenInvocation [.num (7 : Int)] := by
    rw [bufferRelease_pre_exact]
    refine ⟨by decide, ?_, w, ?_, by decide, by decide⟩
    · simp [Invocation.tokensNodup, uniqueTokenInvocation]
    · simp [lookupBufferToken, lookupBufferTokenList, uniqueTokenInvocation, w]
  have hpost : (bufferRelease E).postOk uniqueTokenInvocation [.num (7 : Int)]
      .null [] (uniqueTokenInvocation.releaseBufferToken 7) := by
    rw [bufferRelease_post_exact]
    refine ⟨by decide, w, ?_, by decide, by decide, rfl, rfl, ?_⟩
    · simp [lookupBufferToken, lookupBufferTokenList, uniqueTokenInvocation, w]
    · have h7 : Int.toNat 7 = 7 := by decide
      rw [h7]
  have hex := bufferRelease_contract_exact (E := E) hpre hpost
  refine ⟨hpre, hpost, ?_⟩
  rcases hex with ⟨hnd, b, htok, huniq, hmem, hrem, hbufs, -, -, -, -, -⟩
  have hlook : lookupBufferToken uniqueTokenInvocation (Int.toNat 7) = some w := by
    simp [lookupBufferToken, lookupBufferTokenList, uniqueTokenInvocation, w]
  have hbEq : b = w := by
    have h : some b = some w := htok.symm.trans hlook
    exact Option.some.inj h
  cases hbEq
  have h7 : Int.toNat 7 = 7 := by decide
  refine ⟨hnd, by simpa [w] using hmem, by simpa [w] using hrem, ?_, ?_⟩
  · intro b' hb' hbt
    have hbt' : b'.token = Int.toNat 7 := by rw [h7]; exact hbt
    simpa [w] using huniq b' hb' hbt'
  · have h := hbufs
    simpa [Invocation.releaseBufferToken, lookupBufferToken,
      lookupBufferTokenList, uniqueTokenInvocation, List.filter, w, h7] using h

#print axioms bufferRelease_unique_record
#print axioms acquireBuffer_preserves_token_nodup
#print axioms acquireBuffer_preserves_tokensNodup
#print axioms releaseBufferToken_preserves_tokensNodup
#print axioms bufferRelease_unique_matching
#print axioms bufferRelease_exact_single_record
#print axioms objectGetBuffer_contract_tokensNodup
#print axioms bufferRelease_contract_exact
#print axioms bufferReleaseOne_contract_exact
#print axioms witness_bufferRelease_unique_record
#print axioms witness_bufferRelease_contract_exact

end Zjson.MemoryBridge
