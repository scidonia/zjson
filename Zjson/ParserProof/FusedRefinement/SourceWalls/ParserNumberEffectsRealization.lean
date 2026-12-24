/-
Concrete realization of `ParserNumberEffects` over the closed source
constructor and push contracts.

The five constructors (`newSigned`, `newUnsigned`, `newFloat`, `newBigInt`,
`newFloatLexeme`) select a source-denoted successful call when one exists,
preferring the interface's `ParserInv`/frame/ownership postconditions; when no
successful source denotation exists the call returns the source failure
constructor (`PyError`, or `NoMemory` for the byte-lexeme constructors).
`pushBuilt` is the concrete `sinkPushBuiltCall` over the supplied allocator
and environment.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserNumberSource
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.BuilderLexemeContracts
import Zjson.MemoryBridge.BuilderByteSourceContracts
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.DictOwnership
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserPrereqWitnesses
import Zjson.CPython.Checks

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Classical

/-! ## Source-prioritizing constructor selections -/

noncomputable def selectNewSigned (S : Singletons) (E : Env)
    (s : ParserState) (v : Int) : Except Fail (ParserState × ObjId) :=
  if h : ∃ p : ParserState × ObjId, ParserNewSignedOk S E s p.1 p.2 v then
    let p := Classical.choose h
    .ok (p.1, p.2)
  else
    .error .pyError

noncomputable def selectNewUnsigned (S : Singletons) (E : Env)
    (s : ParserState) (v : Nat) : Except Fail (ParserState × ObjId) :=
  if h : ∃ p : ParserState × ObjId, ParserNewUnsignedOk S E s p.1 p.2 v then
    let p := Classical.choose h
    .ok (p.1, p.2)
  else
    .error .pyError

noncomputable def selectNewFloat (S : Singletons) (E : Env)
    (s : ParserState) (bits : UInt64) : Except Fail (ParserState × ObjId) :=
  if h : ∃ p : ParserState × ObjId, ParserNewFloatOk S E s p.1 p.2 bits then
    let p := Classical.choose h
    .ok (p.1, p.2)
  else
    .error .pyError

noncomputable def selectNewBigInt (S : Singletons) (E : Env)
    (s : ParserState) (bytes : List UInt8) :
    Except Fail (ParserState × ObjId) :=
  if h : ∃ p : ParserState × ObjId,
      ParserNewBigIntOk S E s p.1 bytes p.2 then
    let p := Classical.choose h
    .ok (p.1, p.2)
  else
    .error .pyError

noncomputable def selectNewFloatLexeme (S : Singletons) (E : Env)
    (s : ParserState) (bytes : List UInt8) :
    Except Fail (ParserState × ObjId) :=
  if h : ∃ p : ParserState × ObjId,
      ParserNewFloatLexemeOk S E s p.1 bytes p.2 then
    let p := Classical.choose h
    .ok (p.1, p.2)
  else
    .error .pyError

/-! ## Concrete number effect realization -/

noncomputable def sourceNumberEffects (S : Singletons) (A : AllocOp) (E : Env) :
    ParserNumberEffects S where
  A := A
  E := E
  newSigned := selectNewSigned S E
  newUnsigned := selectNewUnsigned S E
  newFloat := selectNewFloat S E
  newBigInt := selectNewBigInt S E
  newFloatLexeme := selectNewFloatLexeme S E
  pushBuilt := fun s built => sinkPushBuiltCall A E s built

private theorem alloc_heap_preserved (s : Invocation) (o : ObjId)
    (obj : PyObject) :
    ParserHeapPreserved s (s.alloc o obj) := by
  intro x c hx
  refine ⟨c, ?_, rfl⟩
  unfold Invocation.alloc
  exact Heap.lookup_append_of_some hx (o, { obj := obj, refcnt := 1, immortal := false })

private theorem parserInv_emptySink (inv : Invocation)
    (hms : Invocation.MultiSafe sampleSingletons inv) :
    ParserInv sampleSingletons
      (witnessState (ByteString.literal []) 0
        { base :=
            { refs := { inv := inv, cache := [], stack := [], root := none }
              stackCap := fusedInlineNodes
              onHeap := false
              frames := []
              pending := none
              scratch := ScratchState.empty
              keyCache := none
              cacheEnabled := true }
          stackPtr := none
          cachePtr := none
          cacheElemSize := 0 }) := by
  apply witnessState_parserInv (ByteString.literal []) 0
  · refine ⟨Mem.empty_WF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hms, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro o
        simp [FusedRefs.OwnedBound, FusedRefs.stackIds, rootOccurs, List.occurs]
      · change 0 ≤ fusedInlineNodes
        omega
      · change fusedInlineNodes ≤ maxUsize
        decide
      · change 0 ≤ maxFrames
        omega
      · intro f hf
        simp at hf
      · simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        simp at hkc
    · simp
    · intro hon
      simp at hon
    · intro _
      exact ⟨rfl, Or.inr rfl⟩
    · refine ⟨?_, ?_⟩
      · simp
      · intro kc hkc
        simp at hkc
    · rfl
    · intro o
      simp [FusedDomState.trackedOccurs, FusedDomState.trackedIds,
        FusedRefs.stackIds, rootOccurs, List.occurs]
    · intro sp cp hsp
      simp at hsp
    · intro sp q hsp
      simp at hsp
    · intro cp q hcp
      simp at hcp
  · exact Nat.zero_le _

theorem parseNumberEffects_realization {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) :
    (sourceNumberEffects S A E).Spec S := by
  have hPushOk : ∀ (m : Mem) (st : FusedDomState),
      FusedDomInv S m st → ∀ (value : Option ObjId)
        (st' : FusedDomState) (m' : Mem),
      FusedPushDenotes A E m st value = .ok st' m' →
      st'.base.frames = pushFramesNe st.base.frames value ∧
      st'.base.refs.inv = st.base.refs.inv ∧
      (match value with
       | some o => ParserRootSlot st' (some o)
       | none => ParserRootSlot st' none) ∧
      st'.base.refs.stack =
        (if st.base.frames = [] then st.base.refs.stack
         else st.base.refs.stack ++ [value]) ∧
      st'.base.refs.root =
        (if st.base.frames = [] then value else st.base.refs.root) ∧
      ParserHeapPreserved st.base.refs.inv st'.base.refs.inv ∧
      ParserOwnedPreserved st.base.refs.inv st'.base.refs.inv ∧
      st'.base.keyCache = st.base.keyCache ∧
      st'.base.pending = st.base.pending := by
    intro m st hdom value st' m' hden
    unfold FusedPushDenotes at hden
    by_cases hfr : st.base.frames = []
    · rw [if_pos hfr] at hden
      injection hden with hst hm
      subst st'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases value with
        | none => simp [FusedDomState.setRoot, pushFramesNe, hfr, markLastFailed]
        | some o => simp [FusedDomState.setRoot, pushFramesNe, hfr]
      · simp [FusedDomState.setRoot]
      · cases value with
        | none => simp [ParserRootSlot, FusedDomState.setRoot, hfr]
        | some o => simp [ParserRootSlot, FusedDomState.setRoot, hfr]
      · simp [FusedDomState.setRoot, hfr]
      · simp [FusedDomState.setRoot, hfr]
      · intro x c hx
        exact ⟨c, by simpa [FusedDomState.setRoot] using hx, rfl⟩
      · intro x
        simp [FusedDomState.setRoot]
      · simp [FusedDomState.setRoot]
      · simp [FusedDomState.setRoot]
    · rw [if_neg hfr] at hden
      by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · rw [if_pos hlt] at hden
        injection hden with hst hm
        subst st'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases value with
          | none =>
              simp [FusedDomState.pushStack, pushFramesNe, hfr]
          | some o =>
              simp [FusedDomState.pushStack, pushFramesNe]
        · simp [FusedDomState.pushStack]
        · cases value with
          | none =>
              have hframes' : (st.pushStack none).base.frames =
                  markLastFailed st.base.frames := by
                simp [FusedDomState.pushStack, hfr]
              have hne : markLastFailed st.base.frames ≠ [] := by
                intro h
                have hlen := congrArg List.length h
                rw [markLastFailed_length, List.length_nil] at hlen
                have hpos : 0 < st.base.frames.length :=
                  List.length_pos_iff.mpr hfr
                omega
              rw [ParserRootSlot.stack (by rw [hframes']; exact hne)]
              simp [FusedDomState.pushStack, hfr, List.getLast?_append]
          | some o =>
              have hframes' : (st.pushStack (some o)).base.frames =
                  st.base.frames := by
                simp [FusedDomState.pushStack]
              unfold ParserRootSlot
              rw [hframes']
              cases hfs : st.base.frames with
              | nil => exact absurd hfs hfr
              | cons f rest =>
                  simp [FusedDomState.pushStack, hfs, List.getLast?_append]
        · simp [FusedDomState.pushStack, hfr]
        · simp [FusedDomState.pushStack, hfr]
        · intro x c hx
          exact ⟨c, by simpa [FusedDomState.pushStack] using hx, rfl⟩
        · intro x
          simp [FusedDomState.pushStack]
        · simp [FusedDomState.pushStack]
        · simp [FusedDomState.pushStack]
      · rw [if_neg hlt] at hden
        cases hEns : FusedEnsureDenotes A m st
            (st.base.refs.stack.length + 1) with
        | fail mf =>
            rw [hEns] at hden
            dsimp only at hden
            cases value with
            | none =>
                cases hden
            | some o =>
                cases hden
        | ok es me =>
            rw [hEns] at hden
            dsimp only at hden
            injection hden with hst hm
            subst st'
            have hEnsC := Fused_ensure_contract (S := S) (A := A)
              hA hdom.wf hdom (st.base.refs.stack.length + 1)
            rw [hEns] at hEnsC
            obtain ⟨-, -, hrefsE, hframesE, hpendE, -, hkeyE, -⟩ := hEnsC
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · cases value with
              | none =>
                  simp [FusedDomState.pushStack, pushFramesNe, hframesE, hfr]
              | some o =>
                  simp [FusedDomState.pushStack, pushFramesNe, hframesE]
            · simp [FusedDomState.pushStack, hrefsE]
            · cases value with
              | none =>
                  have hframes' : (es.pushStack none).base.frames =
                      markLastFailed st.base.frames := by
                    simp [FusedDomState.pushStack, hframesE, hfr]
                  have hne : markLastFailed st.base.frames ≠ [] := by
                    intro h
                    have hlen := congrArg List.length h
                    rw [markLastFailed_length, List.length_nil] at hlen
                    have hpos : 0 < st.base.frames.length :=
                      List.length_pos_iff.mpr hfr
                    omega
                  rw [ParserRootSlot.stack (by rw [hframes']; exact hne)]
                  simp [FusedDomState.pushStack, hrefsE, List.getLast?_append]
              | some o =>
                  have hframes' : (es.pushStack (some o)).base.frames =
                      st.base.frames := by
                    simp [FusedDomState.pushStack, hframesE]
                  unfold ParserRootSlot
                  rw [hframes']
                  cases hfs : st.base.frames with
                  | nil => exact absurd hfs hfr
                  | cons f rest =>
                      simp [FusedDomState.pushStack, hfs, hrefsE, List.getLast?_append]
            · simp [FusedDomState.pushStack, hrefsE, hfr]
            · simp [FusedDomState.pushStack, hrefsE, hfr]
            · intro x c hx
              exact ⟨c, by simpa [FusedDomState.pushStack, hrefsE] using hx, rfl⟩
            · intro x
              simp [FusedDomState.pushStack, hrefsE]
            · simpa [FusedDomState.pushStack] using hkeyE
            · simpa [FusedDomState.pushStack] using hpendE
  have hPushErr : ∀ (m : Mem) (st : FusedDomState),
      FusedDomInv S m st → ∀ (value : Option ObjId) (e : Fail)
        (st' : FusedDomState) (m' : Mem),
      FusedPushDenotes A E m st value = .error e st' m' →
      e = .noMemory ∧ m' = m ∧ st'.base.frames = st.base.frames ∧
      st'.base.refs.stack = st.base.refs.stack ∧
      st'.base.refs.root = st.base.refs.root ∧
      (match value with
       | none => ParserHeapPreserved st.base.refs.inv st'.base.refs.inv
       | some o => ParserHeapPreservedExcept o st.base.refs.inv st'.base.refs.inv) ∧
      (match value with
       | none => ParserOwnedPreserved st.base.refs.inv st'.base.refs.inv
       | some o => ParserOwnedPreservedExcept o st.base.refs.inv st'.base.refs.inv) ∧
      st'.base.keyCache = st.base.keyCache ∧
      st'.base.pending = st.base.pending := by
    intro m st hdom value e st' m' hden
    unfold FusedPushDenotes at hden
    by_cases hfr : st.base.frames = []
    · rw [if_pos hfr] at hden
      cases hden
    · rw [if_neg hfr] at hden
      by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · rw [if_pos hlt] at hden
        cases hden
      · rw [if_neg hlt] at hden
        cases hEns : FusedEnsureDenotes A m st
            (st.base.refs.stack.length + 1) with
        | ok es me =>
            rw [hEns] at hden
            dsimp only at hden
            cases hden
        | fail mf =>
            rw [hEns] at hden
            dsimp only at hden
            have hEnsC := Fused_ensure_contract (S := S) (A := A)
              hA hdom.wf hdom (st.base.refs.stack.length + 1)
            rw [hEns] at hEnsC
            obtain ⟨hmf, -⟩ := hEnsC
            cases value with
            | none =>
                injection hden with he hm hmf'
                refine ⟨he.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [← hmf']; exact hmf
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
                  intro x c hx
                  exact ⟨c, hx, rfl⟩
                · rw [hm.symm]
                  intro x
                  rfl
                · rw [hm.symm]
                · rw [hm.symm]
            | some o =>
                injection hden with he hm hmf'
                refine ⟨he.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [← hmf']; exact hmf
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
                · rw [hm.symm]
                  intro x c hne hx
                  refine ⟨c, ?_, rfl⟩
                  unfold Invocation.releaseOne
                  rw [Heap.lookup_dropEdge_of_ne _ hne]
                  exact hx
                · rw [hm.symm]
                  intro x hne
                  unfold Invocation.releaseOne
                  exact List.occurs_removeFirstOwned_of_ne hne
                · rw [hm.symm]
                · rw [hm.symm]
  refine ⟨hA, ⟨hL, hU⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' o v hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewSigned at h
    split at h
    · rename_i hex
      have hp := Classical.choose_spec hex
      injection h with hpair
      injection hpair with h1 h2
      rw [h1, h2] at hp
      exact hp
    · cases h
  · intro s v f hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewSigned at h
    split at h
    · cases h
    · injection h with hf
      exact hf.symm
  · intro s s' o v hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewUnsigned at h
    split at h
    · rename_i hex
      have hp := Classical.choose_spec hex
      injection h with hpair
      injection hpair with h1 h2
      rw [h1, h2] at hp
      exact hp
    · cases h
  · intro s v f hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewUnsigned at h
    split at h
    · cases h
    · injection h with hf
      exact hf.symm
  · intro s s' o bits hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewFloat at h
    split at h
    · rename_i hex
      have hp := Classical.choose_spec hex
      injection h with hpair
      injection hpair with h1 h2
      rw [h1, h2] at hp
      exact hp
    · cases h
  · intro s bits f hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewFloat at h
    split at h
    · cases h
    · injection h with hf
      exact hf.symm
  · intro s s' o bytes hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewBigInt at h
    split at h
    · rename_i hex
      have hp := Classical.choose_spec hex
      injection h with hpair
      injection hpair with h1 h2
      rw [h1, h2] at hp
      exact hp
    · cases h
  · intro s bytes f hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewBigInt at h
    split at h
    · cases h
    · injection h with hf
      exact Or.inl hf.symm
  · intro s s' o bytes hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewFloatLexeme at h
    split at h
    · rename_i hex
      have hp := Classical.choose_spec hex
      injection h with hpair
      injection hpair with h1 h2
      rw [h1, h2] at hp
      exact hp
    · cases h
  · intro s bytes f hinv h
    dsimp only [sourceNumberEffects] at h
    unfold selectNewFloatLexeme at h
    split at h
    · cases h
    · injection h with hf
      exact Or.inl hf.symm
  · intro s s' built r hinv hpre hcall
    dsimp only [sourceNumberEffects] at hcall
    have herrPre : ∀ o, built = .ok o →
        o ∉ s.snk.base.refs.inv.errRefs := fun o ho => (hpre o ho).1
    have hslackPre : ∀ o, built = .ok o →
        s.snk.trackedOccurs o + 1 ≤
          s.snk.base.refs.inv.owned.occurs o := fun o ho => (hpre o ho).2.1
    have hkcPre : ∀ o, built = .ok o →
        o ∉ s.keyCache.ids := fun o ho => (hpre o ho).2.2
    have hbase := sinkPushBuiltCallInv (S := S) (A := A) (E := E)
      hA hinv built herrPre hslackPre hkcPre
    rcases hbase with ⟨hinvP, hdocP, hnP, hiP, hrefP, hsawP,
      hcacheOnP, hkeyP, hresErrP⟩
    have hs'eq : (sinkPushBuiltCall A E s built).1 = s' :=
      congrArg Prod.fst hcall
    have hreq : (sinkPushBuiltCall A E s built).2 = r :=
      congrArg Prod.snd hcall
    have hinvP' : ParserInv S s' := by
      simpa [hs'eq] using hinvP
    have hkeyP' : s'.keyCache = s.keyCache := by
      simpa [hs'eq] using hkeyP
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hs'eq] using hinvP
    · simpa [hs'eq] using hdocP
    · simpa [hs'eq] using hnP
    · simpa [hs'eq] using hiP
    · simpa [hs'eq] using hrefP
    · simpa [hs'eq] using hsawP
    · simpa [hs'eq] using hcacheOnP
    · simpa [hs'eq] using hkeyP
    · intro o hbo hro
      have hcallO := hcall
      rw [hbo, hro] at hcallO
      unfold sinkPushBuiltCall FusedPushBuiltDenotes at hcallO
      dsimp only at hcallO
      have hpreO := hpre o hbo
      rcases hpreO with ⟨herrO, hslackO, hkcO⟩
      cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
      | error e st' m' =>
          rw [hden] at hcallO
          injection hcallO with h1 h2
          cases h2
      | ok st' m' =>
          rw [hden] at hcallO
          injection hcallO with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } :=
            hsEq.symm
          rcases hPushOk s.mem s.snk hinv.dom (some o) st' m' hden with
            ⟨hframes, hinvE, hslot, hstack, hroot, hheap, hown, hlocal, hpending⟩
          have hslot' : ParserRootSlot st' (some o) := by
            simpa using hslot
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hs'val]
            simpa [pushFramesNe] using hframes
          · rw [hs'val]
            simpa [hinvE] using herrO
          · have hkcIds : o ∉ s'.keyCache.ids := by
              rw [hkeyP']; exact hkcO
            have hzero := List.occurs_eq_zero_of_not_mem hkcIds
            have hcomb := hinvP'.combinedOwned o
            omega
          · rw [hkeyP']; exact hkcO
          · rw [hs'val]
            simpa using hinvE
          · rw [hs'val]
            exact hslot'
          · simpa [hs'val] using hstack
          · simpa [hs'val] using hroot
          · intro x c hne hx
            rcases hheap x c hx with ⟨c', hlook, hobj⟩
            exact ⟨c', by simpa [hs'val] using hlook, hobj⟩
          · intro x hne
            simpa [hs'val] using hown x
          · simpa [hs'val] using hlocal
          · simpa [hs'val] using hpending
          · intro hpn
            simpa [hs'val, hpending] using hpn
    · intro f hbf hro
      have hcallE := hcall
      rw [hbf, hro] at hcallE
      let stN : FusedDomState :=
        { s.snk with base := FusedNoteState s.snk.base f }
      have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
        hA hinv.dom (.error f) (by intro o ho; cases ho)
        (by intro o ho; cases ho)
      have hpcErr := hpc.2.1 f rfl
      have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
          FusedPushDenotes A E s.mem stN none := by
        simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
      have hpendN : stN.base.pending ≠ none := by
        have hp : stN.base.pending =
            (if s.snk.base.pending = none then some f else
              s.snk.base.pending) := by
          simpa [stN] using hpcErr.2.1
        by_cases hpn : s.snk.base.pending = none
        · simp [hp, hpn]
        · cases hps : s.snk.base.pending with
          | none => exact absurd hps hpn
          | some e =>
              rw [hp, if_neg hpn, hps]
              simp
      have hdomN : FusedDomInv S s.mem stN := by
        simpa [stN] using hpcErr.2.2.1
      have hframesN : stN.base.frames = s.snk.base.frames := by
        by_cases hpn : s.snk.base.pending = none <;>
          simp [stN, FusedNoteState, hpn]
      have hstackN : stN.base.refs.stack = s.snk.base.refs.stack := by
        by_cases hpn : s.snk.base.pending = none <;>
          simp [stN, FusedNoteState, hpn]
      have hrootN : stN.base.refs.root = s.snk.base.refs.root := by
        by_cases hpn : s.snk.base.pending = none <;>
          simp [stN, FusedNoteState, hpn]
      have hinvN : stN.base.refs.inv = s.snk.base.refs.inv := by
        by_cases hpn : s.snk.base.pending = none <;>
          simp [stN, FusedNoteState, hpn]
      have hlocalN : stN.base.keyCache = s.snk.base.keyCache := by
        by_cases hpn : s.snk.base.pending = none <;>
          simp [stN, FusedNoteState, hpn]
      unfold sinkPushBuiltCall at hcallE
      rw [hdenEq] at hcallE
      cases hpush : FusedPushDenotes A E s.mem stN none with
      | error e st' m' =>
          rw [hpush] at hcallE
          injection hcallE with h1 h2
          cases h2
      | ok st' m' =>
          rw [hpush] at hcallE
          injection hcallE with hsEq hrok
          have hs'val : s' = { s with snk := st', mem := m' } :=
            hsEq.symm
          rcases hPushOk s.mem stN hdomN none st' m' hpush with
            ⟨hframes, hinvE, hslot, hstack, hroot, hheap, hown, hlocal, hpending⟩
          have hslotN : ParserRootSlot st' none := by
            simpa using hslot
          have hpendPost :=
            (hpcErr.2.2.2.2.1 st' m' hpush).2.2.1
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hs'val, hpendPost] using hpendN
          · simpa [hs'val] using hslotN
          · simpa [hs'val, pushFramesNe, hframesN] using hframes
          · simpa [hs'val, hframesN, hstackN] using hstack
          · simpa [hs'val, hframesN, hrootN] using hroot
          · intro x c hx
            rcases hheap x c (by simpa [hinvN] using hx) with ⟨c', hlook, hobj⟩
            exact ⟨c', by simpa [hs'val] using hlook, hobj⟩
          · intro x
            have := hown x
            simpa [hs'val, hinvN] using this
          · simpa [hs'val, hlocalN] using hlocal
          · intro _
            simpa [hs'val, hpending] using hpendN
    · intro err herr
      cases built with
      | ok o =>
          have hcallErr := hcall
          rw [herr] at hcallErr
          unfold sinkPushBuiltCall FusedPushBuiltDenotes at hcallErr
          dsimp only at hcallErr
          cases hden : FusedPushDenotes A E s.mem s.snk (some o) with
          | ok st' m' =>
              rw [hden] at hcallErr
              injection hcallErr with h1 h2
              cases h2
          | error e st' m' =>
              rw [hden] at hcallErr
              injection hcallErr with hsEq herrEq
              injection herrEq with heq
              have hErrFacts := hPushErr s.mem s.snk hinv.dom
                (some o) e st' m' hden
              rcases hErrFacts with ⟨he, hm, hfrE, hstackE, hrootE, hheapE, hownE, hlocalE, hpendE⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [← heq]; exact he
              · simpa [hsEq.symm] using hm
              · simpa [hsEq.symm] using hfrE
              · simpa [hsEq.symm] using hstackE
              · simpa [hsEq.symm] using hrootE
              · intro f hf
                cases hf
              · intro o' ho
                have ho' : o = o' := by injection ho
                subst o'
                intro x c hne hx
                rcases hheapE x c hne hx with ⟨c', hlook, hobj⟩
                exact ⟨c', by simpa [hsEq.symm] using hlook, hobj⟩
              · intro f hf
                cases hf
              · intro o' ho
                have ho' : o = o' := by injection ho
                subst o'
                intro x hne
                have := hownE x hne
                simpa [hsEq.symm] using this
              · simpa [hsEq.symm] using hlocalE
      | error f =>
          have hcallErr := hcall
          rw [herr] at hcallErr
          let stN : FusedDomState :=
            { s.snk with base := FusedNoteState s.snk.base f }
          have hpc := Fused_pushBuilt_contract (S := S) (A := A) (E := E)
            hA hinv.dom (.error f) (by intro o ho; cases ho)
            (by intro o ho; cases ho)
          have hpcErr := hpc.2.1 f rfl
          have hdenEq : FusedPushBuiltDenotes A E s.mem s.snk (.error f) =
              FusedPushDenotes A E s.mem stN none := by
            simpa [stN, FusedPushBuiltDenotes] using hpcErr.1
          have hdomN : FusedDomInv S s.mem stN := by
            simpa [stN] using hpcErr.2.2.1
          have hframesN : stN.base.frames = s.snk.base.frames := by
            by_cases hpn : s.snk.base.pending = none <;>
              simp [stN, FusedNoteState, hpn]
          have hstackN : stN.base.refs.stack = s.snk.base.refs.stack := by
            by_cases hpn : s.snk.base.pending = none <;>
              simp [stN, FusedNoteState, hpn]
          have hrootN : stN.base.refs.root = s.snk.base.refs.root := by
            by_cases hpn : s.snk.base.pending = none <;>
              simp [stN, FusedNoteState, hpn]
          have hinvN : stN.base.refs.inv = s.snk.base.refs.inv := by
            by_cases hpn : s.snk.base.pending = none <;>
              simp [stN, FusedNoteState, hpn]
          have hlocalN : stN.base.keyCache = s.snk.base.keyCache := by
            by_cases hpn : s.snk.base.pending = none <;>
              simp [stN, FusedNoteState, hpn]
          unfold sinkPushBuiltCall at hcallErr
          rw [hdenEq] at hcallErr
          cases hpush : FusedPushDenotes A E s.mem stN none with
          | ok st' m' =>
              rw [hpush] at hcallErr
              injection hcallErr with h1 h2
              cases h2
          | error e st' m' =>
              rw [hpush] at hcallErr
              injection hcallErr with hsEq herrEq
              injection herrEq with heq
              have hErrFacts := hPushErr s.mem stN hdomN
                none e st' m' hpush
              rcases hErrFacts with ⟨he, hm, hfrE, hstackE, hrootE, hheapE, hownE, hlocalE, hpendE⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [← heq]; exact he
              · simpa [hsEq.symm] using hm
              · have hfr' : s'.snk.base.frames = st'.base.frames := by
                  rw [hsEq.symm]
                rw [hfr', hfrE, hframesN]
              · simpa [hsEq.symm, hstackN] using hstackE
              · simpa [hsEq.symm, hrootN] using hrootE
              · intro f' hf
                intro x c hx
                rcases hheapE x c (by simpa [hinvN] using hx) with ⟨c', hlook, hobj⟩
                exact ⟨c', by simpa [hsEq.symm] using hlook, hobj⟩
              · intro o' ho
                cases ho
              · intro f' hf
                intro x
                have := hownE x
                simpa [hsEq.symm, hinvN] using this
              · intro o' ho
                cases ho
              · simpa [hsEq.symm, hlocalN] using hlocalE

/-! ## Non-vacuity witnesses -/

theorem witness_sourceNumberEffects_int :
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let effects := sourceNumberEffects sampleSingletons m1Alloc dictEnv
    ∃ (s' : ParserState) (o : ObjId),
      effects.newSigned s0 42 = .ok (s', o) ∧
      ParserInv sampleSingletons s' ∧
      s'.snk.base.refs.inv.heap.live o = true ∧
      s'.snk.base.refs.inv.owned.occurs o = 1 ∧
      CellIs s'.snk.base.refs.inv o (.int (PyLong.ofInt 42)) := by
  dsimp only
  let obj : PyObject := .int (PyLong.ofInt 42)
  let inv' : Invocation := sampleInvocation.alloc 9 obj
  let sink' : FusedDomState :=
    { base :=
        { refs := { inv := inv', cache := [], stack := [], root := none }
          stackCap := fusedInlineNodes
          onHeap := false
          frames := []
          pending := none
          scratch := ScratchState.empty
          keyCache := none
          cacheEnabled := true }
      stackPtr := none
      cachePtr := none
      cacheElemSize := 0 }
  let s' : ParserState := witnessState (ByteString.literal []) 0 sink'
  have hden : newSignedDenotes dictEnv sampleInvocation 42 (.newRef 9) inv' := by
    left
    refine ⟨[], ?_⟩
    unfold longFromLongLong
    refine ⟨?_, rfl⟩
    unfold AllocPost
    refine ⟨9, rfl, ?_, ?_, ?_, rfl⟩
    · decide
    · decide
    · decide
  have hmsInv : Invocation.MultiSafe sampleSingletons inv' :=
    (newSigned_denotation_multiSafe (S := sampleSingletons) (E := dictEnv)
      witness_sampleInvocation_multiSafe hden).1
  have hcell : CellIs inv' 9 (.int (PyLong.ofInt 42)) := by
    refine ⟨HeapObject.mk (.int (PyLong.ofInt 42)) 1 false, ?_, rfl⟩
    simp [inv', obj, Invocation.alloc, Heap.lookup, sampleInvocation,
      sampleHeap]
  have howned : inv'.owned = 9 :: sampleInvocation.owned := rfl
  have herr9 : 9 ∉ inv'.errRefs := by
    simp [inv', Invocation.alloc, Invocation.errRefs, sampleInvocation]
  have htrack : s'.snk.trackedOccurs 9 = 0 := by
    simp [s', sink', witnessState, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs, List.occurs]
  have hownocc : s'.snk.base.refs.inv.owned.occurs 9 = 1 := by
    have hfreshOwn : 9 ∉ sampleInvocation.owned := by decide
    have hocc0 : sampleInvocation.owned.occurs 9 = 0 :=
      List.occurs_eq_zero_of_not_mem hfreshOwn
    change inv'.owned.occurs 9 = 1
    rw [howned, List.occurs_cons, if_pos rfl, hocc0]
  have hslack : s'.snk.trackedOccurs 9 + 1 ≤
      s'.snk.base.refs.inv.owned.occurs 9 := by
    rw [htrack, hownocc]
    omega
  have hkc9 : 9 ∉
      (witnessState (ByteString.literal []) 0 witnessRootSink).keyCache.ids := by
    have hids := witness_keyCache_initial.2.2.2.2.2.1
    simp [witnessState, hids]
  have hinvS' : ParserInv sampleSingletons s' := by
    have h := parserInv_emptySink inv' hmsInv
    simpa [s', sink'] using h
  have hframe : DomNewCallFrame
      (witnessState (ByteString.literal []) 0 witnessRootSink) s' inv' := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOk : ParserNewSignedOk sampleSingletons dictEnv
      (witnessState (ByteString.literal []) 0 witnessRootSink) s' 9 42 :=
    ⟨hden, hmsInv, hcell, howned, herr9, hslack, hkc9, hinvS', hframe,
      (by decide : 9 ∉ sampleInvocation.heap.objects),
      alloc_heap_preserved sampleInvocation 9 obj⟩
  have hex : ∃ p : ParserState × ObjId,
      ParserNewSignedOk sampleSingletons dictEnv
        (witnessState (ByteString.literal []) 0 witnessRootSink)
        p.1 p.2 42 :=
    ⟨(s', 9), hOk⟩
  have hsel : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newSigned
      (witnessState (ByteString.literal []) 0 witnessRootSink) 42 =
      .ok ((Classical.choose hex).1, (Classical.choose hex).2) := by
    dsimp only [sourceNumberEffects, selectNewSigned]
    rw [dif_pos hex]
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2,
    hsel, ?_, ?_, ?_, ?_⟩
  · exact (Classical.choose_spec hex).2.2.2.2.2.2.2.1
  · rcases (Classical.choose_spec hex).2.2.1 with ⟨c, hlook, _⟩
    unfold Heap.live
    rw [hlook]
    rfl
  · have hp := Classical.choose_spec hex
    have hown := hp.2.2.2.1
    have hfreshOwn : (Classical.choose hex).2 ∉ sampleInvocation.owned := by
      rcases hp.1 with ⟨out, hpost⟩ | ⟨out, e, hpost⟩
      · unfold longFromLongLong at hpost
        obtain ⟨halloc, -⟩ := hpost
        unfold AllocPost at halloc
        rcases halloc with ⟨o, hr, -, hno, -⟩
        injection hr with hEq
        rw [hEq]
        exact hno
      · unfold longFromLongLong at hpost
        obtain ⟨hr, -⟩ := hpost
        simp at hr
    rw [hown, List.occurs_cons, if_pos rfl]
    change 1 + sampleInvocation.owned.occurs (Classical.choose hex).2 = 1
    rw [List.occurs_eq_zero_of_not_mem hfreshOwn]
  · exact (Classical.choose_spec hex).2.2.1

theorem witness_sourceNumberEffects_bigInt :
    let bytes : List UInt8 :=
      [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30,
       0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30,
       0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30]
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let effects := sourceNumberEffects sampleSingletons m1Alloc dictEnv
    ∃ (s' : ParserState) (o : ObjId),
      effects.newBigInt s0 bytes = .ok (s', o) ∧
      parseDecimalLong (bytes ++ [0]) =
        .ok 123456789012345678901234567890 ∧
      ParserInv sampleSingletons s' ∧
      s'.snk.base.refs.inv.heap.live o = true ∧
      CellIs s'.snk.base.refs.inv o
        (.int (PyLong.ofInt 123456789012345678901234567890)) := by
  dsimp only
  let bytes : List UInt8 :=
    [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30,
     0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30,
     0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30]
  let v : Int := 123456789012345678901234567890
  let obj : PyObject := .int (PyLong.ofInt v)
  let inv' : Invocation := sampleInvocation.alloc 9 obj
  let sink' : FusedDomState :=
    { base :=
        { refs := { inv := inv', cache := [], stack := [], root := none }
          stackCap := fusedInlineNodes
          onHeap := false
          frames := []
          pending := none
          scratch := ScratchState.empty
          keyCache := none
          cacheEnabled := true }
      stackPtr := none
      cachePtr := none
      cacheElemSize := 0 }
  let s' : ParserState := witnessState (ByteString.literal []) 0 sink'
  have hparseT : parseDecimalLong (bytes ++ [0]) = .ok v := by
    dsimp only [bytes, v]
    decide
  have hpost : AllocPost sampleInvocation obj (.newRef 9) inv' := by
    refine ⟨9, rfl, ?_, ?_, ?_, rfl⟩
    · decide
    · decide
    · decide
  have hmsInv : Invocation.MultiSafe sampleSingletons inv' :=
    (allocPost_multiSafe_shape (S := sampleSingletons)
      witness_sampleInvocation_multiSafe hpost
      (PyLong.ofInt_wellFormed v) rfl rfl (by simp) (by simp) (by simp)).1
  have hcell : CellIs inv' 9 obj := by
    refine ⟨HeapObject.mk obj 1 false, ?_, rfl⟩
    simp [inv', obj, Invocation.alloc, Heap.lookup, sampleInvocation,
      sampleHeap]
  have howned : inv'.owned = 9 :: sampleInvocation.owned := rfl
  have herr9 : 9 ∉ inv'.errRefs := by
    simp [inv', Invocation.alloc, Invocation.errRefs, sampleInvocation]
  have htrack : s'.snk.trackedOccurs 9 = 0 := by
    simp [s', sink', witnessState, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs, List.occurs]
  have hownocc : s'.snk.base.refs.inv.owned.occurs 9 = 1 := by
    have hfreshOwn : 9 ∉ sampleInvocation.owned := by decide
    have hocc0 : sampleInvocation.owned.occurs 9 = 0 :=
      List.occurs_eq_zero_of_not_mem hfreshOwn
    change inv'.owned.occurs 9 = 1
    rw [howned, List.occurs_cons, if_pos rfl, hocc0]
  have hslack : s'.snk.trackedOccurs 9 + 1 ≤
      s'.snk.base.refs.inv.owned.occurs 9 := by
    rw [htrack, hownocc]
    omega
  have hkc9 : 9 ∉
      (witnessState (ByteString.literal []) 0 witnessRootSink).keyCache.ids := by
    have hids := witness_keyCache_initial.2.2.2.2.2.1
    simp [witnessState, hids]
  have hinvS' : ParserInv sampleSingletons s' := by
    have h := parserInv_emptySink inv' hmsInv
    simpa [s', sink'] using h
  have hframe : DomNewCallFrame
      (witnessState (ByteString.literal []) 0 witnessRootSink) s' inv' := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOk : ParserNewBigIntOk sampleSingletons dictEnv
      (witnessState (ByteString.literal []) 0 witnessRootSink) s' bytes 9 := by
    refine ⟨?_, hmsInv, ?_, herr9, hslack, hkc9, hinvS', hframe,
      (by decide : 9 ∉ sampleInvocation.heap.objects),
      alloc_heap_preserved sampleInvocation 9 obj⟩
    · refine ⟨v, hparseT, rfl, rfl, PyLong.ofInt_wellFormed v⟩
    · refine ⟨v, hparseT, hcell, howned⟩
  have hex : ∃ p : ParserState × ObjId,
      ParserNewBigIntOk sampleSingletons dictEnv
        (witnessState (ByteString.literal []) 0 witnessRootSink) p.1 bytes p.2 :=
    ⟨(s', 9), hOk⟩
  have hsel : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newBigInt
      (witnessState (ByteString.literal []) 0 witnessRootSink) bytes =
      .ok ((Classical.choose hex).1, (Classical.choose hex).2) := by
    dsimp only [sourceNumberEffects, selectNewBigInt]
    rw [dif_pos hex]
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2,
    hsel, ?_, ?_, ?_, ?_⟩
  · simpa [bytes, v] using hparseT
  · exact (Classical.choose_spec hex).2.2.2.2.2.2.1
  · rcases (Classical.choose_spec hex).2.2.1 with ⟨v0, hparse0, hcell0, -⟩
    rcases hcell0 with ⟨c, hlook, -⟩
    unfold Heap.live
    rw [hlook]
    rfl
  · rcases (Classical.choose_spec hex).2.2.1 with ⟨v0, hparse0, hcell0, -⟩
    have hEq : LongParseResult.ok v0 = LongParseResult.ok v := by
      rw [← hparse0]
      exact hparseT
    injection hEq with hv
    rw [hv] at hcell0
    exact hcell0

theorem witness_sourceNumberEffects_floatLexeme :
    let bytes : List UInt8 := [0x31, 0x2E, 0x35]
    let s0 := witnessState (ByteString.literal []) 0 witnessRootSink
    let effects := sourceNumberEffects sampleSingletons m1Alloc dictEnv
    ∃ (s' : ParserState) (o : ObjId) (fl : Float),
      effects.newFloatLexeme s0 bytes = .ok (s', o) ∧
      floatOfDecimalBytes (bytes ++ [0]) = some fl ∧
      ParserInv sampleSingletons s' ∧
      s'.snk.base.refs.inv.heap.live o = true ∧
      CellIs s'.snk.base.refs.inv o (.float fl) := by
  dsimp only
  let bytes : List UInt8 := [0x31, 0x2E, 0x35]
  let fl : Float := Float.ofModel (Float.Model.ofScientific 15 (-1))
  let obj : PyObject := .float fl
  let inv' : Invocation := sampleInvocation.alloc 9 obj
  let sink' : FusedDomState :=
    { base :=
        { refs := { inv := inv', cache := [], stack := [], root := none }
          stackCap := fusedInlineNodes
          onHeap := false
          frames := []
          pending := none
          scratch := ScratchState.empty
          keyCache := none
          cacheEnabled := true }
      stackPtr := none
      cachePtr := none
      cacheElemSize := 0 }
  let s' : ParserState := witnessState (ByteString.literal []) 0 sink'
  have hflT : floatOfDecimalBytes (bytes ++ [0]) = some fl := by
    dsimp only [bytes, fl]
    simp [floatOfDecimalBytes, cStringBytes, parseDecimalFloatList,
      takeDigits, takeDigitsAux]
  have hpost : AllocPost sampleInvocation obj (.newRef 9) inv' := by
    refine ⟨9, rfl, ?_, ?_, ?_, rfl⟩
    · decide
    · decide
    · decide
  have hmsInv : Invocation.MultiSafe sampleSingletons inv' :=
    (allocPost_multiSafe_shape (S := sampleSingletons)
      witness_sampleInvocation_multiSafe hpost rfl rfl rfl
      (by simp) (by simp) (by simp)).1
  have hcell : CellIs inv' 9 obj := by
    refine ⟨HeapObject.mk obj 1 false, ?_, rfl⟩
    simp [inv', obj, Invocation.alloc, Heap.lookup, sampleInvocation,
      sampleHeap]
  have howned : inv'.owned = 9 :: sampleInvocation.owned := rfl
  have herr9 : 9 ∉ inv'.errRefs := by
    simp [inv', Invocation.alloc, Invocation.errRefs, sampleInvocation]
  have htrack : s'.snk.trackedOccurs 9 = 0 := by
    simp [s', sink', witnessState, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds, FusedRefs.stackIds, rootOccurs, List.occurs]
  have hownocc : s'.snk.base.refs.inv.owned.occurs 9 = 1 := by
    have hfreshOwn : 9 ∉ sampleInvocation.owned := by decide
    have hocc0 : sampleInvocation.owned.occurs 9 = 0 :=
      List.occurs_eq_zero_of_not_mem hfreshOwn
    change inv'.owned.occurs 9 = 1
    rw [howned, List.occurs_cons, if_pos rfl, hocc0]
  have hslack : s'.snk.trackedOccurs 9 + 1 ≤
      s'.snk.base.refs.inv.owned.occurs 9 := by
    rw [htrack, hownocc]
    omega
  have hkc9 : 9 ∉
      (witnessState (ByteString.literal []) 0 witnessRootSink).keyCache.ids := by
    have hids := witness_keyCache_initial.2.2.2.2.2.1
    simp [witnessState, hids]
  have hinvS' : ParserInv sampleSingletons s' := by
    have h := parserInv_emptySink inv' hmsInv
    simpa [s', sink'] using h
  have hframe : DomNewCallFrame
      (witnessState (ByteString.literal []) 0 witnessRootSink) s' inv' := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hOk : ParserNewFloatLexemeOk sampleSingletons dictEnv
      (witnessState (ByteString.literal []) 0 witnessRootSink) s' bytes 9 := by
    refine ⟨?_, hmsInv, ?_, herr9, hslack, hkc9, hinvS', hframe,
      (by decide : 9 ∉ sampleInvocation.heap.objects),
      alloc_heap_preserved sampleInvocation 9 obj⟩
    · refine ⟨fl, hflT, rfl, rfl⟩
    · refine ⟨fl, hflT, hcell, howned⟩
  have hex : ∃ p : ParserState × ObjId,
      ParserNewFloatLexemeOk sampleSingletons dictEnv
        (witnessState (ByteString.literal []) 0 witnessRootSink) p.1 bytes p.2 :=
    ⟨(s', 9), hOk⟩
  have hsel : (sourceNumberEffects sampleSingletons m1Alloc dictEnv).newFloatLexeme
      (witnessState (ByteString.literal []) 0 witnessRootSink) bytes =
      .ok ((Classical.choose hex).1, (Classical.choose hex).2) := by
    dsimp only [sourceNumberEffects, selectNewFloatLexeme]
    rw [dif_pos hex]
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2, fl,
    hsel, ?_, ?_, ?_, ?_⟩
  · simpa [bytes, fl] using hflT
  · exact (Classical.choose_spec hex).2.2.2.2.2.2.1
  · rcases (Classical.choose_spec hex).2.2.1 with ⟨f0, hfl0, hcell0, -⟩
    rcases hcell0 with ⟨c, hlook, -⟩
    unfold Heap.live
    rw [hlook]
    rfl
  · rcases (Classical.choose_spec hex).2.2.1 with ⟨f0, hfl0, hcell0, -⟩
    have hEq : Option.some f0 = Option.some fl := by
      rw [← hfl0]
      exact hflT
    injection hEq with hfv
    rw [hfv] at hcell0
    exact hcell0

end Zjson.ParserProof.FusedRefinement
