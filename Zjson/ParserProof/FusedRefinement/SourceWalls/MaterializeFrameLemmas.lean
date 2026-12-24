/-
M1 source-frame preservation lemmas for the C19 `materializeInner`
source-denotation proof.

The module supplies:

* `M1ProtectedCell`, the protected-cell predicate for a live allocation id
  disjoint from the receiver's stack, key-cache and scratch pointers, and
  `M1Frame`, its well-formedness companion;
* frame lemmas for the fused-builder allocation/growth/deinit operations
  (`FusedEnsureDenotes`, `FusedPushDenotes`, `FusedPushCachedDenotes`,
  `FusedPushBuiltDenotes`, `FusedKeyCacheDenotes`, `FusedRememberKeyDenotes`,
  `FusedDeinitDenotes`) and the scratch/code-buffer growth path;
* frame lemmas for the concrete source parser operations over `sourceFullOps`,
  the string/number/literal helpers, the success-prioritized DOM/end adapters,
  and the `ParserStringReceiverFrame` constructors;
* the composed parser induction through `parseValueHereAuxInv`,
  `parseArrayAuxInv`, `parseArrayLoopInv`, `parseObjectAuxInv`,
  `parseObjectLoopInv` and `parserRunSourceInv`;
* `validUtf8Source` cell preservation and the C19 deinit/outcome readback
  facts.

All statements are proof-only helper lemmas for `MaterializeInnerSource`; no
public wall-row theorem statement is changed.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserSourceAdapters
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserStringEffectsRealization
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserNumberEffectsRealization
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodsModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ValidUtf8SourceClosure
import Zjson.MemoryBridge.FusedDomDeinitContracts
import Zjson.MemoryBridge.FusedDomEndContracts
import Zjson.MemoryBridge.FusedCacheContracts
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.BufferGrowth

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Classical
open Zjson.Core (AllocId PtrDesc)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Protected cells and frame invariants -/

/-- A live allocation id that is not named by the receiver's managed stack,
key-cache or scratch pointers. -/
def M1ProtectedCell (id : AllocId) (m : Mem) (st : FusedDomState) : Prop :=
  m.cells id ≠ none ∧
  (∀ p, st.stackPtr = some p → p.prov.id ≠ id) ∧
  (∀ p, st.cachePtr = some p → p.prov.id ≠ id) ∧
  (∀ p, st.base.scratch.ptr = some p → p.prov.id ≠ id)

theorem M1ProtectedCell.cells {id : AllocId} {m : Mem} {st : FusedDomState}
    (h : M1ProtectedCell id m st) : m.cells id ≠ none := h.1

theorem M1ProtectedCell.stack {id : AllocId} {m : Mem} {st : FusedDomState}
    (h : M1ProtectedCell id m st) : ∀ p, st.stackPtr = some p → p.prov.id ≠ id := h.2.1

theorem M1ProtectedCell.cache {id : AllocId} {m : Mem} {st : FusedDomState}
    (h : M1ProtectedCell id m st) : ∀ p, st.cachePtr = some p → p.prov.id ≠ id := h.2.2.1

theorem M1ProtectedCell.scratch {id : AllocId} {m : Mem} {st : FusedDomState}
    (h : M1ProtectedCell id m st) :
    ∀ p, st.base.scratch.ptr = some p → p.prov.id ≠ id := h.2.2.2

/-- The well-formedness companion of `M1ProtectedCell`. -/
def M1Frame (id : AllocId) (m : Mem) (st : FusedDomState) : Prop :=
  m.WF ∧ M1ProtectedCell id m st

/-- The parser-state form of `M1Frame`. -/
def M1ParserFrame (id : AllocId) (s : ParserState) : Prop :=
  M1Frame id s.mem s.snk

theorem M1Frame.wf {id : AllocId} {m : Mem} {st : FusedDomState}
    (h : M1Frame id m st) : m.WF := h.1

theorem M1Frame.prot {id : AllocId} {m : Mem} {st : FusedDomState}
    (h : M1Frame id m st) : M1ProtectedCell id m st := h.2

theorem M1ProtectedCell.of_cell {id : AllocId} {m m' : Mem} {st : FusedDomState}
    (h : M1ProtectedCell id m st) (hcell : m'.cells id = m.cells id) :
    M1ProtectedCell id m' st :=
  ⟨by rw [hcell]; exact h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem M1ProtectedCell.of_ptrs {id : AllocId} {m : Mem} {st st' : FusedDomState}
    (h : M1ProtectedCell id m st)
    (hsp : st'.stackPtr = st.stackPtr)
    (hcp : st'.cachePtr = st.cachePtr)
    (hscr : st'.base.scratch = st.base.scratch) :
    M1ProtectedCell id m st' := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro p hp
    rw [hsp] at hp
    exact h.2.1 p hp
  · intro p hp
    rw [hcp] at hp
    exact h.2.2.1 p hp
  · intro p hp
    rw [hscr] at hp
    exact h.2.2.2 p hp

theorem M1ProtectedCell.of_cell_ptrs {id : AllocId} {m m' : Mem}
    {st st' : FusedDomState}
    (h : M1ProtectedCell id m st)
    (hcell : m'.cells id = m.cells id)
    (hsp : st'.stackPtr = st.stackPtr)
    (hcp : st'.cachePtr = st.cachePtr)
    (hscr : st'.base.scratch = st.base.scratch) :
    M1ProtectedCell id m' st' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcell]
    exact h.1
  · intro p hp
    rw [hsp] at hp
    exact h.2.1 p hp
  · intro p hp
    rw [hcp] at hp
    exact h.2.2.1 p hp
  · intro p hp
    rw [hscr] at hp
    exact h.2.2.2 p hp

theorem M1Frame.of_cell_ptrs {id : AllocId} {m m' : Mem}
    {st st' : FusedDomState}
    (h : M1Frame id m st) (hwf' : m'.WF)
    (hcell : m'.cells id = m.cells id)
    (hsp : st'.stackPtr = st.stackPtr)
    (hcp : st'.cachePtr = st.cachePtr)
    (hscr : st'.base.scratch = st.base.scratch) :
    M1Frame id m' st' :=
  ⟨hwf', M1ProtectedCell.of_cell_ptrs h.2 hcell hsp hcp hscr⟩

theorem M1Frame.of_ptrs {id : AllocId} {m : Mem} {st st' : FusedDomState}
    (h : M1Frame id m st)
    (hsp : st'.stackPtr = st.stackPtr)
    (hcp : st'.cachePtr = st.cachePtr)
    (hscr : st'.base.scratch = st.base.scratch) :
    M1Frame id m st' :=
  ⟨h.1, M1ProtectedCell.of_ptrs h.2 hsp hcp hscr⟩

theorem M1ParserFrame.of_state {id : AllocId} {s s' : ParserState}
    (h : M1ParserFrame id s)
    (hmem : s'.mem = s.mem)
    (hsp : s'.snk.stackPtr = s.snk.stackPtr)
    (hcp : s'.snk.cachePtr = s.snk.cachePtr)
    (hscr : s'.snk.base.scratch = s.snk.base.scratch) :
    M1ParserFrame id s' := by
  unfold M1ParserFrame M1Frame at h ⊢
  refine ⟨?_, M1ProtectedCell.of_cell_ptrs h.2 ?_ hsp hcp hscr⟩
  · rw [hmem]
    exact h.1
  · rw [hmem]

theorem M1ParserFrame.to_frame {id : AllocId} {s : ParserState}
    (h : M1ParserFrame id s) : M1Frame id s.mem s.snk := by
  unfold M1ParserFrame at h
  exact h

theorem M1Frame.to_parser {id : AllocId} {m : Mem} {st : FusedDomState}
    {s : ParserState} (h : M1Frame id m st)
    (hm : s.mem = m) (hs : s.snk = st) : M1ParserFrame id s := by
  unfold M1ParserFrame
  rw [hm, hs]
  exact h

theorem M1ParserFrame.protected {id : AllocId} {s : ParserState}
    (h : M1ParserFrame id s) : M1ProtectedCell id s.mem s.snk := h.2

theorem M1ParserFrame.wf {id : AllocId} {s : ParserState}
    (h : M1ParserFrame id s) : s.mem.WF := h.1

/-! ## Low-level memory frame helpers -/

theorem rawFree_cells_other {m : Mem} {p : Ptr} {id : AllocId}
    (hne : id ≠ p.prov.id) :
    (rawFree m p).cells id = m.cells id := by
  unfold rawFree
  cases h : m.free? p with
  | ok m' => exact Mem.free_other h hne
  | error _ => rfl

theorem rawFree_wf {m : Mem} (hwf : m.WF) (p : Ptr) : (rawFree m p).WF := by
  unfold rawFree
  cases h : m.free? p with
  | ok m' => exact Mem.free_wf hwf h
  | error _ => exact hwf

private theorem writeRangeAux_cells_other {dst : Ptr} {get : Nat → Nat}
    {db i n k : Nat} {m m' : Mem}
    (h : writeRangeAux dst get db i n m k = .ok m')
    {id : AllocId} (hid : id ≠ dst.prov.id) :
    m'.cells id = m.cells id := by
  induction k generalizing i m with
  | zero =>
      unfold writeRangeAux at h
      cases h
      rfl
  | succ k ih =>
      unfold writeRangeAux at h
      by_cases hlt : i < n
      · rw [if_pos hlt] at h
        cases hs : dst.store? m (db + i) (get i) with
        | error f => simp [hs] at h
        | ok m1 =>
            simp only [hs] at h
            rw [ih (i := i + 1) (m := m1) h]
            exact Ptr.store_cells_other hs hid
      · rw [if_neg hlt] at h
        cases h
        rfl

private theorem writeRangeAux_wf {dst : Ptr} {get : Nat → Nat}
    {db i n k : Nat} {m m' : Mem}
    (hwf : m.WF) (h : writeRangeAux dst get db i n m k = .ok m') : m'.WF := by
  induction k generalizing i m with
  | zero =>
      unfold writeRangeAux at h
      cases h
      exact hwf
  | succ k ih =>
      unfold writeRangeAux at h
      by_cases hlt : i < n
      · rw [if_pos hlt] at h
        cases hs : dst.store? m (db + i) (get i) with
        | error f => simp [hs] at h
        | ok m1 =>
            simp only [hs] at h
            exact ih (i := i + 1) (m := m1) (Ptr.store_wf hwf hs) h
      · rw [if_neg hlt] at h
        cases h
        exact hwf

theorem writeRange_cells_other {dst : Ptr} {get : Nat → Nat}
    {db n : Nat} {m m' : Mem}
    (h : writeRange dst get db n m = .ok m')
    {id : AllocId} (hid : id ≠ dst.prov.id) :
    m'.cells id = m.cells id :=
  writeRangeAux_cells_other (k := n) (i := 0) h hid

theorem writeRange_wf {dst : Ptr} {get : Nat → Nat}
    {db n : Nat} {m m' : Mem}
    (hwf : m.WF) (h : writeRange dst get db n m = .ok m') : m'.WF :=
  writeRangeAux_wf (k := n) (i := 0) hwf h

private theorem copyRangeAux_cells_other {dst src : Ptr} {db sb : Nat}
    {k i n : Nat} {m m' : Mem}
    (h : copyRangeAux dst src db sb i n m k = .ok m')
    {id : AllocId} (hid : id ≠ dst.prov.id) :
    m'.cells id = m.cells id := by
  induction k generalizing i m with
  | zero =>
      unfold copyRangeAux at h
      cases h
      rfl
  | succ k ih =>
      unfold copyRangeAux at h
      by_cases hlt : i < n
      · rw [if_pos hlt] at h
        cases hl : src.load? m (sb + i) with
        | error f => simp [hl] at h
        | ok v =>
            simp only [hl] at h
            cases hs : dst.store? m (db + i) v with
            | error f => simp [hs] at h
            | ok m1 =>
                simp only [hs] at h
                rw [ih (i := i + 1) (m := m1) h]
                exact Ptr.store_cells_other hs hid
      · rw [if_neg hlt] at h
        cases h
        rfl

private theorem copyRangeAux_wf {dst src : Ptr} {db sb : Nat}
    {k i n : Nat} {m m' : Mem}
    (hwf : m.WF) (h : copyRangeAux dst src db sb i n m k = .ok m') : m'.WF := by
  induction k generalizing i m with
  | zero =>
      unfold copyRangeAux at h
      cases h
      exact hwf
  | succ k ih =>
      unfold copyRangeAux at h
      by_cases hlt : i < n
      · rw [if_pos hlt] at h
        cases hl : src.load? m (sb + i) with
        | error f => simp [hl] at h
        | ok v =>
            simp only [hl] at h
            cases hs : dst.store? m (db + i) v with
            | error f => simp [hs] at h
            | ok m1 =>
                simp only [hs] at h
                exact ih (i := i + 1) (m := m1) (Ptr.store_wf hwf hs) h
      · rw [if_neg hlt] at h
        cases h
        exact hwf

theorem copyRange_cells_other {dst src : Ptr} {db sb n : Nat} {m m' : Mem}
    (h : copyRange dst src db sb n m = .ok m')
    {id : AllocId} (hid : id ≠ dst.prov.id) :
    m'.cells id = m.cells id :=
  copyRangeAux_cells_other (k := n) (i := 0) h hid

theorem copyRange_wf {dst src : Ptr} {db sb n : Nat} {m m' : Mem}
    (hwf : m.WF) (h : copyRange dst src db sb n m = .ok m') : m'.WF :=
  copyRangeAux_wf (k := n) (i := 0) hwf h

theorem writeStackSlotMem_cells_other (st : FusedDomState) (m : Mem)
    (idx : Nat) {id : AllocId}
    (hid : ∀ p : Ptr, st.stackPtr = some p → id ≠ p.prov.id) :
    (writeStackSlotMem st m idx).cells id = m.cells id := by
  unfold writeStackSlotMem
  cases hp : st.stackPtr with
  | none => rfl
  | some p =>
      simp only [hp]
      cases hw : writeRange p (fun _ => 0)
          (idx * fusedStackElemSize) fusedStackElemSize m with
      | ok m' =>
          simp only [hw]
          exact writeRange_cells_other hw (hid p hp)
      | error f =>
          simp only [hw]

theorem writeStackSlotMem_wf (st : FusedDomState) (m : Mem) (idx : Nat)
    (hwf : m.WF) : (writeStackSlotMem st m idx).WF := by
  unfold writeStackSlotMem
  cases hp : st.stackPtr with
  | none => exact hwf
  | some p =>
      simp only [hp]
      cases hw : writeRange p (fun _ => 0)
          (idx * fusedStackElemSize) fusedStackElemSize m with
      | ok m' => exact writeRange_wf hwf hw
      | error f => exact hwf

theorem copyStackPrefixMem_cells_other {dst : Ptr} {oldPtr : Option Ptr}
    {count : Nat} {m : Mem} {id : AllocId} (hid : id ≠ dst.prov.id) :
    (copyStackPrefixMem dst oldPtr count m).cells id = m.cells id := by
  unfold copyStackPrefixMem copyStackPrefix
  by_cases hc : count = 0
  · simp [hc]
  · simp only [if_neg hc]
    cases oldPtr with
    | none =>
        cases hw : writeRange dst (fun _ => 0) 0
            (count * fusedStackElemSize) m with
        | ok m' =>
            simp only [hw]
            exact writeRange_cells_other hw hid
        | error f =>
            simp only [hw]
    | some src =>
        cases hcr : copyRange dst src 0 0
            (count * fusedStackElemSize) m with
        | ok m' =>
            simp only [hcr]
            exact copyRange_cells_other hcr hid
        | error f =>
            simp only [hcr]

theorem copyStackPrefixMem_wf {dst : Ptr} {oldPtr : Option Ptr}
    {count : Nat} {m : Mem} (hwf : m.WF) :
    (copyStackPrefixMem dst oldPtr count m).WF := by
  unfold copyStackPrefixMem copyStackPrefix
  by_cases hc : count = 0
  · simpa [hc] using hwf
  · simp only [if_neg hc]
    cases oldPtr with
    | none =>
        cases hw : writeRange dst (fun _ => 0) 0
            (count * fusedStackElemSize) m with
        | ok m' =>
            simp only [hw]
            exact writeRange_wf hwf hw
        | error f =>
            simp only [hw]
            exact hwf
    | some src =>
        cases hcr : copyRange dst src 0 0
            (count * fusedStackElemSize) m with
        | ok m' =>
            simp only [hcr]
            exact copyRange_wf hwf hcr
        | error f =>
            simp only [hcr]
            exact hwf

theorem ensureCopyMem_cells_other (st : FusedDomState) (p : Ptr) (m1 : Mem)
    {id : AllocId} (hid : id ≠ p.prov.id) :
    (ensureCopyMem st p m1).cells id = m1.cells id := by
  unfold ensureCopyMem
  exact copyStackPrefixMem_cells_other (dst := p)
    (oldPtr := if st.base.onHeap then st.stackPtr else none)
    (count := st.base.refs.stack.length) hid

theorem ensureCopyMem_wf (st : FusedDomState) (p : Ptr) (m1 : Mem)
    (hwf : m1.WF) : (ensureCopyMem st p m1).WF := by
  unfold ensureCopyMem
  exact copyStackPrefixMem_wf hwf

theorem ensureFreeMem_cells_other (st : FusedDomState) (m2 : Mem)
    {id : AllocId}
    (hid : ∀ old : Ptr, st.stackPtr = some old → old.prov.id ≠ id) :
    (ensureFreeMem st m2).cells id = m2.cells id := by
  unfold ensureFreeMem
  by_cases hon : st.base.onHeap = true
  · rw [if_pos hon]
    cases hsp : st.stackPtr with
    | none => rfl
    | some old =>
        simp only [hsp]
        exact rawFree_cells_other (hne := (hid old hsp).symm)
  · rw [if_neg hon]

theorem ensureFreeMem_wf (st : FusedDomState) {m2 : Mem} (hwf : m2.WF) :
    (ensureFreeMem st m2).WF := by
  unfold ensureFreeMem
  by_cases hon : st.base.onHeap = true
  · rw [if_pos hon]
    cases hsp : st.stackPtr with
    | none => exact hwf
    | some old => exact rawFree_wf hwf old
  · rw [if_neg hon]
    exact hwf

private theorem sliceAlloc_output_len {A : AllocOp} {m m' : Mem}
    {elemSize len outLen : Nat} {ptr : Option Ptr}
    (h : sliceAlloc A m elemSize len = .ok ptr outLen m') : outLen = len := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
    exact hz.symm
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none => simp [ha] at h
      | some pm =>
          cases pm with
          | mk q m2 =>
              simp only [ha] at h
              injection h with _ hlen _
              exact hlen.symm

private theorem sliceAlloc_ok_some_alloc {A : AllocOp} {m m' : Mem}
    {elemSize len outLen : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize len = .ok (some p) outLen m') :
    outLen = len ∧ A.alloc m (len * elemSize) = some (p, m') := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none => simp [ha] at h
      | some pm =>
          cases pm with
          | mk q m2 =>
              simp only [ha] at h
              injection h with hp hlen hm
              have hq : p = q := Option.some.inj hp.symm
              have hm2 : m' = m2 := hm.symm
              refine ⟨hlen.symm, ?_⟩
              rw [hq, hm2]

private theorem sliceAlloc_ok_none_eq {A : AllocOp} {m m' : Mem}
    {elemSize len outLen : Nat}
    (h : sliceAlloc A m elemSize len = .ok none outLen m') : m' = m := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
    rfl
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none => simp [ha] at h
      | some pm =>
          cases pm with
          | mk q m2 => simp [ha] at h

private theorem sliceAlloc_fail_eq {A : AllocOp} {m m' : Mem}
    {elemSize len : Nat}
    (h : sliceAlloc A m elemSize len = .fail m') : m' = m := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
      rfl
    · rw [if_neg hov] at h
      cases ha : A.alloc m (len * elemSize) with
      | none =>
          simp only [ha] at h
          cases h
          rfl
      | some pm =>
          cases pm with
          | mk p m1 =>
              simp only [ha] at h
              cases h

/-! ## Fused ensure, push, pushCached and pushBuilt frames -/

theorem FusedEnsureDenotes_preserves_frame {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {need : Nat} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedEnsureDenotes A m st need = .ok st' m') :
    M1Frame id m' st' := by
  unfold FusedEnsureDenotes at h
  have hwf : m.WF := hframe.wf
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
    exact hframe
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
      refine ⟨hwf, M1ProtectedCell.of_ptrs hprot ?_ ?_ ?_⟩
      · rfl
      · rfl
      · rfl
    · rw [if_neg hinl] at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none => simp [hg] at h
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail mf => simp [hs] at h
          | ok ptr outLen m1 =>
              cases ptr with
              | none => simp [hs] at h
              | some p =>
                  simp only [hs] at h
                  cases h
                  obtain ⟨_, halloc⟩ := sliceAlloc_ok_some_alloc (A := A) (h := hs)
                  obtain ⟨hm1wf, _, _, _, _, hfresh, _, hother, _, _⟩ :=
                    hA m (cap * fusedStackElemSize) p m1 hwf halloc
                  have hpne : p.prov.id ≠ id := by
                    intro hEq
                    apply hprot.cells
                    rw [← hEq]
                    exact hfresh
                  have hneid : id ≠ p.prov.id := fun hEq => hpne hEq.symm
                  have hm1 : m1.cells id = m.cells id := hother id hneid
                  have hm2 : (ensureCopyMem st p m1).cells id = m1.cells id :=
                    ensureCopyMem_cells_other st p m1 hneid
                  have hm3 : (ensureFreeMem st (ensureCopyMem st p m1)).cells id =
                      (ensureCopyMem st p m1).cells id := by
                    apply ensureFreeMem_cells_other
                    intro old hold
                    exact hprot.stack old hold
                  have hwf2 : (ensureCopyMem st p m1).WF :=
                    ensureCopyMem_wf st p m1 hm1wf
                  have hwf3 : (ensureFreeMem st (ensureCopyMem st p m1)).WF :=
                    ensureFreeMem_wf st hwf2
                  refine ⟨hwf3, ?_⟩
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [hm3, hm2, hm1]
                    exact hprot.cells
                  · intro q hq
                    have hsp : (ensureGrowState st cap p).stackPtr = some p := rfl
                    rw [hsp] at hq
                    injection hq with hpq
                    rw [← hpq]
                    exact hpne
                  · intro q hq
                    exact hprot.cache q (by simpa [ensureGrowState] using hq)
                  · intro q hq
                    exact hprot.scratch q (by simpa [ensureGrowState] using hq)

theorem FusedEnsureDenotes_fail_eq {A : AllocOp} {m m' : Mem}
    {st : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .fail m') : m' = m := by
  unfold FusedEnsureDenotes at h
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
    · rw [if_neg hinl] at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none =>
          simp only [hg] at h
          injection h with hm
          exact hm.symm
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail mf =>
              simp only [hs] at h
              injection h with hm
              rw [← hm]
              exact sliceAlloc_fail_eq hs
          | ok ptr outLen m1 =>
              cases ptr with
              | none =>
                  simp only [hs] at h
                  injection h with hm
                  rw [← hm]
                  exact sliceAlloc_ok_none_eq hs
              | some p => simp [hs] at h

private theorem setRoot_stackPtr (st : FusedDomState) (value : Option ObjId) :
    (st.setRoot value).stackPtr = st.stackPtr := by
  simp [FusedDomState.setRoot]

private theorem setRoot_cachePtr (st : FusedDomState) (value : Option ObjId) :
    (st.setRoot value).cachePtr = st.cachePtr := by
  simp [FusedDomState.setRoot]

private theorem setRoot_scratch (st : FusedDomState) (value : Option ObjId) :
    (st.setRoot value).base.scratch = st.base.scratch := by
  simp [FusedDomState.setRoot]

private theorem pushStack_stackPtr (st : FusedDomState) (value : Option ObjId) :
    (st.pushStack value).stackPtr = st.stackPtr := by
  simp [FusedDomState.pushStack]

private theorem pushStack_cachePtr (st : FusedDomState) (value : Option ObjId) :
    (st.pushStack value).cachePtr = st.cachePtr := by
  simp [FusedDomState.pushStack]

private theorem pushStack_scratch (st : FusedDomState) (value : Option ObjId) :
    (st.pushStack value).base.scratch = st.base.scratch := by
  simp [FusedDomState.pushStack]

theorem retainPushStackState_stackPtr (st : FusedDomState) (obj : ObjId) :
    (retainPushStackState st obj).stackPtr = st.stackPtr := by
  simp [retainPushStackState]

theorem retainPushStackState_cachePtr (st : FusedDomState) (obj : ObjId) :
    (retainPushStackState st obj).cachePtr = st.cachePtr := by
  simp [retainPushStackState]

theorem retainPushStackState_scratch (st : FusedDomState) (obj : ObjId) :
    (retainPushStackState st obj).base.scratch = st.base.scratch := by
  simp [retainPushStackState]

private theorem retainRootState_stackPtr (st : FusedDomState) (obj : ObjId) :
    (retainRootState st obj).stackPtr = st.stackPtr := by
  simp [retainRootState]

private theorem retainRootState_cachePtr (st : FusedDomState) (obj : ObjId) :
    (retainRootState st obj).cachePtr = st.cachePtr := by
  simp [retainRootState]

private theorem retainRootState_scratch (st : FusedDomState) (obj : ObjId) :
    (retainRootState st obj).base.scratch = st.base.scratch := by
  simp [retainRootState]

private theorem FusedNoteState_scratch (st : FusedBuilderState) (e : Fail) :
    (FusedNoteState st e).scratch = st.scratch := by
  unfold FusedNoteState
  split <;> rfl

theorem FusedPushDenotes_preserves_frame_ok {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    M1Frame id m' st' := by
  unfold FusedPushDenotes at h
  have hwf : m.WF := hframe.wf
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
    exact ⟨hwf, M1ProtectedCell.of_ptrs hprot
      (setRoot_stackPtr st value) (setRoot_cachePtr st value)
      (setRoot_scratch st value)⟩
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      refine ⟨writeStackSlotMem_wf st m st.base.refs.stack.length hwf, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [writeStackSlotMem_cells_other st m st.base.refs.stack.length
          (fun p hp => (hprot.stack p hp).symm)]
        exact hprot.cells
      · intro p hp
        rw [pushStack_stackPtr] at hp
        exact hprot.stack p hp
      · intro p hp
        rw [pushStack_cachePtr] at hp
        exact hprot.cache p hp
      · intro p hp
        rw [pushStack_scratch] at hp
        exact hprot.scratch p hp
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | fail mf =>
          cases value <;> simp [hEnsure] at h
      | ok es me =>
          simp only [hEnsure] at h
          cases h
          have heframe := FusedEnsureDenotes_preserves_frame hA hframe hEnsure
          have hcell := writeStackSlotMem_cells_other es me
            st.base.refs.stack.length (id := id)
            (fun p hp => (heframe.prot.stack p hp).symm)
          have hprot' := M1ProtectedCell.of_cell_ptrs heframe.prot hcell
            (pushStack_stackPtr es value) (pushStack_cachePtr es value)
            (pushStack_scratch es value)
          exact ⟨writeStackSlotMem_wf es me st.base.refs.stack.length heframe.wf,
            hprot'⟩

theorem FusedPushDenotes_preserves_frame_error {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId} {e : Fail}
    {id : AllocId}
    (hframe : M1Frame id m st)
    (h : FusedPushDenotes A E m st value = .error e st' m') :
    M1Frame id m' st' := by
  unfold FusedPushDenotes at h
  have hwf : m.WF := hframe.wf
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me => simp [hEnsure] at h
      | fail mf =>
          simp only [hEnsure] at h
          cases value with
          | none =>
              injection h with he hst hm
              rw [← hst, ← hm]
              have hmf : mf = m := FusedEnsureDenotes_fail_eq hEnsure
              rw [hmf]
              exact hframe
          | some o =>
              injection h with he hst hm
              rw [← hst, ← hm]
              have hmf : mf = m := FusedEnsureDenotes_fail_eq hEnsure
              rw [hmf]
              exact ⟨hwf, M1ProtectedCell.of_ptrs hprot rfl rfl rfl⟩

theorem FusedPushDenotes_preserves_frame {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st) :
    match FusedPushDenotes A E m st value with
    | .ok st' m' => M1Frame id m' st'
    | .error _ st' m' => M1Frame id m' st' := by
  cases h : FusedPushDenotes A E m st value with
  | ok st' m' => exact FusedPushDenotes_preserves_frame_ok hA hframe h
  | error e st' m' => exact FusedPushDenotes_preserves_frame_error hframe h

theorem FusedPushCachedDenotes_preserves_frame_ok {A : AllocOp}
    {m m' : Mem} {st st' : FusedDomState} {obj : ObjId} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    M1Frame id m' st' := by
  unfold FusedPushCachedDenotes at h
  have hwf : m.WF := hframe.wf
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
    exact ⟨hwf, M1ProtectedCell.of_ptrs hprot
      (retainRootState_stackPtr st obj) (retainRootState_cachePtr st obj)
      (retainRootState_scratch st obj)⟩
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      refine ⟨writeStackSlotMem_wf (retainPushStackState st obj) m
        st.base.refs.stack.length hwf, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [writeStackSlotMem_cells_other (retainPushStackState st obj) m
          st.base.refs.stack.length (id := id) (fun p hp => by
            rw [retainPushStackState_stackPtr] at hp
            exact (hprot.stack p hp).symm)]
        exact hprot.cells
      · intro p hp
        rw [retainPushStackState_stackPtr] at hp
        exact hprot.stack p hp
      · intro p hp
        rw [retainPushStackState_cachePtr] at hp
        exact hprot.cache p hp
      · intro p hp
        rw [retainPushStackState_scratch] at hp
        exact hprot.scratch p hp
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | fail mf => simp [hEnsure] at h
      | ok es me =>
          simp only [hEnsure] at h
          cases h
          have heframe := FusedEnsureDenotes_preserves_frame hA hframe hEnsure
          have hcell := writeStackSlotMem_cells_other (retainPushStackState es obj) me
            es.base.refs.stack.length (id := id) (fun p hp => by
              rw [retainPushStackState_stackPtr] at hp
              exact (heframe.prot.stack p hp).symm)
          have hprot' := M1ProtectedCell.of_cell_ptrs heframe.prot hcell
            (retainPushStackState_stackPtr es obj)
            (retainPushStackState_cachePtr es obj)
            (retainPushStackState_scratch es obj)
          exact ⟨writeStackSlotMem_wf (retainPushStackState es obj) me
            es.base.refs.stack.length heframe.wf, hprot'⟩

theorem FusedPushCachedDenotes_preserves_frame_error {A : AllocOp}
    {m m' : Mem} {st st' : FusedDomState} {obj : ObjId} {e : Fail}
    {id : AllocId}
    (hframe : M1Frame id m st)
    (h : FusedPushCachedDenotes A m st obj = .error e st' m') :
    M1Frame id m' st' := by
  unfold FusedPushCachedDenotes at h
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me => simp [hEnsure] at h
      | fail mf =>
          simp only [hEnsure] at h
          injection h with he hst hm
          rw [← hst, ← hm]
          have hmf : mf = m := FusedEnsureDenotes_fail_eq hEnsure
          rw [hmf]
          exact hframe

theorem FusedPushCachedDenotes_preserves_frame {A : AllocOp}
    {m m' : Mem} {st st' : FusedDomState} {obj : ObjId} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st) :
    match FusedPushCachedDenotes A m st obj with
    | .ok st' m' => M1Frame id m' st'
    | .error _ st' m' => M1Frame id m' st' := by
  cases h : FusedPushCachedDenotes A m st obj with
  | ok st' m' => exact FusedPushCachedDenotes_preserves_frame_ok hA hframe h
  | error e st' m' => exact FusedPushCachedDenotes_preserves_frame_error hframe h

theorem FusedPushBuiltDenotes_preserves_frame_ok {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedPushBuiltDenotes A E m st built = .ok st' m') :
    M1Frame id m' st' := by
  unfold FusedPushBuiltDenotes at h
  cases built with
  | ok o => exact FusedPushDenotes_preserves_frame_ok hA hframe h
  | error e =>
      let stN : FusedDomState :=
        { st with base := FusedNoteState st.base e }
      have hframeN : M1Frame id m stN :=
        hframe.of_ptrs rfl rfl (FusedNoteState_scratch st.base e)
      exact FusedPushDenotes_preserves_frame_ok hA hframeN h

theorem FusedPushBuiltDenotes_preserves_frame_error {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    {e : Fail} {id : AllocId}
    (hframe : M1Frame id m st)
    (h : FusedPushBuiltDenotes A E m st built = .error e st' m') :
    M1Frame id m' st' := by
  unfold FusedPushBuiltDenotes at h
  cases built with
  | ok o => exact FusedPushDenotes_preserves_frame_error hframe h
  | error f =>
      let stN : FusedDomState :=
        { st with base := FusedNoteState st.base f }
      have hframeN : M1Frame id m stN :=
        hframe.of_ptrs rfl rfl (FusedNoteState_scratch st.base f)
      exact FusedPushDenotes_preserves_frame_error hframeN h

theorem FusedPushBuiltDenotes_preserves_frame {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st) :
    match FusedPushBuiltDenotes A E m st built with
    | .ok st' m' => M1Frame id m' st'
    | .error _ st' m' => M1Frame id m' st' := by
  cases h : FusedPushBuiltDenotes A E m st built with
  | ok st' m' => exact FusedPushBuiltDenotes_preserves_frame_ok hA hframe h
  | error e st' m' => exact FusedPushBuiltDenotes_preserves_frame_error hframe h

/-! ## Key cache and `rememberKey` frames -/

private theorem FusedKeyCacheDenotes_frame {A : AllocOp} {m m' : Mem}
    {st st' : FusedBuilderState} {elemSize : Nat} {kc : KeyCacheState}
    {id : AllocId}
    (hA : A.Admissible) (hwf : m.WF) (hcell : m.cells id ≠ none)
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st', m')) :
    m'.WF ∧
      m'.cells id = m.cells id ∧
      st'.scratch = st.scratch ∧
      st'.keyCache = some kc ∧
      (st.keyCache = none →
        ∃ p : Ptr, keyCacheAllocPtr A m elemSize = some p ∧
          p.prov.id ≠ id) := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some kc0 =>
      simp only [hk] at h
      have hp := Option.some.inj h
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hkc, hstEq, hmEq⟩
      rw [← hkc, ← hstEq, ← hmEq]
      refine ⟨hwf, rfl, rfl, hk, ?_⟩
      intro hnone
      cases hnone
  | none =>
      simp only [hk] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | fail mf => simp [hs] at h
      | ok ptr outLen m1 =>
          cases ptr with
          | none => simp [hs] at h
          | some p =>
              have hlen := sliceAlloc_output_len (h := hs)
              subst outLen
              simp only [hs] at h
              have hp := Option.some.inj h
              simp only [Prod.mk.injEq] at hp
              rcases hp with ⟨hkc, hstEq, hmEq⟩
              obtain ⟨houtlen, halloc⟩ := sliceAlloc_ok_some_alloc (A := A) (h := hs)
              obtain ⟨hm1wf, _, _, _, _, hfresh, _, hother, _, _⟩ :=
                hA m (1 * elemSize) p m1 hwf halloc
              have hpne : p.prov.id ≠ id := by
                intro hEq
                apply hcell
                rw [← hEq]
                exact hfresh
              have hneid : id ≠ p.prov.id := fun hEq => hpne hEq.symm
              have hm1 : m1.cells id = m.cells id := hother id hneid
              rw [← hkc, ← hstEq, ← hmEq]
              refine ⟨hm1wf, hm1, rfl, rfl, ?_⟩
              intro _
              refine ⟨p, keyCacheAllocPtr_eq_of_sliceAlloc hs, hpne⟩

private theorem FusedRememberKeyDenotes_frame {A : AllocOp} {m m' : Mem}
    {st st' : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId} {id : AllocId}
    (hA : A.Admissible) (hwf : m.WF) (hcell : m.cells id ≠ none)
    (h : FusedRememberKeyDenotes A m st elemSize bytes len obj = (st', m')) :
    m'.WF ∧
      m'.cells id = m.cells id ∧
      st'.scratch = st.scratch ∧
      (st.keyCache = none → ∀ kc : KeyCacheState,
        st'.keyCache = some kc →
          ∃ p : Ptr, keyCacheAllocPtr A m elemSize = some p ∧
            p.prov.id ≠ id) := by
  unfold FusedRememberKeyDenotes at h
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate] at h
    cases h
    refine ⟨hwf, rfl, rfl, ?_⟩
    intro hnone kc hsome
    rw [hnone] at hsome
    cases hsome
  · rw [if_neg hgate] at h
    cases hkcDen : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hkcDen] at h
        cases h
        refine ⟨hwf, rfl, rfl, ?_⟩
        intro hnone kc hsome
        rw [hnone] at hsome
        cases hsome
    | some triple =>
        obtain ⟨kc, st1, m1⟩ := triple
        simp only [hkcDen] at h
        have hfr := FusedKeyCacheDenotes_frame hA hwf hcell hkcDen
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked] at h
          cases h
          exact ⟨hfr.1, hfr.2.1, hfr.2.2.1,
            fun hnone _ _ => hfr.2.2.2.2 hnone⟩
        · rw [if_neg hblocked] at h
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind] at h
              cases h
              exact ⟨hfr.1, hfr.2.1, hfr.2.2.1,
                fun hnone _ _ => hfr.2.2.2.2 hnone⟩
          | some slot =>
              simp only [hfind] at h
              cases h
              refine ⟨hfr.1, hfr.2.1, ?_, ?_⟩
              · simp [fusedRememberInsertState, FusedSetKeyCache, hfr.2.2.1]
              · intro hnone _ _
                exact hfr.2.2.2.2 hnone

/-- `rememberKey` preserves the protected-cell frame, including the lazily
allocated key-cache pointer (`parserRememberKeyInv`). -/
theorem parserRememberKeyInv_preserves_frame {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {s : ParserState}
    (hframe : M1ParserFrame id s) (bytes : List UInt8) (len : Nat)
    (obj : ObjId) :
    M1ParserFrame id (parserRememberKeyInv A s bytes len obj) := by
  unfold parserRememberKeyInv
  dsimp only
  cases hpair : FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
      bytes len obj with
  | mk bOut mOut =>
      have hfr := FusedRememberKeyDenotes_frame (A := A) (m := s.mem)
        (m' := mOut) (st := s.snk.base) (st' := bOut)
        (elemSize := s.snk.cacheElemSize) (bytes := bytes) (len := len)
        (obj := obj) (id := id) hA hframe.wf hframe.protected.cells hpair
      refine ⟨?_, ?_⟩
      · exact hfr.1
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hfr.2.1]
          exact hframe.protected.cells
        · intro p hp
          exact hframe.protected.stack p (by simpa using hp)
        · intro p hp
          dsimp only at hp
          by_cases hk : s.snk.base.keyCache = none
          · cases hkOut : bOut.keyCache with
            | none =>
                simp [hk, hkOut] at hp
                exact hframe.protected.cache p hp
            | some kc =>
                simp only [hk, hkOut] at hp
                obtain ⟨q, hq, hqne⟩ := hfr.2.2.2 hk kc hkOut
                rw [hq] at hp
                injection hp with hqp
                rw [← hqp]
                exact hqne
          · simp [hk] at hp
            exact hframe.protected.cache p hp
        · intro p hp
          rw [hfr.2.2.1] at hp
          exact hframe.protected.scratch p hp

/-- `parserRememberKeyInv` as a ring/pointer `q` retaining `M1ProtectedCell`. -/
theorem parserRememberKeyInv_preserves_protected {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {s : ParserState}
    (hframe : M1ParserFrame id s) (bytes : List UInt8) (len : Nat)
    (obj : ObjId) :
    M1ProtectedCell id (parserRememberKeyInv A s bytes len obj).mem
      (parserRememberKeyInv A s bytes len obj).snk :=
  (parserRememberKeyInv_preserves_frame hA hframe bytes len obj).protected

/-! ## Scratch and code-buffer frames -/

theorem scratchEnsure_preserves_frame {A : AllocOp} (hA : A.Admissible)
    {id : AllocId} {m m' : Mem} {s s' : ScratchState} {len : Nat}
    {slot : Option Ptr}
    (hwf : m.WF) (hcell : m.cells id ≠ none)
    (hprot : ∀ p : Ptr, s.ptr = some p → p.prov.id ≠ id)
    (h : scratchEnsure A m s len = .ok slot s' m') :
    m'.WF ∧ (∀ p, s'.ptr = some p → p.prov.id ≠ id) ∧
      m'.cells id = m.cells id := by
  unfold scratchEnsure at h
  by_cases hfit : len ≤ s.residentCap
  · rw [if_pos hfit] at h
    cases h
    exact ⟨hwf, hprot, rfl⟩
  · rw [if_neg hfit] at h
    dsimp only at h
    cases hg : growCapAux (len + 1)
        (if s.cap = 0 then scratchInlineCap else s.cap) len with
    | none => simp [hg] at h
    | some nc =>
        simp only [hg] at h
        cases ha : A.alloc m nc with
        | none => simp [ha] at h
        | some pm =>
            cases pm with
            | mk q m1 =>
                simp only [ha] at h
                obtain ⟨hm1wf, _, _, _, _, hfresh, _, hother, _, _⟩ :=
                  hA m nc q m1 hwf ha
                have hqne : q.prov.id ≠ id := by
                  intro hEq
                  apply hcell
                  rw [← hEq]
                  exact hfresh
                have hneid : id ≠ q.prov.id := fun hEq => hqne hEq.symm
                cases hs : s.ptr with
                | none =>
                    simp only [hs] at h
                    cases h
                    refine ⟨hm1wf, ?_, ?_⟩
                    · intro p hp
                      injection hp with hpq
                      rw [← hpq]
                      exact hqne
                    · exact hother id hneid
                | some old =>
                    simp only [hs] at h
                    cases h
                    refine ⟨rawFree_wf hm1wf old, ?_, ?_⟩
                    · intro p hp
                      injection hp with hpq
                      rw [← hpq]
                      exact hqne
                    · rw [rawFree_cells_other
                        (hne := fun hEq => hprot old hs hEq.symm)]
                      exact hother id hneid

/-! ## Deinit frame and WF preservation -/

theorem scratchDeinit_wf {m : Mem} (hwf : m.WF) (s : ScratchState) :
    (scratchDeinit m s).2.WF := by
  unfold scratchDeinit
  cases s.ptr with
  | none => simpa using hwf
  | some p => simpa using rawFree_wf hwf p

theorem scratchDeinit_cells_other {m : Mem} {s : ScratchState} {id : AllocId}
    (hid : ∀ p, s.ptr = some p → p.prov.id ≠ id) :
    (scratchDeinit m s).2.cells id = m.cells id := by
  unfold scratchDeinit
  cases hp : s.ptr with
  | none => rfl
  | some p =>
      simp only [hp]
      exact rawFree_cells_other (hne := (hid p hp).symm)

private theorem freeStackMem_wf (st : FusedDomState) {m : Mem} (hwf : m.WF) :
    (freeStackMem st m).WF := by
  unfold freeStackMem
  by_cases hon : st.base.onHeap = true
  · rw [if_pos hon]
    cases hsp : st.stackPtr with
    | none => exact hwf
    | some p => exact rawFree_wf hwf p
  · rw [if_neg hon]
    exact hwf

private theorem freeStackMem_cells_other (st : FusedDomState) {m : Mem}
    {id : AllocId}
    (hid : ∀ p, st.stackPtr = some p → p.prov.id ≠ id) :
    (freeStackMem st m).cells id = m.cells id := by
  unfold freeStackMem
  by_cases hon : st.base.onHeap = true
  · rw [if_pos hon]
    cases hsp : st.stackPtr with
    | none => rfl
    | some p => exact rawFree_cells_other (hne := (hid p hsp).symm)
  · rw [if_neg hon]

private theorem freeCacheMem_wf (st : FusedDomState) {m : Mem} (hwf : m.WF) :
    (freeCacheMem st m).WF := by
  unfold freeCacheMem
  cases hk : st.base.keyCache with
  | none => exact hwf
  | some kc =>
      cases hcp : st.cachePtr with
      | none => exact hwf
      | some p => exact rawFree_wf hwf p

private theorem freeCacheMem_cells_other (st : FusedDomState) {m : Mem}
    {id : AllocId}
    (hid : ∀ p, st.cachePtr = some p → p.prov.id ≠ id) :
    (freeCacheMem st m).cells id = m.cells id := by
  unfold freeCacheMem
  cases hk : st.base.keyCache with
  | none => rfl
  | some kc =>
      cases hcp : st.cachePtr with
      | none => rfl
      | some p => exact rawFree_cells_other (hne := (hid p hcp).symm)

theorem FusedDeinitDenotes_wf {m : Mem} {st : FusedDomState} (hwf : m.WF) :
    (FusedDeinitDenotes m st).2.WF := by
  unfold FusedDeinitDenotes
  dsimp only
  have h1 : (freeStackMem st m).WF := freeStackMem_wf st hwf
  have h2 : (freeCacheMem st (freeStackMem st m)).WF := freeCacheMem_wf st h1
  exact scratchDeinit_wf h2 st.base.scratch

theorem FusedDeinitDenotes_preserves_protected {st : FusedDomState} {m : Mem}
    {id : AllocId} (hprot : M1ProtectedCell id m st) :
    (FusedDeinitDenotes m st).2.cells id = m.cells id := by
  unfold FusedDeinitDenotes
  dsimp only
  have h1 : (freeStackMem st m).cells id = m.cells id :=
    freeStackMem_cells_other st (hid := hprot.stack)
  have h2 : (freeCacheMem st (freeStackMem st m)).cells id =
      (freeStackMem st m).cells id :=
    freeCacheMem_cells_other st (hid := hprot.cache)
  have h3 : (scratchDeinit (freeCacheMem st (freeStackMem st m))
      st.base.scratch).2.cells id =
      (freeCacheMem st (freeStackMem st m)).cells id :=
    scratchDeinit_cells_other (hid := hprot.scratch)
  rw [h3, h2, h1]

theorem FusedDeinitDenotes_preserves_cell_content {st : FusedDomState} {m : Mem}
    {id : AllocId} (hprot : M1ProtectedCell id m st) :
    (FusedDeinitDenotes m st).2.cells id = m.cells id :=
  FusedDeinitDenotes_preserves_protected hprot

theorem FusedDeinitDenotes_preserves_cell_value {st : FusedDomState} {m : Mem}
    {id : AllocId} {c : Cell} (hcell : m.cells id = some c)
    (hprot : M1ProtectedCell id m st) :
    (FusedDeinitDenotes m st).2.cells id = some c :=
  (FusedDeinitDenotes_preserves_protected hprot).trans hcell

/-- Outcome-field readback survives the deferred deinit transition. -/
theorem FusedDeinitDenotes_outcomeField
    (m : Mem) (st : FusedDomState) (outDesc : PtrDesc) (fieldOff : Nat)
    {id : AllocId} (hid : id = outDesc.alloc)
    (hprot : M1ProtectedCell id m st) :
    (match (FusedDeinitDenotes m st).2.cells outDesc.alloc with
     | none => 0
     | some c => c.bytesNat (outDesc.offset + fieldOff) 8) =
    (match m.cells outDesc.alloc with
     | none => 0
     | some c => c.bytesNat (outDesc.offset + fieldOff) 8) := by
  have hcells : (FusedDeinitDenotes m st).2.cells outDesc.alloc =
      m.cells outDesc.alloc := by
    rw [← hid]
    exact FusedDeinitDenotes_preserves_protected hprot
  rw [hcells]

/-! ## `validUtf8Source` cell preservation -/

theorem validUtf8Source_preserves_cell {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem} {id : AllocId}
    (hA : A.Admissible) (hwf : m.WF) (hcell : m.cells id ≠ none) :
    (match validUtf8Source A E pbytes n m with
     | .ok _ m' _ => m'.cells id = m.cells id
     | .noMemory m' => m'.cells id = m.cells id
     | .overflow m' => m'.cells id = m.cells id) := by
  unfold validUtf8Source
  by_cases hshort : n ≤ 64
  · rw [if_pos hshort]
  · rw [if_neg hshort]
    by_cases hov : 2 ^ 64 ≤ validUtf8Total n
    · rw [if_pos hov]
    · rw [if_neg hov]
      by_cases hstack : validUtf8Total n ≤ 512
      · rw [if_pos hstack]
      · rw [if_neg hstack]
        cases ha : A.alloc m (validUtf8Total n) with
        | none =>
            simp [ha]
        | some pm =>
            cases pm with
            | mk p m1 =>
                simp only [ha]
                obtain ⟨hm1wf, _, _, _, _, hfresh, _, hother, _, _⟩ :=
                  hA m (validUtf8Total n) p m1 hwf ha
                have hpne : p.prov.id ≠ id := by
                  intro hEq
                  apply hcell
                  rw [← hEq]
                  exact hfresh
                have hneid : id ≠ p.prov.id := fun hEq => hpne hEq.symm
                have hm1 : m1.cells id = m.cells id := hother id hneid
                have hstage : (validUtf8StageHeap p pbytes n m1).cells id =
                    m1.cells id := by
                  unfold validUtf8StageHeap
                  cases hc : m1.cells p.prov.id with
                  | none => simp [hc]
                  | some c => simp [hc, Mem.setCell, hneid]
                rw [rawFree_cells_other (hne := hneid), hstage, hm1]

/-! ## String-effect frame interface and concrete realization -/

/-- Frame preservation of the `ParserStringEffects` operations. -/
structure ParserStringEffectsProtected {S : Singletons}
    (e : ParserStringEffects S) (id : AllocId) : Prop where
  newAscii_ok : ∀ {s s' : ParserState} {o : ObjId} {bytes : List UInt8},
    M1ParserFrame id s →
    e.newAscii s bytes = .ok (s', o) → M1ParserFrame id s'
  newUnicodeKnown_ok : ∀ {s s' : ParserState} {o : ObjId}
    {bytes : List UInt8} {nchars maxchar : Nat},
    M1ParserFrame id s →
    e.newUnicodeKnown s bytes nchars maxchar = .ok (s', o) →
      M1ParserFrame id s'
  newUnicodeFromCodes_ok : ∀ {s s' : ParserState} {o : ObjId}
    {codes : List Nat} {nchars maxchar : Nat},
    M1ParserFrame id s →
    e.newUnicodeFromCodes s codes nchars maxchar = .ok (s', o) →
      M1ParserFrame id s'
  pushBuilt : ∀ {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}, M1ParserFrame id s →
    e.pushBuilt s built = (s', r) → M1ParserFrame id s'
  pushCached : ∀ {s s' : ParserState} {obj : ObjId}
    {r : Except Fail Unit}, M1ParserFrame id s →
    e.pushCached s obj = (s', r) → M1ParserFrame id s'
  rememberKey : ∀ s bytes len obj, M1ParserFrame id s →
    M1ParserFrame id (e.rememberKey s bytes len obj)
  cacheLookup : ∀ s bytes len, M1ParserFrame id s →
    M1ParserFrame id (e.cacheLookup s bytes len).2
  cacheStore : ∀ s bytes len obj, M1ParserFrame id s →
    M1ParserFrame id (e.cacheStore s bytes len obj)

theorem chooseEffectCall_ok_exists
    {P : ParserState → ObjId → Prop} {s s' : ParserState} {o : ObjId}
    (h : chooseEffectCall P s = .ok (s', o)) : P s' o := by
  unfold chooseEffectCall at h
  by_cases hex : ∃ s' o, P s' o
  · rw [dif_pos hex] at h
    dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    rw [← hs, ← ho]
    exact hspec
  · rw [dif_neg hex] at h
    cases h

private theorem stringConstructor_frame {L : PyUnicodeLayout}
    {s s' : ParserState} {o : ObjId} {st : PyStr} {id : AllocId}
    (himg : ParserStringWriteImage L s s' o st)
    (hrecv : ParserStringReceiverFrame s s')
    (hframe : M1ParserFrame id s) :
    M1ParserFrame id s' := by
  obtain ⟨cell, hoNone, -, hwf', hother, -, -, -, -⟩ := himg
  have hne : id ≠ o := by
    intro hEq
    apply hframe.protected.cells
    rw [hEq]
    exact hoNone
  have hcell : s'.mem.cells id = s.mem.cells id := hother id hne
  rcases hrecv with ⟨hsp, hcp, -, hscr, -, -, -, -, -, -, -, -⟩
  refine ⟨hwf', M1ProtectedCell.of_cell_ptrs hframe.protected hcell ?_ ?_ ?_⟩
  · exact hsp
  · exact hcp
  · exact hscr

private theorem ParserNewAsciiStringOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId} {id : AllocId}
    (h : ParserNewAsciiStringOk S E s s' bytes o)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  rcases h with ⟨r, out, st, h1, h2, h3, h4, h5, h6, h7, h8, himg, h10,
    h11, h12, h13, h14, h15, h16, hrecv⟩
  exact stringConstructor_frame himg hrecv hframe

private theorem ParserNewUnicodeKnownOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId} {id : AllocId}
    (h : ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  rcases h with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, himg, h14, h15, h16, h17, h18, h19, h20, hrecv⟩
  exact stringConstructor_frame himg hrecv hframe

private theorem ParserNewUnicodeFromCodesOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId} {id : AllocId}
    (h : ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  rcases h with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19, h20,
    h21, h22, h23, hrecv⟩
  exact stringConstructor_frame himg hrecv hframe

theorem sourceStringEffects_protected {S : Singletons}
    {A : AllocOp} {E : Env} (hA : A.Admissible) {id : AllocId} :
    ParserStringEffectsProtected (sourceStringEffects S A E) id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' o bytes hframe h
    have h' : chooseEffectCall (fun s' o =>
        ParserNewAsciiStringOk S E s s' bytes o) s = .ok (s', o) := by
      simpa [sourceStringEffects] using h
    have hok := chooseEffectCall_ok_exists h'
    exact ParserNewAsciiStringOk_frame hok hframe
  · intro s s' o bytes nchars maxchar hframe h
    have h' : chooseEffectCall (fun s' o =>
        ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o) s =
        .ok (s', o) := by
      simpa [sourceStringEffects] using h
    have hok := chooseEffectCall_ok_exists h'
    exact ParserNewUnicodeKnownOk_frame hok hframe
  · intro s s' o codes nchars maxchar hframe h
    have h' : chooseEffectCall (fun s' o =>
        ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o) s =
        .ok (s', o) := by
      simpa [sourceStringEffects] using h
    have hok := chooseEffectCall_ok_exists h'
    exact ParserNewUnicodeFromCodesOk_frame hok hframe
  · intro s s' built r hframe h
    dsimp only [sourceStringEffects] at h
    unfold sinkPushBuiltCall at h
    cases hden : FusedPushBuiltDenotes A E s.mem s.snk built with
    | ok st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushBuiltDenotes_preserves_frame_ok hA
          (hframe : M1Frame id s.mem s.snk) hden
    | error e st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushBuiltDenotes_preserves_frame_error
          (hframe : M1Frame id s.mem s.snk) hden
  · intro s s' obj r hframe h
    dsimp only [sourceStringEffects] at h
    unfold sinkPushCachedCall at h
    cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
    | ok st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushCachedDenotes_preserves_frame_ok hA
          (hframe : M1Frame id s.mem s.snk) hden
    | error e st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushCachedDenotes_preserves_frame_error
          (hframe : M1Frame id s.mem s.snk) hden
  · intro s bytes len obj hframe
    dsimp only [sourceStringEffects]
    exact parserRememberKeyInv_preserves_frame hA hframe bytes len obj
  · intro s bytes len hframe
    dsimp only [sourceStringEffects]
    unfold keyCacheLookupInv
    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
  · intro s bytes len obj hframe
    dsimp only [sourceStringEffects]
    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl

/-! ## String source model frame preservation -/

private abbrev FastEscapedProtected (id : AllocId) (r : FastEscapedResult) : Prop :=
  match r with
  | .accepted s => M1ParserFrame id s
  | .declined s => M1ParserFrame id s
  | .failed s _ => M1ParserFrame id s

abbrev ParserStringScanProtected (id : AllocId)
    (r : ParserStringScan) : Prop :=
  match r with
  | .done s _ _ _ => M1ParserFrame id s
  | .accepted s => M1ParserFrame id s
  | .error s _ => M1ParserFrame id s

abbrev ScanOutcomeProtected (id : AllocId) (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok s => M1ParserFrame id s
  | .error s _ => M1ParserFrame id s
  | .outOfFuel s => M1ParserFrame id s

private theorem fastEscapedAux_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      M1ParserFrame id s →
      FastEscapedProtected id
        (fastEscapedAux effects q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh hframe
      simp only [fastEscapedAux]
      exact hframe
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh hframe
      simp only [fastEscapedAux]
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge]
        exact hframe
      · simp only [if_neg hge]
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc]
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc]
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb]
                      exact heff.pushBuilt hframe hpb
                  | ok u =>
                      cases u
                      simp only [hpb]
                      exact M1ParserFrame.of_state
                        (heff.pushBuilt hframe hpb) rfl rfl rfl rfl
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc]
              have h1 := heff.newUnicodeFromCodes_ok hframe hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb]
                      exact heff.pushBuilt h1 hpb
                  | ok u =>
                      cases u
                      simp only [hpb]
                      exact M1ParserFrame.of_state
                        (heff.pushBuilt h1 hpb) rfl rfl rfl rfl
        · simp only [if_neg hc]
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl]
            exact hframe
          · simp only [if_neg hctrl]
            by_cases hne : parserDocByte s i ≠ 0x5C
            · simp only [if_pos hne]
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii]
                by_cases ho : o ≥ 64
                · simp only [if_pos ho]
                  exact hframe
                · simp only [if_neg ho]
                  exact ih s (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh hframe
              · simp only [if_neg hascii]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu]
                    exact hframe
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact hframe
                    · simp only [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        exact hframe
                      · simp only [if_neg ho]
                        exact ih s (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true hframe
            · simp only [if_neg hne]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1]
                exact hframe
              · simp only [if_neg hi1]
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue]
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4]
                    exact hframe
                  · simp only [if_neg h4]
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx]
                        exact hframe
                    | some hi =>
                        simp only [hhx]
                        try dsimp only
                        change FastEscapedProtected id
                          (match
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                           | none => .declined s
                           | some (cp, next) =>
                               if IsNoncharacter cp then .declined s
                               else if o ≥ 64 then .declined s
                               else
                                 fastEscapedAux effects q fuel s next (o + 1)
                                   (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                   (codes ++ [cp]) rawHigh)
                        cases hres_val :
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                        | none =>
                            simp only [hres_val]
                            exact hframe
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres_val]
                            by_cases hnc : IsNoncharacter cp = true
                            · simp only [if_pos hnc]
                              exact hframe
                            · simp only [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · simp only [if_pos ho]
                                exact hframe
                              · simp only [if_neg ho]
                                exact ih s next (o + 1)
                                  (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                  (codes ++ [cp]) rawHigh hframe
                · simp only [if_neg hue]
                  try dsimp only
                  generalize hcp_def :
                      (if parserDocByte s (i + 1) = 0x22 then some 0x22
                       else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                       else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                       else if parserDocByte s (i + 1) = 0x62 then some 0x08
                       else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                       else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                       else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                       else if parserDocByte s (i + 1) = 0x74 then some 0x09
                       else none) = cpOpt
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val]
                      exact hframe
                  | some cp =>
                      simp only [hcp_val]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        exact hframe
                      · simp only [if_neg ho]
                        exact ih s (i + 1 + 1) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh hframe

private theorem fastEscapedSource_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (q : Nat) (hframe : M1ParserFrame id s) :
    FastEscapedProtected id (fastEscapedSource effects s q) := by
  unfold fastEscapedSource
  exact fastEscapedAux_protected heff q (s.n + 1) s (q + 1) 0 0 [] false hframe

private theorem parserTailScan_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      M1ParserFrame id s →
      ParserStringScanProtected id
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hframe
      simp only [parserTailScan]
      exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
  | succ fuel ih =>
      intro s j special high hframe
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
        exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
      · simp only [if_neg hge]
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq]
          exact hframe
        · simp only [if_neg hq]
          by_cases hb : parserDocByte s j = 0x5C
          · simp only [if_pos hb]
            have hfs := fastEscapedSource_protected heff s q hframe
            cases hf : fastEscapedSource effects s q with
            | accepted s' =>
                simp only [hf] at hfs ⊢
                exact hfs
            | failed s' e =>
                simp only [hf] at hfs ⊢
                exact hfs
            | declined n =>
                simp only [hf] at hfs ⊢
                exact ih s (j + 2) true high hframe
          · simp only [if_neg hb]
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20))
              (high || decide (0x80 ≤ (parserDocByte s j).toNat)) hframe

private theorem parserBlockScan_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      M1ParserFrame id s →
      ParserStringScanProtected id
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hframe
      simp only [parserBlockScan]
      exact parserTailScan_protected heff q (s.n + 1) s i special hvHigh hframe
  | succ fuel ih =>
      intro s i special hvHigh hframe
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            simp only [hfs]
            exact ih s (i + 32) special hvHigh' hframe
        | some k =>
            simp only [hfs]
            by_cases hq : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hq]
              exact hframe
            · simp only [if_neg hq]
              by_cases hb : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hb]
                have hfsp := fastEscapedSource_protected heff s q hframe
                cases hf : fastEscapedSource effects s q with
                | accepted s' =>
                    simp only [hf] at hfsp ⊢
                    exact hfsp
                | failed s' e =>
                    simp only [hf] at hfsp ⊢
                    exact hfsp
                | declined n =>
                    simp only [hf] at hfsp ⊢
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close => exact hframe
                    | none =>
                        exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
              · simp only [if_neg hb]
                cases hclose : ModelFused.findClose s.doc q with
                | some close => exact hframe
                | none =>
                    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
      · simp only [if_neg hfit]
        exact parserTailScan_protected heff q (s.n + 1) s i special hvHigh hframe

theorem parserStringScanSource_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (q : Nat) (hframe : M1ParserFrame id s) :
    ParserStringScanProtected id (parserStringScanSource effects s q) := by
  unfold parserStringScanSource
  exact parserBlockScan_protected heff q (s.n + 1) s (q + 1) false false hframe

theorem FusedFindKeyDenotes_scratch (st : FusedBuilderState)
    (bytes : List UInt8) (len : Nat) :
    (FusedFindKeyDenotes st bytes len).2.scratch = st.scratch := by
  unfold FusedFindKeyDenotes
  by_cases hg : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hg]
  · rw [if_neg hg]
    cases hk : st.keyCache with
    | none => rfl
    | some kc =>
        dsimp only
        by_cases hd : kc.disabled = true
        · simp only [if_pos hd]
        · simp only [if_neg hd, FusedSetKeyCache]

private theorem parseStringHighSource_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (bodyStart close : Nat) (cacheKeys : Bool)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseStringHighSource effects s bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      exact hframe
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          exact hframe
      | none =>
          dsimp only
          have hframe1 : M1ParserFrame id { s with sawHigh := true } :=
            M1ParserFrame.of_state hframe rfl rfl rfl rfl
          cases hnew : effects.newUnicodeKnown { s with sawHigh := true }
              (parserBodyBytes { s with sawHigh := true } bodyStart close)
              cs.length (parserMaxCodePoint cs) with
          | error f =>
              dsimp only
              cases hpb : effects.pushBuilt { s with sawHigh := true } (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      exact heff.pushBuilt hframe1 hpb
                  | ok u =>
                      cases u
                      dsimp only
                      exact heff.pushBuilt hframe1 hpb
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              have h1 := heff.newUnicodeKnown_ok hframe1 hnew
              dsimp only
              cases hpb : effects.pushBuilt s2 (.ok obj) with
              | mk s3 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      exact heff.pushBuilt h1 hpb
                  | ok u =>
                      cases u
                      dsimp only
                      by_cases hck : cacheKeys = true
                      · simp only [if_pos hck]
                        by_cases hgate :
                            (decide (close - bodyStart ≤ keyCacheMaxKey) &&
                              parserCacheUsable s3) = true
                        · simp only [if_pos hgate]
                          exact heff.rememberKey s3
                            (parserBodyBytes { s with sawHigh := true } bodyStart close)
                            (close - bodyStart) obj (heff.pushBuilt h1 hpb)
                        · simp only [if_neg hgate]
                          exact heff.pushBuilt h1 hpb
                      · simp only [if_neg hck]
                        exact heff.pushBuilt h1 hpb

private theorem stagedFinish_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (codes : List Nat) (o maxchar close : Nat)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (stagedFinish effects s codes o maxchar close) := by
  unfold stagedFinish
  dsimp only
  cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              exact heff.pushBuilt hframe hpb
          | ok u =>
              cases u
              dsimp only
              have hfr := heff.pushBuilt hframe hpb
              exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      have h1 := heff.newUnicodeFromCodes_ok hframe hnc
      dsimp only
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              exact heff.pushBuilt h1 hpb
          | ok u =>
              cases u
              dsimp only
              have hfr := heff.pushBuilt h1 hpb
              exact M1ParserFrame.of_state hfr rfl rfl rfl rfl

private theorem stagedDecodeAux_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      M1ParserFrame id s →
      ScanOutcomeProtected id
        (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
          rawHigh codes) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hframe
      simp only [stagedDecodeAux]
      exact hframe
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hframe
      simp only [stagedDecodeAux]
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        by_cases hrh : rawHigh = true
        · simp only [if_pos hrh]
          cases hnon : ModelFused.bodyNonchar
              ({ s with sawHigh := true } : ParserState).doc
              bodyStart close with
          | some k =>
              simp only [hnon]
              exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
          | none =>
              simp only [hnon]
              exact stagedFinish_protected heff { s with sawHigh := true }
                codes o maxchar close hframe
        · simp only [if_neg hrh]
          exact stagedFinish_protected heff s codes o maxchar close hframe
      · simp only [if_neg hge]
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · simp only [if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              exact ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat) rawHigh
                (codes ++ [(parserDocByte s i).toNat]) hframe
            · simp only [if_neg hascii]
              cases hu : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hu]
                  exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hu]
                  exact ih s (i + k) (o + 1) (Nat.max maxchar cp) true
                    (codes ++ [cp]) hframe
          · simp only [if_neg hbs]
            try dsimp only
            by_cases hi1 : i + 1 ≥ s.n
            · simp only [if_pos hi1]
              exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
            · simp only [if_neg hi1]
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    simp only [hesc]
                    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    simp only [hesc]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
                    · simp only [if_neg hnc]
                      exact ih s next (o + 1) (Nat.max maxchar cp) rawHigh
                        (codes ++ [cp]) hframe
              · simp only [if_neg hue]
                try dsimp only
                generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt
                cases hcp_val : cpOpt with
                | none =>
                    simp only [hcp_val]
                    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
                | some cp =>
                    simp only [hcp_val]
                    exact ih s (i + 1 + 1) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hframe

private theorem parseEscapedStagedSource_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (hA : effects.A.Admissible)
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (q bodyStart close : Nat)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseEscapedStagedSource effects s q bodyStart close) := by
  unfold parseEscapedStagedSource
  dsimp only
  by_cases hsmall : close - bodyStart + 1 ≤ 64
  · simp only [if_pos hsmall]
    exact stagedDecodeAux_protected heff q bodyStart close (s.n + 1) s
      bodyStart 0 0 false [] hframe
  · simp only [if_neg hsmall]
    cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len' scratch' mem' =>
        dsimp only
        obtain ⟨hlen, hEnsure, halign⟩ := codeBufSource_ok_cases hcb
        have hsc := scratchEnsure_preserves_frame hA hframe.wf
          hframe.protected.cells hframe.protected.scratch hEnsure
        let s1 : ParserState :=
          { s with
              mem := mem',
              snk := { s.snk with
                base := { s.snk.base with scratch := scratch' } } }
        have hframe1 : M1ParserFrame id s1 := by
          unfold M1ParserFrame M1Frame M1ProtectedCell
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [s1]
            exact hsc.1
          · dsimp only [s1]
            rw [hsc.2.2]
            exact hframe.protected.cells
          · intro p hp
            dsimp only [s1] at hp
            exact hframe.protected.stack p hp
          · intro p hp
            dsimp only [s1] at hp
            exact hframe.protected.cache p hp
          · intro p hp
            exact hsc.2.1 p (by simpa only [s1] using hp)
        exact stagedDecodeAux_protected heff q bodyStart close (s.n + 1) s1
          bodyStart 0 0 false [] hframe1
    | fail mem' =>
        dsimp only
        have hm : mem' = s.mem := codeBufSource_fail_unchanged hcb
        refine M1ParserFrame.of_state hframe ?_ rfl rfl rfl
        exact hm
    | alignmentFault =>
        exact hframe
    | overflow =>
        exact hframe

private theorem parseStringPlainConstruct_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseStringPlainConstruct effects s cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainConstruct
  by_cases hhigh : high = true
  · simp only [if_pos hhigh]
    have hscan := parseStringHighSource_protected heff s bodyStart close
      cacheKeys hframe
    cases hs : parseStringHighSource effects s bodyStart close cacheKeys with
    | ok t =>
        simp only [hs] at hscan ⊢
        exact M1ParserFrame.of_state hscan rfl rfl rfl rfl
    | error t e =>
        simp only [hs] at hscan ⊢
        exact hscan
    | outOfFuel t =>
        simp only [hs] at hscan ⊢
        exact hscan
  · simp only [if_neg hhigh]
    cases hna : effects.newAscii s body with
    | error f =>
        dsimp only
        cases hpb : effects.pushBuilt s (.error f) with
        | mk s2 res =>
            cases res with
            | ok u =>
                cases u
                dsimp only
                have hfr := heff.pushBuilt hframe hpb
                exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
            | error f2 =>
                dsimp only
                exact heff.pushBuilt hframe hpb
    | ok pair =>
        obtain ⟨s1, obj⟩ := pair
        have h1 := heff.newAscii_ok hframe hna
        dsimp only
        cases hpb : effects.pushBuilt s1 (.ok obj) with
        | mk s2 res =>
            cases res with
            | error f2 =>
                dsimp only
                exact heff.pushBuilt h1 hpb
            | ok u =>
                cases u
                dsimp only
                by_cases hck : cacheKeys = true
                · simp only [if_pos hck]
                  by_cases hcache : cacheable = true
                  · simp only [if_pos hcache]
                    by_cases hlen : len ≤ keyCacheMaxLen
                    · simp only [if_pos hlen]
                      have hfr := heff.cacheStore
                        (effects.rememberKey s2 body len obj)
                        body len obj
                        (heff.rememberKey s2 body len obj
                          (heff.pushBuilt h1 hpb))
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
                    · simp only [if_neg hlen]
                      have hfr := heff.rememberKey s2 body len obj
                        (heff.pushBuilt h1 hpb)
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
                  · simp only [if_neg hcache]
                    by_cases hlen : len ≤ keyCacheMaxLen
                    · simp only [if_pos hlen]
                      have hfr := heff.cacheStore s2 body len obj
                        (heff.pushBuilt h1 hpb)
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
                    · simp only [if_neg hlen]
                      have hfr := heff.pushBuilt h1 hpb
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
                · simp only [if_neg hck]
                  have hfr := heff.pushBuilt h1 hpb
                  exact M1ParserFrame.of_state hfr rfl rfl rfl rfl

private theorem parseStringPlainAfterFind_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s1 : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hframe : M1ParserFrame id s1) :
    ScanOutcomeProtected id
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    cases hkl : effects.cacheLookup s1 body len with
    | mk opt s2 =>
        have h2 : M1ParserFrame id s2 := by
          have h := heff.cacheLookup s1 body len hframe
          rw [hkl] at h
          exact h
        try dsimp only
        cases opt with
        | none =>
            try dsimp only
            exact parseStringPlainConstruct_protected heff s2 cacheable
              cacheKeys high close bodyStart len body h2
        | some key =>
            try dsimp only
            cases hpc : effects.pushCached s2 key with
            | mk s3 res =>
                try dsimp only
                cases res with
                | error f =>
                    try dsimp only
                    exact heff.pushCached h2 hpc
                | ok u =>
                    cases u
                    try dsimp only
                    by_cases hcache : cacheable = true
                    · simp only [if_pos hcache]
                      have hfr := heff.rememberKey s3 body len key
                        (heff.pushCached h2 hpc)
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
                    · simp only [if_neg hcache]
                      have hfr := heff.pushCached h2 hpc
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
  · simp only [if_neg hgate]
    exact parseStringPlainConstruct_protected heff s1 cacheable cacheKeys
      high close bodyStart len body hframe

private theorem parseStringPlainSource_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (heff : ParserStringEffectsProtected effects id)
    (s0 : ParserState) (cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hframe : M1ParserFrame id s0) :
    ScanOutcomeProtected id
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body) := by
  unfold parseStringPlainSource
  dsimp only
  by_cases hck : cacheKeys = true
  · simp only [if_pos hck]
    by_cases husable :
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true
    · rw [if_pos husable]
      cases hfk : FusedFindKeyDenotes s0.snk.base body len with
      | mk opt bstate =>
          try dsimp only
          have hscr : bstate.scratch = s0.snk.base.scratch := by
            have h := FusedFindKeyDenotes_scratch s0.snk.base body len
            rw [hfk] at h
            exact h
          generalize hs1 :
              { s0 with snk := { s0.snk with base := bstate } } = s1
          have hframe1 : M1ParserFrame id s1 := by
            rw [← hs1]
            unfold M1ParserFrame M1Frame
            refine ⟨?_, M1ProtectedCell.of_ptrs hframe.protected rfl rfl ?_⟩
            · try dsimp only
              exact hframe.wf
            · try dsimp only
              exact hscr
          cases opt with
          | some key =>
              try dsimp only
              cases hpc : effects.pushCached s1 key with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      try dsimp only
                      exact heff.pushCached hframe1 hpc
                  | ok u =>
                      cases u
                      try dsimp only
                      have hfr := heff.pushCached hframe1 hpc
                      exact M1ParserFrame.of_state hfr rfl rfl rfl rfl
          | none =>
              try dsimp only
              exact parseStringPlainAfterFind_protected heff s1
                (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
                cacheKeys high close bodyStart len body hframe1
    · rw [if_neg husable]
      exact parseStringPlainAfterFind_protected heff s0
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
        cacheKeys high close bodyStart len body hframe
  · have hcond :
        ¬((if cacheKeys = true then
              decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
            else false) = true) := by
      simp [hck]
    rw [if_neg hcond]
    exact parseStringPlainAfterFind_protected heff s0
      (if cacheKeys = true then
        decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
      else false)
      cacheKeys high close bodyStart len body hframe

private theorem parseStringSource_protected {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId}
    (hA : effects.A.Admissible)
    (heff : ParserStringEffectsProtected effects id)
    (s : ParserState) (cacheKeys : Bool)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id (parseStringSource effects s cacheKeys) := by
  unfold parseStringSource
  dsimp only
  have hscan := parserStringScanSource_protected heff s s.i hframe
  cases hs : parserStringScanSource effects s s.i with
  | accepted s' =>
      simp only [hs] at hscan ⊢
      exact hscan
  | error s' e =>
      simp only [hs] at hscan ⊢
      exact hscan
  | done s0 close special high =>
      simp only [hs] at hscan ⊢
      by_cases hspec : ¬ special
      · rw [if_pos hspec]
        exact parseStringPlainSource_protected heff s0 cacheKeys high close
          (s.i + 1) (close - (s.i + 1))
          (parserBodyBytes s0 (s.i + 1) close) hscan
      · rw [if_neg hspec]
        exact parseEscapedStagedSource_protected hA heff s0 s.i (s.i + 1)
          close hscan

/-! ## Number source model frame preservation -/

theorem sinkPushBuiltCall_protected {A : AllocOp} {E : Env}
    {id : AllocId} (hA : A.Admissible) {s s' : ParserState}
    {built : Except Fail ObjId} {r : Except Fail Unit}
    (hframe : M1ParserFrame id s)
    (h : sinkPushBuiltCall A E s built = (s', r)) :
    M1ParserFrame id s' := by
  unfold sinkPushBuiltCall at h
  cases hden : FusedPushBuiltDenotes A E s.mem s.snk built with
  | ok st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      exact FusedPushBuiltDenotes_preserves_frame_ok hA
        (hframe : M1Frame id s.mem s.snk) hden
  | error e st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      exact FusedPushBuiltDenotes_preserves_frame_error
        (hframe : M1Frame id s.mem s.snk) hden

private theorem sourceNumberEffects_push_protected {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} (hA : A.Admissible)
    {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}
    (hframe : M1ParserFrame id s)
    (h : (sourceNumberEffects S A E).pushBuilt s built = (s', r)) :
    M1ParserFrame id s' := by
  dsimp only [sourceNumberEffects] at h
  exact sinkPushBuiltCall_protected hA hframe h

private theorem parserNumberPushBuiltOutcome_protected {S : Singletons}
    {effects : ParserNumberEffects S} {id : AllocId}
    (hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1ParserFrame id s →
      effects.pushBuilt s built = (s', r) → M1ParserFrame id s')
    {s : ParserState} (hframe : M1ParserFrame id s)
    (built : Except Fail ObjId) :
    ScanOutcomeProtected id
      (parserNumberPushBuiltOutcome effects s built) := by
  unfold parserNumberPushBuiltOutcome
  cases hpb : effects.pushBuilt s built with
  | mk s' res =>
      have hfr := hpush hframe hpb
      cases res with
      | ok u =>
          cases u
          exact hfr
      | error err =>
          exact hfr

theorem domNewCallFrame_frame {s s' : ParserState} {id : AllocId}
    (hcall : DomNewCallFrame s s' s'.snk.base.refs.inv)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  refine ⟨?_, M1ProtectedCell.of_cell_ptrs hframe.protected ?_
    hcall.stackPtr_eq hcall.cachePtr_eq hcall.scratch_eq⟩
  · rw [hcall.mem_eq]
    exact hframe.wf
  · rw [hcall.mem_eq]

theorem ParserNewSignedOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int} {id : AllocId}
    (h : ParserNewSignedOk S E s s' o v)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  unfold ParserNewSignedOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_frame hcall hframe

theorem ParserNewUnsignedOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat} {id : AllocId}
    (h : ParserNewUnsignedOk S E s s' o v)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  unfold ParserNewUnsignedOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_frame hcall hframe

theorem ParserNewFloatOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64} {id : AllocId}
    (h : ParserNewFloatOk S E s s' o bits)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  unfold ParserNewFloatOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_frame hcall hframe

theorem ParserNewBigIntOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId} {id : AllocId}
    (h : ParserNewBigIntOk S E s s' bytes o)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  unfold ParserNewBigIntOk at h
  rcases h with ⟨_, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_frame hcall hframe

theorem ParserNewFloatLexemeOk_frame {S : Singletons} {E : Env}
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId} {id : AllocId}
    (h : ParserNewFloatLexemeOk S E s s' bytes o)
    (hframe : M1ParserFrame id s) : M1ParserFrame id s' := by
  unfold ParserNewFloatLexemeOk at h
  rcases h with ⟨_, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_frame hcall hframe

private theorem chooseSuccess_protected {P : ParserState → ObjId → Prop}
    {s' : ParserState} {o : ObjId} {id : AllocId}
    (hP : ∀ {s' o}, P s' o → M1ParserFrame id s')
    (h : (if hex : ∃ p : ParserState × ObjId, P p.1 p.2 then
            let p := Classical.choose hex
            (Except.ok (p.1, p.2) : Except Fail (ParserState × ObjId))
          else
            (Except.error Fail.pyError : Except Fail (ParserState × ObjId))) =
          .ok (s', o)) :
    M1ParserFrame id s' := by
  by_cases hex : ∃ p : ParserState × ObjId, P p.1 p.2
  · rw [dif_pos hex] at h
    dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    have hspec' : P s' o := by
      rw [← hs, ← ho]
      exact hspec
    exact hP hspec'
  · rw [dif_neg hex] at h
    cases h

private theorem selectNewSigned_preserves_frame {S : Singletons} {E : Env}
    {id : AllocId} {s s' : ParserState} {o : ObjId} {v : Int}
    (hframe : M1ParserFrame id s)
    (h : selectNewSigned S E s v = .ok (s', o)) :
    M1ParserFrame id s' := by
  unfold selectNewSigned at h
  exact chooseSuccess_protected
    (P := fun s' o => ParserNewSignedOk S E s s' o v)
    (fun hrel => ParserNewSignedOk_frame hrel hframe) h

private theorem selectNewUnsigned_preserves_frame {S : Singletons} {E : Env}
    {id : AllocId} {s s' : ParserState} {o : ObjId} {v : Nat}
    (hframe : M1ParserFrame id s)
    (h : selectNewUnsigned S E s v = .ok (s', o)) :
    M1ParserFrame id s' := by
  unfold selectNewUnsigned at h
  exact chooseSuccess_protected
    (P := fun s' o => ParserNewUnsignedOk S E s s' o v)
    (fun hrel => ParserNewUnsignedOk_frame hrel hframe) h

private theorem selectNewFloat_preserves_frame {S : Singletons} {E : Env}
    {id : AllocId} {s s' : ParserState} {o : ObjId} {bits : UInt64}
    (hframe : M1ParserFrame id s)
    (h : selectNewFloat S E s bits = .ok (s', o)) :
    M1ParserFrame id s' := by
  unfold selectNewFloat at h
  exact chooseSuccess_protected
    (P := fun s' o => ParserNewFloatOk S E s s' o bits)
    (fun hrel => ParserNewFloatOk_frame hrel hframe) h

private theorem selectNewBigInt_preserves_frame {S : Singletons} {E : Env}
    {id : AllocId} {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (hframe : M1ParserFrame id s)
    (h : selectNewBigInt S E s bytes = .ok (s', o)) :
    M1ParserFrame id s' := by
  unfold selectNewBigInt at h
  exact chooseSuccess_protected
    (P := fun s' o => ParserNewBigIntOk S E s s' bytes o)
    (fun hrel => ParserNewBigIntOk_frame hrel hframe) h

private theorem selectNewFloatLexeme_preserves_frame {S : Singletons}
    {E : Env} {id : AllocId} {s s' : ParserState} {o : ObjId}
    {bytes : List UInt8}
    (hframe : M1ParserFrame id s)
    (h : selectNewFloatLexeme S E s bytes = .ok (s', o)) :
    M1ParserFrame id s' := by
  unfold selectNewFloatLexeme at h
  exact chooseSuccess_protected
    (P := fun s' o => ParserNewFloatLexemeOk S E s s' bytes o)
    (fun hrel => ParserNewFloatLexemeOk_frame hrel hframe) h

private theorem numberFinish_signed_protected {S : Singletons} {A : AllocOp}
    {E : Env} {id : AllocId} (hA : A.Admissible) {s : ParserState}
    {stop : Nat} {v : Int} (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewSigned S E { s with i := stop } v)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1ParserFrame id s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1ParserFrame id s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_protected (S := S) (A := A) (E := E)
      (id := id) hA hf h
  have hframeS : M1ParserFrame id { s with i := stop } :=
    M1ParserFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewSigned S E { s with i := stop } v with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewSigned_preserves_frame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush h2 (.ok obj)

private theorem numberFinish_unsigned_protected {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} (hA : A.Admissible)
    {s : ParserState} {stop : Nat} {v : Nat}
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewUnsigned S E { s with i := stop } v)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1ParserFrame id s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1ParserFrame id s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_protected (S := S) (A := A) (E := E)
      (id := id) hA hf h
  have hframeS : M1ParserFrame id { s with i := stop } :=
    M1ParserFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewUnsigned S E { s with i := stop } v with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewUnsigned_preserves_frame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush h2 (.ok obj)

private theorem numberFinish_float_protected {S : Singletons} {A : AllocOp}
    {E : Env} {id : AllocId} (hA : A.Admissible) {s : ParserState}
    {stop : Nat} {bits : UInt64} (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewFloat S E { s with i := stop } bits)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1ParserFrame id s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1ParserFrame id s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_protected (S := S) (A := A) (E := E)
      (id := id) hA hf h
  have hframeS : M1ParserFrame id { s with i := stop } :=
    M1ParserFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewFloat S E { s with i := stop } bits with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewFloat_preserves_frame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush h2 (.ok obj)

private theorem numberFinish_bigint_protected {S : Singletons} {A : AllocOp}
    {E : Env} {id : AllocId} (hA : A.Admissible) {s : ParserState}
    {stop : Nat} {bytes : List UInt8} (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewBigInt S E { s with i := stop } bytes)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1ParserFrame id s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1ParserFrame id s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_protected (S := S) (A := A) (E := E)
      (id := id) hA hf h
  have hframeS : M1ParserFrame id { s with i := stop } :=
    M1ParserFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewBigInt S E { s with i := stop } bytes with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewBigInt_preserves_frame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush h2 (.ok obj)

private theorem numberFinish_floatLexeme_protected {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} (hA : A.Admissible)
    {s : ParserState} {stop : Nat} {bytes : List UInt8}
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop }
        (selectNewFloatLexeme S E { s with i := stop } bytes)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1ParserFrame id s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1ParserFrame id s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_protected (S := S) (A := A) (E := E)
      (id := id) hA hf h
  have hframeS : M1ParserFrame id { s with i := stop } :=
    M1ParserFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewFloatLexeme S E { s with i := stop } bytes with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewFloatLexeme_preserves_frame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_protected hpush h2 (.ok obj)

private theorem parseNumberSource_protected {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} (hA : A.Admissible)
    (s : ParserState) (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseNumberSource (sourceNumberEffects S A E) s) := by
  unfold parseNumberSource
  dsimp only
  simp only [sourceNumberEffects]
  generalize hfnr : fastNumberAtSource s.doc s.n s.i = fnr
  cases hkind : fnr.kind with
  | integer =>
      dsimp only
      simpa only [sourceNumberEffects] using
        (numberFinish_signed_protected (stop := fnr.end)
          (v := fnr.ival) hA hframe)
  | floating =>
      dsimp only
      simpa only [sourceNumberEffects] using
        (numberFinish_float_protected (stop := fnr.end)
          (bits := Float.toBits fnr.fval) hA hframe)
  | none =>
      dsimp only
      cases hgen : parseNumberGeneralSource s.doc s.n s.i with
      | refused reason off =>
          dsimp only
          exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
      | signed stop v =>
          dsimp only
          simpa only [sourceNumberEffects] using
            (numberFinish_signed_protected (stop := stop) (v := v)
              hA hframe)
      | unsigned stop v =>
          dsimp only
          simpa only [sourceNumberEffects] using
            (numberFinish_unsigned_protected (stop := stop) (v := v)
              hA hframe)
      | float stop f =>
          dsimp only
          simpa only [sourceNumberEffects] using
            (numberFinish_float_protected (stop := stop)
              (bits := Float.toBits f) hA hframe)
      | bigint stop lex =>
          dsimp only
          simpa only [sourceNumberEffects] using
            (numberFinish_bigint_protected (stop := stop) (bytes := lex)
              hA hframe)
      | floatLexeme stop lex =>
          dsimp only
          simpa only [sourceNumberEffects] using
            (numberFinish_floatLexeme_protected (stop := stop)
              (bytes := lex) hA hframe)

/-! ## Literal source model frame preservation -/

private abbrev ParseMethodFrame (id : AllocId) (r : ParseMethodOutcome) : Prop :=
  match r with
  | .ok _ st m _ => M1Frame id m st
  | .refused _ st m _ => M1Frame id m st
  | .noMemory _ st m _ => M1Frame id m st
  | .outOfFuel _ st m _ => M1Frame id m st

private theorem adaptParseMethodOutcome_protected {id : AllocId}
    {s : ParserState} {r : ParseMethodOutcome}
    (h : ParseMethodFrame id r) :
    ScanOutcomeProtected id (adaptParseMethodOutcome s r) := by
  cases r with
  | ok cursor st m refusal =>
      exact M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h rfl rfl
  | refused cursor st m refusal =>
      exact M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h rfl rfl
  | noMemory cursor st m refusal =>
      exact M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h rfl rfl
  | outOfFuel cursor st m refusal =>
      exact M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h rfl rfl

private theorem parseLiteralAdapter_protected {A : AllocOp}
    (hA : A.Admissible) {id : AllocId}
    (objTrue objFalse objNull : ObjId) (s : ParserState)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseLiteralAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralAdapter
  apply adaptParseMethodOutcome_protected
  unfold parseLiteralSource
  cases hlit : literalAtSource s.doc s.i objTrue objFalse objNull with
  | badLiteral off =>
      simp only [hlit]
      exact hframe.to_frame
  | ok after obj =>
      simp only [hlit]
      cases hpush : FusedPushCachedDenotes A s.mem s.snk obj with
      | ok st' m' =>
          simp only [hpush]
          exact FusedPushCachedDenotes_preserves_frame_ok hA
            hframe.to_frame hpush
      | error e st' m' =>
          simp only [hpush]
          exact FusedPushCachedDenotes_preserves_frame_error
            hframe.to_frame hpush

theorem literalRunPush_preserves_frame {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {m : Mem} {st : FusedDomState}
    {obj : ObjId} (hframe : M1Frame id m st) :
    match literalRunPush A m st obj with
    | .ok st' m' => M1Frame id m' st'
    | .error _ st' m' => M1Frame id m' st' := by
  unfold literalRunPush
  by_cases heq : st.base.refs.stack.length = st.base.stackCap
  · rw [if_pos heq]
    cases hres : FusedReserveDenotes A m st
        (st.base.refs.stack.length + 1) with
    | fail mf =>
        have hmf : mf = m := FusedEnsureDenotes_fail_eq
          (by simpa [FusedReserveDenotes] using hres)
        simp only [hres, hmf]
        exact hframe
    | ok es me =>
        simp only [hres]
        have heframe := FusedEnsureDenotes_preserves_frame hA hframe
          (by simpa [FusedReserveDenotes] using hres)
        have hcell := writeStackSlotMem_cells_other
          (retainPushStackState es obj) me es.base.refs.stack.length
          (id := id) (fun p hp => by
            rw [retainPushStackState_stackPtr] at hp
            exact (heframe.prot.stack p hp).symm)
        have hprot' := M1ProtectedCell.of_cell_ptrs heframe.prot hcell
          (retainPushStackState_stackPtr es obj)
          (retainPushStackState_cachePtr es obj)
          (retainPushStackState_scratch es obj)
        exact ⟨writeStackSlotMem_wf (retainPushStackState es obj) me
          es.base.refs.stack.length heframe.wf, hprot'⟩
  · rw [if_neg heq]
    dsimp only
    have hcell := writeStackSlotMem_cells_other
      (retainPushStackState st obj) m st.base.refs.stack.length
      (id := id) (fun p hp => by
        rw [retainPushStackState_stackPtr] at hp
        exact (hframe.prot.stack p hp).symm)
    have hprot' := M1ProtectedCell.of_cell_ptrs hframe.prot hcell
      (retainPushStackState_stackPtr st obj)
      (retainPushStackState_cachePtr st obj)
      (retainPushStackState_scratch st obj)
    exact ⟨writeStackSlotMem_wf (retainPushStackState st obj) m
      st.base.refs.stack.length hframe.wf, hprot'⟩

private theorem parseLiteralRunAux_preserves_frame {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} (bs : Bytes)
    (objTrue objFalse objNull : ObjId) (orig : Nat) :
    ∀ (fuel i : Nat) (st : FusedDomState) (m : Mem)
      (refusal : ParserRefusal),
      M1Frame id m st →
      ParseMethodFrame id
        (parseLiteralRunAux A bs objTrue objFalse objNull orig fuel i st m
          refusal) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i st m refusal hframe
      simp only [parseLiteralRunAux]
      exact hframe
  | succ fuel ih =>
      intro i st m refusal hframe
      simp only [parseLiteralRunAux]
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off =>
          simp only [hlit]
          exact hframe
      | ok after obj =>
          simp only [hlit]
          have hpush := literalRunPush_preserves_frame hA hframe (obj := obj)
          cases hlp : literalRunPush A m st obj with
          | error e st' m' =>
              simp only [hlp] at hpush
              simp only [hlp]
              exact hpush
          | ok st' m' =>
              simp only [hlp] at hpush
              simp only [hlp]
              cases hnext : literalRunNext bs after with
              | cont k =>
                  simp only [hnext]
                  exact ih k st' m' refusal hpush
              | stop cursor =>
                  simp only [hnext]
                  exact hpush

private theorem parseLiteralRunAdapter_protected {A : AllocOp}
    (hA : A.Admissible) {id : AllocId}
    (objTrue objFalse objNull : ObjId) (s : ParserState)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseLiteralRunAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralRunAdapter
  apply adaptParseMethodOutcome_protected
  unfold parseLiteralRunSource
  exact parseLiteralRunAux_preserves_frame hA s.doc objTrue objFalse objNull
    s.i (s.doc.size + 1) s.i s.snk s.mem s.refusal hframe.to_frame

private theorem parseLiteralRunTotalAdapter_protected {A : AllocOp}
    (hA : A.Admissible) {id : AllocId}
    (objTrue objFalse objNull : ObjId) (s : ParserState)
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parseLiteralRunTotalAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralRunTotalAdapter
  by_cases hf : s.snk.base.frames = []
  · rw [if_pos hf]
    exact parseLiteralAdapter_protected hA objTrue objFalse objNull s hframe
  · rw [if_neg hf]
    exact parseLiteralRunAdapter_protected hA objTrue objFalse objNull s hframe

/-! ## DOM empty constructors, end adapters and operation frames -/

private theorem sourceEmptyListAdapter_protected {E : Env} {id : AllocId}
    (s : ParserState) (hframe : M1ParserFrame id s) :
    M1ParserFrame id (sourceEmptyListAdapter E s).1 := by
  unfold sourceEmptyListAdapter
  by_cases hok : ∃ p : ParserState × ObjId,
      NewEmptyListCall E s p.1 (.ok p.2)
  · rw [dif_pos hok]
    dsimp only
    exact domNewCallFrame_frame (Classical.choose_spec hok).1 hframe
  · rw [dif_neg hok]
    by_cases herr : ∃ p : ParserState × Fail,
        NewEmptyListCall E s p.1 (.error p.2)
    · rw [dif_pos herr]
      dsimp only
      exact domNewCallFrame_frame (Classical.choose_spec herr).1 hframe
    · rw [dif_neg herr]
      dsimp only
      exact M1ParserFrame.of_state hframe rfl rfl rfl rfl

private theorem sourceEmptyDictAdapter_protected {E : Env} {id : AllocId}
    (s : ParserState) (hframe : M1ParserFrame id s) :
    M1ParserFrame id (sourceEmptyDictAdapter E s).1 := by
  unfold sourceEmptyDictAdapter
  by_cases hok : ∃ p : ParserState × ObjId,
      NewEmptyDictCall E s p.1 (.ok p.2)
  · rw [dif_pos hok]
    dsimp only
    exact domNewCallFrame_frame (Classical.choose_spec hok).1 hframe
  · rw [dif_neg hok]
    by_cases herr : ∃ p : ParserState × Fail,
        NewEmptyDictCall E s p.1 (.error p.2)
    · rw [dif_pos herr]
      dsimp only
      exact domNewCallFrame_frame (Classical.choose_spec herr).1 hframe
    · rw [dif_neg herr]
      dsimp only
      exact M1ParserFrame.of_state hframe rfl rfl rfl rfl

abbrev EndResultFrame (id : AllocId) : FusedEndResult -> Prop
  | .ok st' m' => M1Frame id m' st'
  | .error _ st' m' => M1Frame id m' st'

private theorem FusedPush_to_end_preserves_frame {A : AllocOp} {E : Env}
    {m : Mem} {pre : FusedDomState} {id : AllocId}
    (hA : A.Admissible) (hpre : M1Frame id m pre) (val : Option ObjId) :
    EndResultFrame id (FusedEndResult.ofPush (FusedPushDenotes A E m pre val)) := by
  generalize hx : FusedPushDenotes A E m pre val = x
  cases x with
  | ok st' m' =>
      dsimp only [EndResultFrame, FusedEndResult.ofPush]
      exact FusedPushDenotes_preserves_frame_ok hA hpre hx
  | error e st' m' =>
      dsimp only [EndResultFrame, FusedEndResult.ofPush]
      exact FusedPushDenotes_preserves_frame_error hpre hx

private theorem FusedEndDenotes_preserves_frame {S : Singletons}
    {A : AllocOp} {E : Env} {m : Mem} {st : FusedDomState}
    {isObject : Bool} {out : FusedEndResult} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedEndDenotes S A E m st isObject out) :
    EndResultFrame id out := by
  cases h with
  | depthBad hf => exact hframe
  | frameMismatch rest f hf hne => exact hframe
  | oddObject rest f hf hmatch hisObj hfailed hodd =>
      exact ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
        (by simp [popLastFrame]) (by simp [popLastFrame])
        (by simp [popLastFrame])⟩
  | frameFailed rest f hf hmatch hfailed hready =>
      have hpre : M1Frame id m
          (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])⟩
      exact FusedPush_to_end_preserves_frame (E := E) hA hpre none
  | listOk rest f l t hf hobj hisObj hfailed hden =>
      have hpre : M1Frame id m
          (fusedBuildPre (popLastFrame st) t f.start) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])⟩
      exact FusedPush_to_end_preserves_frame (E := E) hA hpre (some l)
  | listFail rest f t hf hobj hisObj hfailed hden hready =>
      have hpre : M1Frame id m
          (fusedReleaseTruncate (fusedListFailNote st t) f.start
            (st.base.refs.stack.length - f.start)) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedReleaseTruncate, fusedListFailNote,
            FusedDomState.noteInvDom, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, fusedListFailNote,
            FusedDomState.noteInvDom, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, fusedListFailNote,
            FusedDomState.noteInvDom, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])⟩
      exact FusedPush_to_end_preserves_frame (E := E) hA hpre none
  | dictOk rest f d t outSlots hf hobj hisObj hfailed heven hden houtlen =>
      have hpre : M1Frame id m
          (fusedBuildPre (popLastFrame st) t f.start) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])⟩
      exact FusedPush_to_end_preserves_frame (E := E) hA hpre (some d)
  | dictFail rest f t outSlots hf hobj hisObj hfailed heven hden houtlen hready =>
      have hpre : M1Frame id m
          (fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start
            (st.base.refs.stack.length - f.start)) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedReleaseTruncate, fusedDictFailNote,
            fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, FusedDomState.noteInvDom,
            FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
            popLastFrame])
          (by simp [fusedReleaseTruncate, fusedDictFailNote,
            fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, FusedDomState.noteInvDom,
            FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
            popLastFrame])
          (by simp [fusedReleaseTruncate, fusedDictFailNote,
            fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, FusedDomState.noteInvDom,
            FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
            popLastFrame])⟩
      exact FusedPush_to_end_preserves_frame (E := E) hA hpre none

private theorem sourceEndAdapter_preserves_frame {S : Singletons}
    {A : AllocOp} {E : Env} {isObject : Bool} {id : AllocId}
    (hA : A.Admissible) {s : ParserState} (hframe : M1ParserFrame id s)
    (out : FusedEndResult) (h : sourceEndAdapter S A E isObject s = out) :
    EndResultFrame id out := by
  unfold sourceEndAdapter at h
  by_cases hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out
  · rw [dif_pos hsucc] at h
    rw [← h]
    exact FusedEndDenotes_preserves_frame hA hframe.to_frame
      (Classical.choose_spec hsucc).1
  · rw [dif_neg hsucc] at h
    by_cases hden : ∃ out : FusedEndResult,
        FusedEndDenotes S A E s.mem s.snk isObject out
    · rw [dif_pos hden] at h
      rw [← h]
      exact FusedEndDenotes_preserves_frame hA hframe.to_frame
        (Classical.choose_spec hden)
    · rw [dif_neg hden] at h
      rw [← h]
      exact hframe.to_frame

theorem applyEndResult_protected {id : AllocId} {s : ParserState}
    {out : FusedEndResult} (h : EndResultFrame id out) :
    ScanOutcomeProtected id (applyEndResult s out) := by
  cases out with
  | ok st' m' =>
      exact M1Frame.to_parser (s := { s with snk := st', mem := m' })
        h rfl rfl
  | error e st' m' =>
      exact M1Frame.to_parser (s := { s with snk := st', mem := m' })
        h rfl rfl

theorem parserFailSource_protected {id : AllocId} {s : ParserState}
    (hframe : M1ParserFrame id s) (reason offset : Nat) :
    M1ParserFrame id (parserFailSource s reason offset).1 :=
  M1ParserFrame.of_state hframe rfl rfl rfl rfl

theorem parserFailDepthSource_protected {id : AllocId}
    {s : ParserState} (hframe : M1ParserFrame id s) (offset : Nat) :
    M1ParserFrame id (parserFailDepthSource s offset).1 :=
  M1ParserFrame.of_state hframe rfl rfl rfl rfl

theorem returnErrorOutcome_protected {id : AllocId}
    {s : ParserState} (hframe : M1ParserFrame id s) (reason offset : Nat) :
    ScanOutcomeProtected id
      (returnErrorOutcome (parserFailSource s reason offset)) :=
  parserFailSource_protected hframe reason offset

theorem returnErrorDepthOutcome_protected {id : AllocId}
    {s : ParserState} (hframe : M1ParserFrame id s) (offset : Nat) :
    ScanOutcomeProtected id
      (returnErrorOutcome (parserFailDepthSource s offset)) :=
  parserFailDepthSource_protected hframe offset

theorem parserSkipWs_preserves_frame {id : AllocId}
    {s : ParserState} (hframe : M1ParserFrame id s) :
    M1ParserFrame id (parserSkipWs s) := by
  unfold parserSkipWs
  by_cases hi : s.i < s.n
  · rw [if_pos hi]
    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
  · rw [if_neg hi]
    exact hframe

theorem openState_preserves_frame {id : AllocId}
    {s : ParserState} (hframe : M1ParserFrame id s) :
    M1ParserFrame id (openState s) := by
  unfold openState
  exact parserSkipWs_preserves_frame
    (M1ParserFrame.of_state hframe rfl rfl rfl rfl)

theorem sinkBeginCall_preserves_frame {id : AllocId}
    {isObject : Bool} {s s' : ParserState} {res : Except Fail Unit}
    (hframe : M1ParserFrame id s)
    (h : sinkBeginCall isObject s = (s', res)) : M1ParserFrame id s' := by
  unfold sinkBeginCall at h
  cases hb : FusedBeginDenotes s.snk.base isObject with
  | error e =>
      simp only [hb] at h
      injection h with hs' _
      rw [← hs']
      exact hframe
  | ok b =>
      simp only [hb] at h
      injection h with hs' _
      rw [← hs']
      have hscr : b.scratch = s.snk.base.scratch := by
        unfold FusedBeginDenotes at hb
        by_cases hmax : s.snk.base.frames.length = maxFrames
        · simp [hmax] at hb
        · rw [if_neg hmax] at hb
          injection hb with hbeq
          rw [← hbeq]
      exact M1ParserFrame.of_state hframe rfl rfl rfl hscr

theorem tryFailCall_protected {id : AllocId}
    {call : ParserState → ParserState × Except Fail Unit}
    {k : ParserState → ScanOutcome ParserState} {s : ParserState}
    (hcall : ∀ {s' res}, call s = (s', res) → M1ParserFrame id s')
    (hk : ∀ {s1}, M1ParserFrame id s1 →
      ScanOutcomeProtected id (k s1)) :
    ScanOutcomeProtected id (tryFailCall call k s) := by
  unfold tryFailCall
  cases hc : call s with
  | mk s1 res =>
      have h1 := hcall hc
      cases res with
      | ok u =>
          cases u
          exact hk h1
      | error e =>
          exact h1

theorem sinkPushCachedCall_protected {A : AllocOp} {id : AllocId}
    (hA : A.Admissible) {s s' : ParserState} {obj : ObjId}
    {res : Except Fail Unit}
    (hframe : M1ParserFrame id s)
    (h : sinkPushCachedCall A s obj = (s', res)) :
    M1ParserFrame id s' := by
  unfold sinkPushCachedCall at h
  cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
  | ok st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      exact FusedPushCachedDenotes_preserves_frame_ok hA
        (hframe : M1Frame id s.mem s.snk) hden
  | error e st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      exact FusedPushCachedDenotes_preserves_frame_error
        (hframe : M1Frame id s.mem s.snk) hden

/-- Frame-preservation fields of a concrete `ParserInvOps` instance. -/
structure SourceParserOpsFrame (S : Singletons) (H : ParserInvOps S)
    (id : AllocId) : Prop where
  parseString : ∀ {s : ParserState} {b : Bool} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseString s b = r → ScanOutcomeProtected id r
  parseNumber : ∀ {s : ParserState} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseNumber s = r → ScanOutcomeProtected id r
  parseLiteral : ∀ {s : ParserState} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseLiteral s = r → ScanOutcomeProtected id r
  parseLiteralRun : ∀ {s : ParserState} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseLiteralRun s = r → ScanOutcomeProtected id r
  newEmptyList : ∀ {s s' : ParserState} {built : Except Fail ObjId},
    M1ParserFrame id s →
    H.ops.newEmptyList s = (s', built) → M1ParserFrame id s'
  newEmptyDict : ∀ {s s' : ParserState} {built : Except Fail ObjId},
    M1ParserFrame id s →
    H.ops.newEmptyDict s = (s', built) → M1ParserFrame id s'
  endArray : ∀ {s : ParserState} {out : FusedEndResult},
    M1ParserFrame id s → H.ops.endArray s = out → EndResultFrame id out
  endObject : ∀ {s : ParserState} {out : FusedEndResult},
    M1ParserFrame id s → H.ops.endObject s = out → EndResultFrame id out
  rememberKey : ∀ {s : ParserState} (bytes : List UInt8) (len : Nat)
    (obj : ObjId), M1ParserFrame id s →
    M1ParserFrame id (H.rememberKey s bytes len obj)

theorem sourceFullInvOps_frame {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) {id : AllocId} :
    SourceParserOpsFrame S (sourceFullInvOps S A E hA hL hU) id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s b r hframe h
    have h' : parseStringSource (sourceStringEffects S A E) s b = r := by
      simpa [sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using h
    rw [← h']
    exact parseStringSource_protected hA
      (sourceStringEffects_protected (S := S) (A := A) (E := E) hA)
      s b hframe
  · intro s r hframe h
    have h' : parseNumberSource (sourceNumberEffects S A E) s = r := by
      simpa [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter] using h
    rw [← h']
    exact parseNumberSource_protected hA s hframe
  · intro s r hframe h
    have h' : parseLiteralAdapter A S.true S.false S.none s = r := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    rw [← h']
    exact parseLiteralAdapter_protected hA S.true S.false S.none s hframe
  · intro s r hframe h
    have h' : parseLiteralRunTotalAdapter A S.true S.false S.none s = r := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    rw [← h']
    exact parseLiteralRunTotalAdapter_protected hA S.true S.false S.none s hframe
  · intro s s' built hframe h
    have h' : sourceEmptyListAdapter E s = (s', built) := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have hs' : s' = (sourceEmptyListAdapter E s).1 := by
      exact (congrArg Prod.fst h').symm
    rw [hs']
    exact sourceEmptyListAdapter_protected s hframe
  · intro s s' built hframe h
    have h' : sourceEmptyDictAdapter E s = (s', built) := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have hs' : s' = (sourceEmptyDictAdapter E s).1 := by
      exact (congrArg Prod.fst h').symm
    rw [hs']
    exact sourceEmptyDictAdapter_protected s hframe
  · intro s out hframe h
    have h' : sourceEndArrayAdapter S A E s = out := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have h'' : sourceEndAdapter S A E false s = out := by
      simpa [sourceEndArrayAdapter] using h'
    exact sourceEndAdapter_preserves_frame (isObject := false) hA hframe out h''
  · intro s out hframe h
    have h' : sourceEndObjectAdapter S A E s = out := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have h'' : sourceEndAdapter S A E true s = out := by
      simpa [sourceEndObjectAdapter] using h'
    exact sourceEndAdapter_preserves_frame (isObject := true) hA hframe out h''
  · intro s bytes len obj hframe
    exact parserRememberKeyInv_preserves_frame hA hframe bytes len obj

theorem pushBuiltDom_protected {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id) (isDict : Bool)
    {s : ParserState} (hframe : M1ParserFrame id s) :
    M1ParserFrame id (pushBuiltDom H.ops H.A H.E isDict s).1 := by
  cases isDict with
  | true =>
      unfold pushBuiltDom
      dsimp only
      cases hnew : H.ops.newEmptyDict s with
      | mk s1 built =>
          have h1 : M1ParserFrame id s1 := hPF.newEmptyDict hframe hnew
          cases hpb : sinkPushBuiltCall H.A H.E s1 built with
          | mk s2 res =>
              dsimp only
              exact sinkPushBuiltCall_protected hA h1 hpb
  | false =>
      unfold pushBuiltDom
      dsimp only
      cases hnew : H.ops.newEmptyList s with
      | mk s1 built =>
          have h1 : M1ParserFrame id s1 := hPF.newEmptyList hframe hnew
          cases hpb : sinkPushBuiltCall H.A H.E s1 built with
          | mk s2 res =>
              dsimp only
              exact sinkPushBuiltCall_protected hA h1 hpb

theorem failCallOutcome_protected {id : AllocId}
    {r : ParserState × Except Fail Unit} (h : M1ParserFrame id r.1) :
    ScanOutcomeProtected id (failCallOutcome r) := by
  unfold failCallOutcome
  cases r with
  | mk s1 res =>
      dsimp only at h ⊢
      cases res with
      | ok u =>
          cases u
          exact h
      | error e => exact h

/-! ## Composed loop-tail, key and colon frames -/

abbrev LoopStepProtected (id : AllocId) (step : LoopStep) : Prop :=
  match step with
  | .finish out => ScanOutcomeProtected id out
  | .cont s => M1ParserFrame id s

theorem arraySlowTailInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId}
    (hPF : SourceParserOpsFrame S H id)
    {s : ParserState} (hframe : M1ParserFrame id s) :
    LoopStepProtected id (arraySlowTailInv H s) := by
  unfold arraySlowTailInv
  dsimp only
  generalize hs_ws : parserSkipWs s = s_ws
  have hws : M1ParserFrame id s_ws := by
    rw [← hs_ws]
    exact parserSkipWs_preserves_frame hframe
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x5D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1ParserFrame id { s_ws with i := s_ws.i + 1 } :=
      M1ParserFrame.of_state hws rfl rfl rfl rfl
    exact applyEndResult_protected (hPF.endArray h2 rfl)
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      exact parserSkipWs_preserves_frame
        (M1ParserFrame.of_state hws rfl rfl rfl rfl)
    · rw [if_neg hcomma]
      exact returnErrorOutcome_protected hws sinkReasonExpectedComma s_ws.i

theorem arrayTailChoiceInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId}
    (hPF : SourceParserOpsFrame S H id)
    {s : ParserState} (hframe : M1ParserFrame id s) :
    LoopStepProtected id (arrayTailChoiceInv H s) := by
  unfold arrayTailChoiceInv
  dsimp only
  generalize hvi : s.i = vi
  by_cases hclose : vi < s.n ∧ s.doc[vi]? = some 0x5D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1ParserFrame id { s with i := vi + 1 } :=
      M1ParserFrame.of_state hframe rfl rfl rfl rfl
    exact applyEndResult_protected (hPF.endArray h2 rfl)
  · rw [if_neg hclose]
    by_cases hcomma : vi < s.n ∧ s.doc[vi]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      exact parserSkipWs_preserves_frame
        (M1ParserFrame.of_state hframe rfl rfl rfl rfl)
    · rw [if_neg hcomma]
      exact arraySlowTailInv_preserves_frame hPF hframe

theorem objectSlowTailInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId}
    (hPF : SourceParserOpsFrame S H id)
    {s : ParserState} (hframe : M1ParserFrame id s) :
    LoopStepProtected id (objectSlowTailInv H s) := by
  unfold objectSlowTailInv
  dsimp only
  generalize hs_ws : parserSkipWs s = s_ws
  have hws : M1ParserFrame id s_ws := by
    rw [← hs_ws]
    exact parserSkipWs_preserves_frame hframe
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x7D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1ParserFrame id { s_ws with i := s_ws.i + 1 } :=
      M1ParserFrame.of_state hws rfl rfl rfl rfl
    exact applyEndResult_protected (hPF.endObject h2 rfl)
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      generalize hs2 :
          parserSkipWs { s_ws with i := s_ws.i + 1 } = s2
      have h2 : M1ParserFrame id s2 := by
        rw [← hs2]
        exact parserSkipWs_preserves_frame
          (M1ParserFrame.of_state hws rfl rfl rfl rfl)
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        exact h2
      · rw [if_neg hq]
        exact returnErrorOutcome_protected h2 sinkReasonUnexpectedByte s2.i
    · rw [if_neg hcomma]
      exact returnErrorOutcome_protected hws sinkReasonExpectedComma s_ws.i

theorem objectTailChoiceInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId}
    (hPF : SourceParserOpsFrame S H id)
    {s : ParserState} (hframe : M1ParserFrame id s) :
    LoopStepProtected id (objectTailChoiceInv H s) := by
  unfold objectTailChoiceInv
  dsimp only
  generalize hvi : s.i = vi
  by_cases hclose : vi < s.n ∧ s.doc[vi]? = some 0x7D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1ParserFrame id { s with i := vi + 1 } :=
      M1ParserFrame.of_state hframe rfl rfl rfl rfl
    exact applyEndResult_protected (hPF.endObject h2 rfl)
  · rw [if_neg hclose]
    by_cases hcomma : vi < s.n ∧ s.doc[vi]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      generalize hs2 : parserSkipWs { s with i := vi + 1 } = s2
      have h2 : M1ParserFrame id s2 := by
        rw [← hs2]
        exact parserSkipWs_preserves_frame
          (M1ParserFrame.of_state hframe rfl rfl rfl rfl)
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        exact h2
      · rw [if_neg hq]
        exact returnErrorOutcome_protected h2 sinkReasonUnexpectedByte s2.i
    · rw [if_neg hcomma]
      exact objectSlowTailInv_preserves_frame hPF hframe

theorem parseObjectColon_preserves_frame {id : AllocId}
    {s : ParserState} (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id (parseObjectColon s) := by
  unfold parseObjectColon
  dsimp only
  generalize hki : s.i = ki
  by_cases hc : ki < s.n ∧ s.doc[ki]? = some 0x3A
  · rw [if_pos hc]
    exact M1ParserFrame.of_state hframe rfl rfl rfl rfl
  · rw [if_neg hc]
    try dsimp only
    generalize hs_ws : parserSkipWs s = s_ws
    have hws : M1ParserFrame id s_ws := by
      rw [← hs_ws]
      exact parserSkipWs_preserves_frame hframe
    by_cases hc2 : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x3A
    · rw [if_pos hc2]
      exact M1ParserFrame.of_state hws rfl rfl rfl rfl
    · rw [if_neg hc2]
      exact returnErrorOutcome_protected hws sinkReasonExpectedColon s_ws.i

theorem parseObjectKeyInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId}
    (hA : H.A.Admissible) (hPF : SourceParserOpsFrame S H id)
    (s : ParserState) (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id (parseObjectKeyInv H s) := by
  unfold parseObjectKeyInv
  dsimp only
  by_cases hcond : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · rw [if_pos hcond]
    try dsimp only
    cases hb : s.doc[s.i + 1]? with
    | none =>
        try dsimp only
        exact hPF.parseString hframe rfl
    | some kc =>
        try dsimp only
        by_cases hkcCond : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · rw [if_pos hkcCond]
          try dsimp only
          cases hlook : keyCacheLookup s.keyCache [kc] 1 with
          | mk opt kc2 =>
              try dsimp only
              have hframeLook : M1ParserFrame id
                  { s with keyCache := kc2 } :=
                M1ParserFrame.of_state hframe rfl rfl rfl rfl
              cases opt with
              | none =>
                  try dsimp only
                  exact hPF.parseString hframeLook rfl
              | some key =>
                  try dsimp only
                  cases hpc : sinkPushCachedCall H.A
                      { s with keyCache := kc2 } key with
                  | mk s1 res =>
                      have h1 : M1ParserFrame id s1 :=
                        sinkPushCachedCall_protected hA hframeLook hpc
                      try dsimp only
                      cases res with
                      | error e =>
                          try dsimp only
                          exact h1
                      | ok u =>
                          cases u
                          try dsimp only
                          by_cases hcu : parserCacheUsable s1 = true
                          · rw [if_pos hcu]
                            exact M1ParserFrame.of_state
                              (hPF.rememberKey [kc] 1 key h1)
                              rfl rfl rfl rfl
                          · rw [if_neg hcu]
                            exact M1ParserFrame.of_state h1 rfl rfl rfl rfl
        · rw [if_neg hkcCond]
          exact hPF.parseString hframe rfl
  · rw [if_neg hcond]
    exact hPF.parseString hframe rfl

theorem scanOutcome_bind_protected {id : AllocId}
    {a : ScanOutcome ParserState}
    {f : ParserState → ScanOutcome ParserState}
    (ha : ScanOutcomeProtected id a)
    (hf : ∀ s, M1ParserFrame id s → ScanOutcomeProtected id (f s)) :
    ScanOutcomeProtected id
      (match a with
       | .ok s1 => f s1
       | .error s1 e => .error s1 e
       | .outOfFuel s1 => .outOfFuel s1) := by
  cases a with
  | ok s1 => exact hf s1 ha
  | error s1 e => exact ha
  | outOfFuel s1 => exact ha

theorem composedAux_protected {S : Singletons} {H : ParserInvOps S}
    {id : AllocId} (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id) :
    ∀ (fuel : Nat),
      (∀ (depth : Nat) (s : ParserState), M1ParserFrame id s →
        ScanOutcomeProtected id (parseValueHereAuxInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1ParserFrame id s →
        ScanOutcomeProtected id (parseArrayAuxInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1ParserFrame id s →
        ScanOutcomeProtected id (parseArrayLoopInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1ParserFrame id s →
        ScanOutcomeProtected id (parseObjectAuxInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1ParserFrame id s →
        ScanOutcomeProtected id (parseObjectLoopInv H fuel depth s)) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        intro depth s hframe <;>
        simp only [parseValueHereAuxInv, parseArrayAuxInv, parseArrayLoopInv,
          parseObjectAuxInv, parseObjectLoopInv] <;>
        exact hframe
  | succ f ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro depth s hframe
        simp only [parseValueHereAuxInv]
        by_cases hge : s.i ≥ s.n
        · rw [if_pos hge]
          exact returnErrorOutcome_protected hframe sinkReasonUnexpectedByte s.i
        · rw [if_neg hge]
          cases hdoc : s.doc[s.i]? with
          | none =>
              exact returnErrorOutcome_protected hframe
                sinkReasonUnexpectedByte s.i
          | some b =>
              dsimp only
              by_cases hobj : b = 0x7B
              · rw [if_pos hobj]
                by_cases hdep : depth ≥ sinkMaxDepth
                · rw [if_pos hdep]
                  exact returnErrorDepthOutcome_protected hframe s.i
                · rw [if_neg hdep]
                  by_cases hempty : s.i + 1 < s.n ∧
                      s.doc[s.i + 1]? = some 0x7D
                  · rw [if_pos hempty]
                    have hframeI : M1ParserFrame id { s with i := s.i + 2 } :=
                      M1ParserFrame.of_state hframe rfl rfl rfl rfl
                    exact failCallOutcome_protected
                      (pushBuiltDom_protected hA hPF true hframeI)
                  · rw [if_neg hempty]
                    exact ih.2.2.2.1 depth s hframe
              · rw [if_neg hobj]
                by_cases harr : b = 0x5B
                · rw [if_pos harr]
                  by_cases hdep : depth ≥ sinkMaxDepth
                  · rw [if_pos hdep]
                    exact returnErrorDepthOutcome_protected hframe s.i
                  · rw [if_neg hdep]
                    by_cases hempty : s.i + 1 < s.n ∧
                        s.doc[s.i + 1]? = some 0x5D
                    · rw [if_pos hempty]
                      have hframeI : M1ParserFrame id { s with i := s.i + 2 } :=
                        M1ParserFrame.of_state hframe rfl rfl rfl rfl
                      exact failCallOutcome_protected
                        (pushBuiltDom_protected hA hPF false hframeI)
                    · rw [if_neg hempty]
                      exact ih.2.1 depth s hframe
                · rw [if_neg harr]
                  by_cases hstr : b = 0x22
                  · rw [if_pos hstr]
                    exact hPF.parseString hframe rfl
                  · rw [if_neg hstr]
                    by_cases hneg : b = 0x2D
                    · rw [if_pos hneg]
                      exact hPF.parseNumber hframe rfl
                    · rw [if_neg hneg]
                      by_cases hdig : 0x30 ≤ b ∧ b ≤ 0x39
                      · rw [if_pos hdig]
                        exact hPF.parseNumber hframe rfl
                      · rw [if_neg hdig]
                        by_cases hlit : b = 0x74 ∨ b = 0x66 ∨ b = 0x6E
                        · rw [if_pos hlit]
                          exact hPF.parseLiteral hframe rfl
                        · rw [if_neg hlit]
                          exact returnErrorOutcome_protected hframe
                            sinkReasonUnexpectedByte s.i
      · intro depth s hframe
        simp only [parseArrayAuxInv]
        generalize hos : openState s = s1
        have h1 : M1ParserFrame id s1 := by
          rw [← hos]
          exact openState_preserves_frame hframe
        by_cases hempty : s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D
        · rw [if_pos hempty]
          have hframeI : M1ParserFrame id { s1 with i := s1.i + 1 } :=
            M1ParserFrame.of_state h1 rfl rfl rfl rfl
          exact failCallOutcome_protected
            (pushBuiltDom_protected hA hPF false hframeI)
        · rw [if_neg hempty]
          exact tryFailCall_protected
            (fun {s' res} hcall => sinkBeginCall_preserves_frame h1 hcall)
            (fun {s2} h2 => ih.2.2.1 depth s2 h2)
      · intro depth s hframe
        simp only [parseArrayLoopInv]
        generalize hli : s.i = li
        by_cases hge : li ≥ s.n
        · rw [if_pos hge]
          exact returnErrorOutcome_protected hframe
            sinkReasonUnexpectedByte li
        · rw [if_neg hge]
          cases hdoc : s.doc[li]? with
          | none =>
              exact returnErrorOutcome_protected hframe
                sinkReasonUnexpectedByte li
          | some lead =>
              try dsimp only
              have hafterProt : ScanOutcomeProtected id
                  (if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                     H.ops.parseLiteralRun s
                   else if lead = 0x2D then H.ops.parseNumber s
                   else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
                   else if lead = 0x22 then H.ops.parseString s false
                   else if lead = 0x7B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x7D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E true { s with i := li + 2 })
                     else parseObjectAuxInv H f (depth + 1) s
                   else if lead = 0x5B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x5D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E false { s with i := li + 2 })
                     else parseArrayAuxInv H f (depth + 1) s
                   else
                     returnErrorOutcome
                       (parserFailSource s sinkReasonUnexpectedByte li)) := by
                by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
                · rw [if_pos hlit]
                  exact hPF.parseLiteralRun hframe rfl
                · rw [if_neg hlit]
                  by_cases hneg : lead = 0x2D
                  · rw [if_pos hneg]
                    exact hPF.parseNumber hframe rfl
                  · rw [if_neg hneg]
                    by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
                    · rw [if_pos hdig]
                      exact hPF.parseNumber hframe rfl
                    · rw [if_neg hdig]
                      by_cases hstr : lead = 0x22
                      · rw [if_pos hstr]
                        exact hPF.parseString hframe rfl
                      · rw [if_neg hstr]
                        by_cases hobj : lead = 0x7B
                        · rw [if_pos hobj]
                          by_cases hdep : depth + 1 ≥ sinkMaxDepth
                          · rw [if_pos hdep]
                            exact returnErrorDepthOutcome_protected hframe li
                          · rw [if_neg hdep]
                            by_cases hempty : li + 1 < s.n ∧
                                s.doc[li + 1]? = some 0x7D
                            · rw [if_pos hempty]
                              have hframeI : M1ParserFrame id
                                  { s with i := li + 2 } :=
                                M1ParserFrame.of_state hframe rfl rfl rfl rfl
                              exact failCallOutcome_protected
                                (pushBuiltDom_protected hA hPF true hframeI)
                            · rw [if_neg hempty]
                              exact ih.2.2.2.1 (depth + 1) s hframe
                        · rw [if_neg hobj]
                          by_cases harr : lead = 0x5B
                          · rw [if_pos harr]
                            by_cases hdep : depth + 1 ≥ sinkMaxDepth
                            · rw [if_pos hdep]
                              exact returnErrorDepthOutcome_protected hframe li
                            · rw [if_neg hdep]
                              by_cases hempty : li + 1 < s.n ∧
                                  s.doc[li + 1]? = some 0x5D
                              · rw [if_pos hempty]
                                have hframeI : M1ParserFrame id
                                    { s with i := li + 2 } :=
                                  M1ParserFrame.of_state hframe rfl rfl rfl rfl
                                exact failCallOutcome_protected
                                  (pushBuiltDom_protected hA hPF false hframeI)
                              · rw [if_neg hempty]
                                exact ih.2.1 (depth + 1) s hframe
                          · rw [if_neg harr]
                            exact returnErrorOutcome_protected hframe
                              sinkReasonUnexpectedByte li
              have htailAll : ∀ s1, M1ParserFrame id s1 →
                  ScanOutcomeProtected id
                    (match arrayTailChoiceInv H s1 with
                     | .cont s2 => parseArrayLoopInv H f depth s2
                     | .finish out => out) := by
                intro s1 h1
                have htailProt :=
                  arrayTailChoiceInv_preserves_frame hPF h1
                cases htail : arrayTailChoiceInv H s1 with
                | finish out =>
                    rw [htail] at htailProt
                    exact htailProt
                | cont s2 =>
                    rw [htail] at htailProt
                    exact ih.2.2.1 depth s2 htailProt
              cases hval :
                  (if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                     H.ops.parseLiteralRun s
                   else if lead = 0x2D then H.ops.parseNumber s
                   else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
                   else if lead = 0x22 then H.ops.parseString s false
                   else if lead = 0x7B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x7D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E true { s with i := li + 2 })
                     else parseObjectAuxInv H f (depth + 1) s
                   else if lead = 0x5B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x5D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E false { s with i := li + 2 })
                     else parseArrayAuxInv H f (depth + 1) s
                   else
                     returnErrorOutcome
                       (parserFailSource s sinkReasonUnexpectedByte li)) with
              | ok s1 =>
                  rw [hval] at hafterProt
                  try dsimp only
                  have ha : M1ParserFrame id s1 := hafterProt
                  exact htailAll s1 ha
              | error s1 e =>
                  rw [hval] at hafterProt
                  try dsimp only
                  exact hafterProt
              | outOfFuel s1 =>
                  rw [hval] at hafterProt
                  try dsimp only
                  exact hafterProt
      · intro depth s hframe
        simp only [parseObjectAuxInv]
        generalize hos : openState s = s1
        have h1 : M1ParserFrame id s1 := by
          rw [← hos]
          exact openState_preserves_frame hframe
        by_cases hge : s1.i ≥ s1.n
        · rw [if_pos hge]
          exact returnErrorOutcome_protected h1 sinkReasonUnexpectedByte s1.i
        · rw [if_neg hge]
          by_cases hclose : s1.doc[s1.i]? = some 0x7D
          · rw [if_pos hclose]
            have hframeI : M1ParserFrame id { s1 with i := s1.i + 1 } :=
              M1ParserFrame.of_state h1 rfl rfl rfl rfl
            exact failCallOutcome_protected
              (pushBuiltDom_protected hA hPF true hframeI)
          · rw [if_neg hclose]
            by_cases hquote : s1.doc[s1.i]? = some 0x22
            · rw [if_pos hquote]
              exact tryFailCall_protected
                (fun {s' res} hcall => sinkBeginCall_preserves_frame h1 hcall)
                (fun {s2} h2 => ih.2.2.2.2 depth s2 h2)
            · rw [if_neg hquote]
              exact returnErrorOutcome_protected h1
                sinkReasonUnexpectedByte s1.i
      · intro depth s hframe
        simp only [parseObjectLoopInv]
        have hkeyProt := parseObjectKeyInv_preserves_frame hA hPF s hframe
        cases hkey : parseObjectKeyInv H s with
        | error s1 e =>
            rw [hkey] at hkeyProt
            try dsimp only
            exact hkeyProt
        | outOfFuel s1 =>
            rw [hkey] at hkeyProt
            try dsimp only
            exact hkeyProt
        | ok s_key =>
            rw [hkey] at hkeyProt
            try dsimp only
            have hcolonProt := parseObjectColon_preserves_frame hkeyProt
            cases hcolon : parseObjectColon s_key with
            | error s1 e =>
                rw [hcolon] at hcolonProt
                try dsimp only
                exact hcolonProt
            | outOfFuel s1 =>
                rw [hcolon] at hcolonProt
                try dsimp only
                exact hcolonProt
            | ok s_colon =>
                rw [hcolon] at hcolonProt
                try dsimp only
                generalize hs_ws : parserSkipWs s_colon = s_ws
                have hws : M1ParserFrame id s_ws := by
                  rw [← hs_ws]
                  exact parserSkipWs_preserves_frame hcolonProt
                generalize hli : s_ws.i = li
                by_cases hge : li ≥ s_ws.n
                · rw [if_pos hge]
                  exact returnErrorOutcome_protected hws
                    sinkReasonUnexpectedByte li
                · rw [if_neg hge]
                  cases hdoc : s_ws.doc[li]? with
                  | none =>
                      exact returnErrorOutcome_protected hws
                        sinkReasonUnexpectedByte li
                  | some lead =>
                      try dsimp only
                      have hafterProt :
                          ScanOutcomeProtected id
                            (if lead = 0x22 then H.ops.parseString s_ws false
                             else if lead = 0x2D then H.ops.parseNumber s_ws
                             else if 0x30 ≤ lead ∧ lead ≤ 0x39 then
                               H.ops.parseNumber s_ws
                             else if lead = 0x74 ∨ lead = 0x66 ∨
                                 lead = 0x6E then
                               H.ops.parseLiteral s_ws
                             else if lead = 0x7B then
                               if depth + 1 ≥ sinkMaxDepth then
                                 returnErrorOutcome
                                   (parserFailDepthSource s_ws li)
                               else if li + 1 < s_ws.n ∧
                                   s_ws.doc[li + 1]? = some 0x7D then
                                 failCallOutcome
                                   (pushBuiltDom H.ops H.A H.E true
                                     { s_ws with i := li + 2 })
                               else parseObjectAuxInv H f (depth + 1) s_ws
                             else if lead = 0x5B then
                               if depth + 1 ≥ sinkMaxDepth then
                                 returnErrorOutcome
                                   (parserFailDepthSource s_ws li)
                               else if li + 1 < s_ws.n ∧
                                   s_ws.doc[li + 1]? = some 0x5D then
                                 failCallOutcome
                                   (pushBuiltDom H.ops H.A H.E false
                                     { s_ws with i := li + 2 })
                               else parseArrayAuxInv H f (depth + 1) s_ws
                             else
                               returnErrorOutcome
                                 (parserFailSource s_ws
                                   sinkReasonUnexpectedByte li)) := by
                        by_cases hstr : lead = 0x22
                        · rw [if_pos hstr]
                          exact hPF.parseString hws rfl
                        · rw [if_neg hstr]
                          by_cases hneg : lead = 0x2D
                          · rw [if_pos hneg]
                            exact hPF.parseNumber hws rfl
                          · rw [if_neg hneg]
                            by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
                            · rw [if_pos hdig]
                              exact hPF.parseNumber hws rfl
                            · rw [if_neg hdig]
                              by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨
                                  lead = 0x6E
                              · rw [if_pos hlit]
                                exact hPF.parseLiteral hws rfl
                              · rw [if_neg hlit]
                                by_cases hobj : lead = 0x7B
                                · rw [if_pos hobj]
                                  by_cases hdep : depth + 1 ≥ sinkMaxDepth
                                  · rw [if_pos hdep]
                                    exact returnErrorDepthOutcome_protected hws li
                                  · rw [if_neg hdep]
                                    by_cases hempty : li + 1 < s_ws.n ∧
                                        s_ws.doc[li + 1]? = some 0x7D
                                    · rw [if_pos hempty]
                                      have hframeI : M1ParserFrame id
                                          { s_ws with i := li + 2 } :=
                                        M1ParserFrame.of_state hws rfl rfl rfl rfl
                                      exact failCallOutcome_protected
                                        (pushBuiltDom_protected hA hPF true
                                          hframeI)
                                    · rw [if_neg hempty]
                                      exact ih.2.2.2.1 (depth + 1) s_ws hws
                                · rw [if_neg hobj]
                                  by_cases harr : lead = 0x5B
                                  · rw [if_pos harr]
                                    by_cases hdep : depth + 1 ≥ sinkMaxDepth
                                    · rw [if_pos hdep]
                                      exact returnErrorDepthOutcome_protected
                                        hws li
                                    · rw [if_neg hdep]
                                      by_cases hempty : li + 1 < s_ws.n ∧
                                          s_ws.doc[li + 1]? = some 0x5D
                                      · rw [if_pos hempty]
                                        have hframeI : M1ParserFrame id
                                            { s_ws with i := li + 2 } :=
                                          M1ParserFrame.of_state hws rfl rfl rfl rfl
                                        exact failCallOutcome_protected
                                          (pushBuiltDom_protected hA hPF false
                                            hframeI)
                                      · rw [if_neg hempty]
                                        exact ih.2.1 (depth + 1) s_ws hws
                                  · rw [if_neg harr]
                                    exact returnErrorOutcome_protected hws
                                      sinkReasonUnexpectedByte li
                      have htailAll : ∀ s1, M1ParserFrame id s1 →
                          ScanOutcomeProtected id
                            (match objectTailChoiceInv H s1 with
                             | .cont s2 => parseObjectLoopInv H f depth s2
                             | .finish out => out) := by
                        intro s1 h1
                        have htailProt :=
                          objectTailChoiceInv_preserves_frame hPF h1
                        cases htail : objectTailChoiceInv H s1 with
                        | finish out =>
                            rw [htail] at htailProt
                            exact htailProt
                        | cont s2 =>
                            rw [htail] at htailProt
                            exact ih.2.2.2.2 depth s2 htailProt
                      cases hval :
                          (if lead = 0x22 then H.ops.parseString s_ws false
                           else if lead = 0x2D then H.ops.parseNumber s_ws
                           else if 0x30 ≤ lead ∧ lead ≤ 0x39 then
                             H.ops.parseNumber s_ws
                           else if lead = 0x74 ∨ lead = 0x66 ∨
                               lead = 0x6E then
                             H.ops.parseLiteral s_ws
                           else if lead = 0x7B then
                             if depth + 1 ≥ sinkMaxDepth then
                               returnErrorOutcome
                                 (parserFailDepthSource s_ws li)
                             else if li + 1 < s_ws.n ∧
                                 s_ws.doc[li + 1]? = some 0x7D then
                               failCallOutcome
                                 (pushBuiltDom H.ops H.A H.E true
                                   { s_ws with i := li + 2 })
                             else parseObjectAuxInv H f (depth + 1) s_ws
                           else if lead = 0x5B then
                             if depth + 1 ≥ sinkMaxDepth then
                               returnErrorOutcome
                                 (parserFailDepthSource s_ws li)
                             else if li + 1 < s_ws.n ∧
                                 s_ws.doc[li + 1]? = some 0x5D then
                               failCallOutcome
                                 (pushBuiltDom H.ops H.A H.E false
                                   { s_ws with i := li + 2 })
                             else parseArrayAuxInv H f (depth + 1) s_ws
                           else
                             returnErrorOutcome
                               (parserFailSource s_ws
                                 sinkReasonUnexpectedByte li)) with
                      | ok s1 =>
                          rw [hval] at hafterProt
                          try dsimp only
                          have ha : M1ParserFrame id s1 := hafterProt
                          exact htailAll s1 ha
                      | error s1 e =>
                          rw [hval] at hafterProt
                          try dsimp only
                          exact hafterProt
                      | outOfFuel s1 =>
                          rw [hval] at hafterProt
                          try dsimp only
                          exact hafterProt

theorem parseValueHereSourceInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id) (depth : Nat) {s : ParserState}
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id (parseValueHereSourceInv H depth s) := by
  unfold parseValueHereSourceInv
  exact (composedAux_protected hA hPF (2 * (s.n - s.i + 1) + 1)).1
    depth s hframe

theorem parseArraySourceInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id) (depth : Nat) {s : ParserState}
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id (parseArraySourceInv H depth s) := by
  unfold parseArraySourceInv
  exact (composedAux_protected hA hPF (2 * (s.n - s.i + 1))).2.1
    depth s hframe

theorem parseObjectSourceInv_preserves_frame {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id) (depth : Nat) {s : ParserState}
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id (parseObjectSourceInv H depth s) := by
  unfold parseObjectSourceInv
  exact (composedAux_protected hA hPF (2 * (s.n - s.i + 1))).2.2.2.1
    depth s hframe

/-- `parserRunInitInv` preserves the protected-cell frame: it only updates
`cacheOn`, the global key cache, and the whitespace cursor. -/
theorem parserRunInitInv_preserves_frame {id : AllocId} {s : ParserState}
    (hframe : M1ParserFrame id s) :
    M1ParserFrame id (parserRunInitInv s) := by
  unfold parserRunInitInv
  exact parserSkipWs_preserves_frame
    (M1ParserFrame.of_state hframe rfl rfl rfl rfl)

/-- The composed parser run preserves the protected-cell frame for every
return state. -/
theorem parserRunSourceInv_preserves_frame {S : Singletons}
    {A : AllocOp} {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {id : AllocId} {s : ParserState}
    (hframe : M1ParserFrame id s) :
    ScanOutcomeProtected id
      (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s) := by
  unfold parserRunSourceInv
  dsimp only
  have hinit : M1ParserFrame id (parserRunInitInv s) :=
    parserRunInitInv_preserves_frame hframe
  have hPF := sourceFullInvOps_frame (S := S) (A := A) (E := E) hA hL hU (id := id)
  have hval := parseValueHereSourceInv_preserves_frame
    (H := sourceFullInvOps S A E hA hL hU) hA hPF 0 hinit
  cases hstep : parseValueHereSourceInv (sourceFullInvOps S A E hA hL hU) 0
      (parserRunInitInv s) with
  | error s4 e =>
      rw [hstep] at hval
      exact hval
  | outOfFuel s4 =>
      rw [hstep] at hval
      exact hval
  | ok s4 =>
      rw [hstep] at hval
      dsimp only
      by_cases htrail : (parserSkipWs s4).i < (parserSkipWs s4).n
      · rw [if_pos htrail]
        exact returnErrorOutcome_protected
          (parserSkipWs_preserves_frame hval)
          sinkReasonTrailingData (parserSkipWs s4).i
      · rw [if_neg htrail]
        exact parserSkipWs_preserves_frame hval

/-- C19 frame helper: `parserRunSourceInv` over `sourceFullInvOps` preserves
the protected-cell frame (including the live cell and its disjointness from
the receiver's managed pointers). -/
theorem parserRunSourceInv_preserves_cell {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s) {id : AllocId}
    (hprot : M1ProtectedCell id s.mem s.snk) :
    let r := parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s
    M1ProtectedCell id r.state.mem r.state.snk := by
  have h := parserRunSourceInv_preserves_frame (S := S) (A := A) (E := E)
    hA hL hU (id := id) (s := s) ⟨hinv.dom.wf, hprot⟩
  show M1ProtectedCell id
    (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s).state.mem
    (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s).state.snk
  cases hrun : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s with
  | ok t =>
      rw [hrun] at h
      change M1ParserFrame id t at h
      exact h.protected
  | error t e =>
      rw [hrun] at h
      change M1ParserFrame id t at h
      exact h.protected
  | outOfFuel t =>
      rw [hrun] at h
      change M1ParserFrame id t at h
      exact h.protected

/-! ## Public protected-cell content preservation -/

/-- Outcome-level cell-content preservation: every return state has the same
cell at `id` as the initial memory `m0`. -/
abbrev ScanOutcomeCellContent (id : AllocId) (m0 : Mem)
    (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok s => s.mem.cells id = m0.cells id
  | .error s _ => s.mem.cells id = m0.cells id
  | .outOfFuel s => s.mem.cells id = m0.cells id

/-- Cell-content result of a fused end operation: every returned memory keeps
the protected cell content from `m0`. -/
abbrev EndResultCellContent (id : AllocId) (m0 : Mem) :
    FusedEndResult → Prop
  | .ok _ m' => m'.cells id = m0.cells id
  | .error _ _ m' => m'.cells id = m0.cells id

private theorem FusedEnsureDenotes_preserves_cells {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {need : Nat} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedEnsureDenotes A m st need = .ok st' m') :
    m'.cells id = m.cells id := by
  unfold FusedEnsureDenotes at h
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h
    cases h
    rfl
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h
      cases h
      rfl
    · rw [if_neg hinl] at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none => simp [hg] at h
      | some cap =>
          simp only [hg] at h
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail mf => simp [hs] at h
          | ok ptr outLen m1 =>
              cases ptr with
              | none => simp [hs] at h
              | some p =>
                  simp only [hs] at h
                  cases h
                  obtain ⟨_, halloc⟩ :=
                    sliceAlloc_ok_some_alloc (A := A) (h := hs)
                  obtain ⟨_, _, _, _, _, hfresh, _, hother, _, _⟩ :=
                    hA m (cap * fusedStackElemSize) p m1 hframe.wf halloc
                  have hpne : p.prov.id ≠ id := by
                    intro hEq
                    apply hprot.cells
                    rw [← hEq]
                    exact hfresh
                  have hneid : id ≠ p.prov.id := fun hEq => hpne hEq.symm
                  have hm1 : m1.cells id = m.cells id := hother id hneid
                  have hm2 : (ensureCopyMem st p m1).cells id = m1.cells id :=
                    ensureCopyMem_cells_other st p m1 hneid
                  have hm3 : (ensureFreeMem st (ensureCopyMem st p m1)).cells id =
                      (ensureCopyMem st p m1).cells id :=
                    ensureFreeMem_cells_other st (ensureCopyMem st p m1)
                      (hid := fun old hold => hprot.stack old hold)
                  exact hm3.trans (hm2.trans hm1)

private theorem FusedPushDenotes_preserves_cells_ok {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedPushDenotes A E m st value = .ok st' m') :
    m'.cells id = m.cells id := by
  unfold FusedPushDenotes at h
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
    rfl
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      exact writeStackSlotMem_cells_other st m st.base.refs.stack.length
        (fun p hp => (hprot.stack p hp).symm)
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | fail mf =>
          cases value <;> simp [hEnsure] at h
      | ok es me =>
          simp only [hEnsure] at h
          cases h
          have heframe := FusedEnsureDenotes_preserves_frame hA hframe hEnsure
          have hecell := FusedEnsureDenotes_preserves_cells hA hframe hEnsure
          have hwrite := writeStackSlotMem_cells_other es me
            st.base.refs.stack.length (id := id)
            (fun p hp => (heframe.prot.stack p hp).symm)
          exact hwrite.trans hecell

private theorem FusedPushDenotes_preserves_cells_error {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {value : Option ObjId} {e : Fail}
    {id : AllocId}
    (hframe : M1Frame id m st)
    (h : FusedPushDenotes A E m st value = .error e st' m') :
    m'.cells id = m.cells id := by
  unfold FusedPushDenotes at h
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me => simp [hEnsure] at h
      | fail mf =>
          simp only [hEnsure] at h
          cases value with
          | none =>
              injection h with he hst hm
              rw [← hm]
              have hmf : mf = m := FusedEnsureDenotes_fail_eq hEnsure
              exact congrArg (fun mem : Mem => mem.cells id) hmf
          | some o =>
              injection h with he hst hm
              rw [← hm]
              have hmf : mf = m := FusedEnsureDenotes_fail_eq hEnsure
              exact congrArg (fun mem : Mem => mem.cells id) hmf

/-- Public content-preservation theorem for `FusedEnsure`. -/
theorem FusedEnsureDenotes_preserves_cell_content {A : AllocOp} {m m' : Mem}
    {st st' : FusedDomState} {need : Nat} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedEnsureDenotes A m st need = .ok st' m') :
    m'.cells id = m.cells id :=
  FusedEnsureDenotes_preserves_cells hA hframe h

/-- Public content-preservation theorem for `FusedPush`. -/
theorem FusedPushDenotes_preserves_cell_content {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {value : Option ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st) :
    match FusedPushDenotes A E m st value with
    | .ok st' m' => m'.cells id = m.cells id
    | .error _ st' m' => m'.cells id = m.cells id := by
  cases h : FusedPushDenotes A E m st value with
  | ok st' m' => exact FusedPushDenotes_preserves_cells_ok hA hframe h
  | error e st' m' => exact FusedPushDenotes_preserves_cells_error hframe h

private theorem FusedPushCachedDenotes_preserves_cells_ok {A : AllocOp}
    {m m' : Mem} {st st' : FusedDomState} {obj : ObjId} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedPushCachedDenotes A m st obj = .ok st' m') :
    m'.cells id = m.cells id := by
  unfold FusedPushCachedDenotes at h
  have hprot : M1ProtectedCell id m st := hframe.prot
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
    rfl
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
      exact writeStackSlotMem_cells_other (retainPushStackState st obj) m
        st.base.refs.stack.length (id := id) (fun p hp => by
          rw [retainPushStackState_stackPtr] at hp
          exact (hprot.stack p hp).symm)
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | fail mf => simp [hEnsure] at h
      | ok es me =>
          simp only [hEnsure] at h
          cases h
          have heframe := FusedEnsureDenotes_preserves_frame hA hframe hEnsure
          have hecell := FusedEnsureDenotes_preserves_cells hA hframe hEnsure
          have hwrite := writeStackSlotMem_cells_other
            (retainPushStackState es obj) me es.base.refs.stack.length
            (id := id) (fun p hp => by
              rw [retainPushStackState_stackPtr] at hp
              exact (heframe.prot.stack p hp).symm)
          exact hwrite.trans hecell

private theorem FusedPushCachedDenotes_preserves_cells_error {A : AllocOp}
    {m m' : Mem} {st st' : FusedDomState} {obj : ObjId} {e : Fail}
    {id : AllocId}
    (hframe : M1Frame id m st)
    (h : FusedPushCachedDenotes A m st obj = .error e st' m') :
    m'.cells id = m.cells id := by
  unfold FusedPushCachedDenotes at h
  by_cases hframes : st.base.frames = []
  · rw [if_pos hframes] at h
    cases h
  · rw [if_neg hframes] at h
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me => simp [hEnsure] at h
      | fail mf =>
          simp only [hEnsure] at h
          injection h with he hst hm
          rw [← hm]
          have hmf : mf = m := FusedEnsureDenotes_fail_eq hEnsure
          exact congrArg (fun mem : Mem => mem.cells id) hmf

/-- Public content-preservation theorem for `FusedPushCached`. -/
theorem FusedPushCachedDenotes_preserves_cell_content {A : AllocOp}
    {m : Mem} {st : FusedDomState} {obj : ObjId} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st) :
    match FusedPushCachedDenotes A m st obj with
    | .ok st' m' => m'.cells id = m.cells id
    | .error _ st' m' => m'.cells id = m.cells id := by
  cases h : FusedPushCachedDenotes A m st obj with
  | ok st' m' => exact FusedPushCachedDenotes_preserves_cells_ok hA hframe h
  | error e st' m' => exact FusedPushCachedDenotes_preserves_cells_error hframe h

private theorem FusedPushBuiltDenotes_preserves_cells_ok {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedPushBuiltDenotes A E m st built = .ok st' m') :
    m'.cells id = m.cells id := by
  unfold FusedPushBuiltDenotes at h
  cases built with
  | ok o => exact FusedPushDenotes_preserves_cells_ok hA hframe h
  | error e =>
      let stN : FusedDomState :=
        { st with base := FusedNoteState st.base e }
      have hframeN : M1Frame id m stN :=
        hframe.of_ptrs rfl rfl (FusedNoteState_scratch st.base e)
      exact FusedPushDenotes_preserves_cells_ok hA hframeN h

private theorem FusedPushBuiltDenotes_preserves_cells_error {A : AllocOp} {E : Env}
    {m m' : Mem} {st st' : FusedDomState} {built : Except Fail ObjId}
    {e : Fail} {id : AllocId}
    (hframe : M1Frame id m st)
    (h : FusedPushBuiltDenotes A E m st built = .error e st' m') :
    m'.cells id = m.cells id := by
  unfold FusedPushBuiltDenotes at h
  cases built with
  | ok o => exact FusedPushDenotes_preserves_cells_error hframe h
  | error f =>
      let stN : FusedDomState :=
        { st with base := FusedNoteState st.base f }
      have hframeN : M1Frame id m stN :=
        hframe.of_ptrs rfl rfl (FusedNoteState_scratch st.base f)
      exact FusedPushDenotes_preserves_cells_error hframeN h

/-- Public content-preservation theorem for `FusedPushBuilt`. -/
theorem FusedPushBuiltDenotes_preserves_cell_content {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} {built : Except Fail ObjId}
    {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st) :
    match FusedPushBuiltDenotes A E m st built with
    | .ok st' m' => m'.cells id = m.cells id
    | .error _ st' m' => m'.cells id = m.cells id := by
  cases h : FusedPushBuiltDenotes A E m st built with
  | ok st' m' => exact FusedPushBuiltDenotes_preserves_cells_ok hA hframe h
  | error e st' m' => exact FusedPushBuiltDenotes_preserves_cells_error hframe h

private theorem FusedPush_to_end_preserves_cells {A : AllocOp} {E : Env}
    {m : Mem} {pre : FusedDomState} {id : AllocId}
    (hA : A.Admissible) (hpre : M1Frame id m pre) (val : Option ObjId) :
    EndResultCellContent id m (FusedEndResult.ofPush (FusedPushDenotes A E m pre val)) := by
  generalize hx : FusedPushDenotes A E m pre val = x
  cases x with
  | ok st' m' =>
      dsimp only [EndResultCellContent, FusedEndResult.ofPush]
      exact FusedPushDenotes_preserves_cells_ok hA hpre hx
  | error e st' m' =>
      dsimp only [EndResultCellContent, FusedEndResult.ofPush]
      exact FusedPushDenotes_preserves_cells_error hpre hx

private theorem FusedEndDenotes_preserves_cells {S : Singletons}
    {A : AllocOp} {E : Env} {m : Mem} {st : FusedDomState}
    {isObject : Bool} {out : FusedEndResult} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedEndDenotes S A E m st isObject out) :
    EndResultCellContent id m out := by
  cases h with
  | depthBad hf => rfl
  | frameMismatch rest f hf hne => rfl
  | oddObject rest f hf hmatch hisObj hfailed hodd => rfl
  | frameFailed rest f hf hmatch hfailed hready =>
      have hpre : M1Frame id m
          (fusedReleaseTruncate (popLastFrame st) f.start
            (st.base.refs.stack.length - f.start)) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])⟩
      exact FusedPush_to_end_preserves_cells (E := E) hA hpre none
  | listOk rest f l t hf hobj hisObj hfailed hden =>
      have hpre : M1Frame id m
          (fusedBuildPre (popLastFrame st) t f.start) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])⟩
      exact FusedPush_to_end_preserves_cells (E := E) hA hpre (some l)
  | listFail rest f t hf hobj hisObj hfailed hden hready =>
      have hpre : M1Frame id m
          (fusedReleaseTruncate (fusedListFailNote st t) f.start
            (st.base.refs.stack.length - f.start)) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedReleaseTruncate, fusedListFailNote,
            FusedDomState.noteInvDom, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, fusedListFailNote,
            FusedDomState.noteInvDom, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])
          (by simp [fusedReleaseTruncate, fusedListFailNote,
            FusedDomState.noteInvDom, FusedDomState.releaseRangeDom,
            FusedDomState.truncateStackDom, popLastFrame])⟩
      exact FusedPush_to_end_preserves_cells (E := E) hA hpre none
  | dictOk rest f d t outSlots hf hobj hisObj hfailed heven hden houtlen =>
      have hpre : M1Frame id m
          (fusedBuildPre (popLastFrame st) t f.start) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])
          (by simp [fusedBuildPre, popLastFrame])⟩
      exact FusedPush_to_end_preserves_cells (E := E) hA hpre (some d)
  | dictFail rest f t outSlots hf hobj hisObj hfailed heven hden houtlen hready =>
      have hpre : M1Frame id m
          (fusedReleaseTruncate
            (fusedDictFailNote st t f.start outSlots) f.start
            (st.base.refs.stack.length - f.start)) :=
        ⟨hframe.wf, M1ProtectedCell.of_ptrs hframe.prot
          (by simp [fusedReleaseTruncate, fusedDictFailNote,
            fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, FusedDomState.noteInvDom,
            FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
            popLastFrame])
          (by simp [fusedReleaseTruncate, fusedDictFailNote,
            fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, FusedDomState.noteInvDom,
            FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
            popLastFrame])
          (by simp [fusedReleaseTruncate, fusedDictFailNote,
            fusedSliceReplace, FusedDomState.setInvDom,
            FusedDomState.setStackDom, FusedDomState.noteInvDom,
            FusedDomState.releaseRangeDom, FusedDomState.truncateStackDom,
            popLastFrame])⟩
      exact FusedPush_to_end_preserves_cells (E := E) hA hpre none

private theorem sourceEndAdapter_preserves_cells {S : Singletons}
    {A : AllocOp} {E : Env} {isObject : Bool} {id : AllocId}
    (hA : A.Admissible) {s : ParserState} (hframe : M1ParserFrame id s)
    (out : FusedEndResult) (h : sourceEndAdapter S A E isObject s = out) :
    EndResultCellContent id s.mem out := by
  unfold sourceEndAdapter at h
  by_cases hsucc : ∃ out : FusedEndResult,
      FusedEndDenotes S A E s.mem s.snk isObject out ∧
        FusedEndSuccessResult out
  · rw [dif_pos hsucc] at h
    rw [← h]
    exact FusedEndDenotes_preserves_cells hA hframe.to_frame
      (Classical.choose_spec hsucc).1
  · rw [dif_neg hsucc] at h
    by_cases hden : ∃ out : FusedEndResult,
        FusedEndDenotes S A E s.mem s.snk isObject out
    · rw [dif_pos hden] at h
      rw [← h]
      exact FusedEndDenotes_preserves_cells hA hframe.to_frame
        (Classical.choose_spec hden)
    · rw [dif_neg hden] at h
      rw [← h]

theorem FusedEndDenotes_preserves_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {m : Mem} {st : FusedDomState}
    {isObject : Bool} {out : FusedEndResult} {id : AllocId}
    (hA : A.Admissible) (hframe : M1Frame id m st)
    (h : FusedEndDenotes S A E m st isObject out) :
    EndResultCellContent id m out :=
  FusedEndDenotes_preserves_cells hA hframe h

theorem sourceEndAdapter_preserves_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {isObject : Bool} {id : AllocId}
    (hA : A.Admissible) {s : ParserState} (hframe : M1ParserFrame id s)
    (out : FusedEndResult) (h : sourceEndAdapter S A E isObject s = out) :
    EndResultCellContent id s.mem out :=
  sourceEndAdapter_preserves_cells hA hframe out h

theorem parserRememberKeyInv_preserves_cell_content {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {s : ParserState}
    (hframe : M1ParserFrame id s) (bytes : List UInt8) (len : Nat)
    (obj : ObjId) :
    (parserRememberKeyInv A s bytes len obj).mem.cells id =
      s.mem.cells id := by
  unfold parserRememberKeyInv
  dsimp only
  cases hpair : FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
      bytes len obj with
  | mk bOut mOut =>
      have hfr := FusedRememberKeyDenotes_frame (A := A) (m := s.mem)
        (m' := mOut) (st := s.snk.base) (st' := bOut)
        (elemSize := s.snk.cacheElemSize) (bytes := bytes) (len := len)
        (obj := obj) (id := id) hA hframe.wf hframe.protected.cells hpair
      exact hfr.2.1

theorem ParserStringWriteImage_preserves_cell_content
    {L : PyUnicodeLayout} {s s' : ParserState} {o : ObjId} {st : PyStr}
    {id : AllocId}
    (himg : ParserStringWriteImage L s s' o st)
    (hlive : s.mem.cells id ≠ none) :
    s'.mem.cells id = s.mem.cells id := by
  obtain ⟨cell, hoNone, -, -, hother, -, -, -, -⟩ := himg
  have hne : id ≠ o := by
    intro hEq
    apply hlive
    rw [hEq]
    exact hoNone
  exact hother id hne

theorem ParserNewAsciiStringOk_preserves_cell_content {S : Singletons}
    {E : Env} {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    {id : AllocId}
    (h : ParserNewAsciiStringOk S E s s' bytes o)
    (hframe : M1ParserFrame id s) :
    s'.mem.cells id = s.mem.cells id := by
  rcases h with ⟨r, out, st, h1, h2, h3, h4, h5, h6, h7, h8, himg, h10,
    h11, h12, h13, h14, h15, h16, hrecv⟩
  exact ParserStringWriteImage_preserves_cell_content himg hframe.protected.cells

theorem ParserNewUnicodeKnownOk_preserves_cell_content {S : Singletons}
    {E : Env} {s s' : ParserState} {bytes : List UInt8}
    {nchars maxchar : Nat} {o : ObjId} {id : AllocId}
    (h : ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o)
    (hframe : M1ParserFrame id s) :
    s'.mem.cells id = s.mem.cells id := by
  rcases h with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, himg, h14, h15, h16, h17, h18, h19, h20, hrecv⟩
  exact ParserStringWriteImage_preserves_cell_content himg hframe.protected.cells

theorem ParserNewUnicodeFromCodesOk_preserves_cell_content {S : Singletons}
    {E : Env} {s s' : ParserState} {codes : List Nat}
    {nchars maxchar : Nat} {o : ObjId} {id : AllocId}
    (h : ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o)
    (hframe : M1ParserFrame id s) :
    s'.mem.cells id = s.mem.cells id := by
  rcases h with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19, h20,
    h21, h22, h23, hrecv⟩
  exact ParserStringWriteImage_preserves_cell_content himg hframe.protected.cells

/-- Cell-content preservation of the `ParserStringEffects` operations. -/
structure ParserStringEffectsCellContent {S : Singletons}
    (e : ParserStringEffects S) (id : AllocId) : Prop where
  newAscii_ok : ∀ {s s' : ParserState} {o : ObjId} {bytes : List UInt8},
    M1ParserFrame id s →
    e.newAscii s bytes = .ok (s', o) → s'.mem.cells id = s.mem.cells id
  newUnicodeKnown_ok : ∀ {s s' : ParserState} {o : ObjId}
    {bytes : List UInt8} {nchars maxchar : Nat},
    M1ParserFrame id s →
    e.newUnicodeKnown s bytes nchars maxchar = .ok (s', o) →
      s'.mem.cells id = s.mem.cells id
  newUnicodeFromCodes_ok : ∀ {s s' : ParserState} {o : ObjId}
    {codes : List Nat} {nchars maxchar : Nat},
    M1ParserFrame id s →
    e.newUnicodeFromCodes s codes nchars maxchar = .ok (s', o) →
      s'.mem.cells id = s.mem.cells id
  pushBuilt : ∀ {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}, M1ParserFrame id s →
    e.pushBuilt s built = (s', r) → s'.mem.cells id = s.mem.cells id
  pushCached : ∀ {s s' : ParserState} {obj : ObjId}
    {r : Except Fail Unit}, M1ParserFrame id s →
    e.pushCached s obj = (s', r) → s'.mem.cells id = s.mem.cells id
  rememberKey : ∀ s bytes len obj, M1ParserFrame id s →
    (e.rememberKey s bytes len obj).mem.cells id = s.mem.cells id
  cacheLookup : ∀ s bytes len, M1ParserFrame id s →
    (e.cacheLookup s bytes len).2.mem.cells id = s.mem.cells id
  cacheStore : ∀ s bytes len obj, M1ParserFrame id s →
    (e.cacheStore s bytes len obj).mem.cells id = s.mem.cells id

theorem sourceStringEffects_cellContent {S : Singletons}
    {A : AllocOp} {E : Env} (hA : A.Admissible) {id : AllocId} :
    ParserStringEffectsCellContent (sourceStringEffects S A E) id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s' o bytes hframe h
    have h' : chooseEffectCall (fun s' o =>
        ParserNewAsciiStringOk S E s s' bytes o) s = .ok (s', o) := by
      simpa [sourceStringEffects] using h
    have hok := chooseEffectCall_ok_exists h'
    exact ParserNewAsciiStringOk_preserves_cell_content hok hframe
  · intro s s' o bytes nchars maxchar hframe h
    have h' : chooseEffectCall (fun s' o =>
        ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o) s =
        .ok (s', o) := by
      simpa [sourceStringEffects] using h
    have hok := chooseEffectCall_ok_exists h'
    exact ParserNewUnicodeKnownOk_preserves_cell_content hok hframe
  · intro s s' o codes nchars maxchar hframe h
    have h' : chooseEffectCall (fun s' o =>
        ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o) s =
        .ok (s', o) := by
      simpa [sourceStringEffects] using h
    have hok := chooseEffectCall_ok_exists h'
    exact ParserNewUnicodeFromCodesOk_preserves_cell_content hok hframe
  · intro s s' built r hframe h
    dsimp only [sourceStringEffects] at h
    unfold sinkPushBuiltCall at h
    cases hden : FusedPushBuiltDenotes A E s.mem s.snk built with
    | ok st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushBuiltDenotes_preserves_cells_ok hA
          (hframe : M1Frame id s.mem s.snk) hden
    | error e st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushBuiltDenotes_preserves_cells_error
          (hframe : M1Frame id s.mem s.snk) hden
  · intro s s' obj r hframe h
    dsimp only [sourceStringEffects] at h
    unfold sinkPushCachedCall at h
    cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
    | ok st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushCachedDenotes_preserves_cells_ok hA
          (hframe : M1Frame id s.mem s.snk) hden
    | error e st' m' =>
        simp only [hden] at h
        injection h with hs' _
        rw [← hs']
        exact FusedPushCachedDenotes_preserves_cells_error
          (hframe : M1Frame id s.mem s.snk) hden
  · intro s bytes len obj hframe
    dsimp only [sourceStringEffects]
    exact parserRememberKeyInv_preserves_cell_content hA hframe bytes len obj
  · intro s bytes len hframe
    dsimp only [sourceStringEffects]
    unfold keyCacheLookupInv
    rfl
  · intro s bytes len obj hframe
    dsimp only [sourceStringEffects]

end Zjson.ParserProof.FusedRefinement
