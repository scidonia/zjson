/-
Source-level deinit contract for the fused builder receiver:

* `Fused.deinit` (`python/src/zigolean_dom.zig` lines 1551-1569),
* its `freeSlice` helper (lines 168-170), and
* `Scratch.deinit` (lines 216-220).

The module pins those three inclusive source slices at elaboration time,
models the source deinit order (release the stack range, release the root,
release each key-cache slot in order, free the heap stack and key-cache
cells, run `Scratch.deinit`, reset the stack and clear the heap marker), and
proves the memory, reference-count, ownership, and receiver-state contract.
Source deinit leaves `frames`, `pending`, `cache_enabled` and `refs.cache`
untouched.
-/
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.MemoryBridge.FusedControlContracts
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.MemoryBridge.FusedCacheContracts
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.LocalAlloc
import Zjson.MemoryBridge.ReleaseInline

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source pins -/

private def deinitJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ deinitJoinLines xs

private def deinitSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (deinitJoinLines seg) else none

def fusedDeinitSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("Fused.deinit", "python/src/zigolean_dom.zig", 1551, 1569,
      "    pub fn deinit(self: *Fused) void {\n        self.releaseRange(0, self.stack_len);\n        self.stack_len = 0;\n        if (self.root) |r| {\n            release(r);\n            self.root = null;\n        }\n        if (self.on_heap) freeSlice(?*PyObject, self.stack);\n        if (self.key_cache) |cache| {\n            for (&cache.slots) |*maybe| {\n                if (maybe.*) |entry| release(entry.obj);\n            }\n            freeSlice(KeyCache, cache[0..1]);\n            self.key_cache = null;\n        }\n        self.scratch.deinit();\n        self.stack = @constCast(&[_]?*PyObject{});\n        self.on_heap = false;\n    }")
  , ("freeSlice", "python/src/zigolean_dom.zig", 168, 170,
      "fn freeSlice(comptime T: type, s: []T) void {\n    if (s.len != 0) free(@ptrCast(s.ptr));\n}")
  , ("Scratch.deinit", "python/src/zigolean_dom.zig", 216, 220,
      "    pub fn deinit(self: *Scratch) void {\n        if (self.ptr) |p| free(p);\n        self.ptr = null;\n        self.cap = 0;\n    }")
  ]

#eval do
  for entry in fusedDeinitSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match deinitSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Fused deinit source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Fused deinit source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Fused deinit source slice texts: {fusedDeinitSourceSliceTexts.length} rows, all exact inclusive line texts match"

theorem fusedDeinitSourceSliceTexts_length :
    fusedDeinitSourceSliceTexts.length = 3 := by
  decide

/-! ## Source-order deinit model -/

/-- Source `if (self.on_heap) freeSlice(?*PyObject, self.stack);`: free the
heap stack cell when the stack is heap-resident and its pointer is present. -/
def freeStackMem (st : FusedDomState) (m : Mem) : Mem :=
  if st.base.onHeap then
    match st.stackPtr with | some p => rawFree m p | none => m
  else m

/-- Source `if (self.key_cache) |cache| { ... freeSlice(KeyCache, cache[0..1]); }`:
free the key-cache cell when a cache is present and its pointer is recorded. -/
def freeCacheMem (st : FusedDomState) (m : Mem) : Mem :=
  match st.base.keyCache with
  | some _ => match st.cachePtr with | some p => rawFree m p | none => m
  | none => m

/-- The full source-order `Fused.deinit` transition: free the heap stack and
key-cache cells, run `Scratch.deinit`, release every tracked stack, root and
key-cache occurrence once in source order, reset the active stack to the empty
inline slice, and clear the root, key cache, heap marker and allocation
pointers.  `frames`, `pending`, `cacheEnabled` and `refs.cache` are left
untouched. -/
def FusedDeinitDenotes (m : Mem) (st : FusedDomState) :
    FusedDomState × Mem :=
  let m1 := freeStackMem st m
  let m2 := freeCacheMem st m1
  let (scratch', m3) := scratchDeinit m2 st.base.scratch
  let refs' := { st.base.refs with
      inv := releaseOneAll st.base.refs.inv st.deinitIds
      stack := []
      root := none }
  let base' := { st.base with
      refs := refs'
      stackCap := 0
      onHeap := false
      scratch := scratch'
      keyCache := none }
  ({ st with base := base', stackPtr := none, cachePtr := none }, m3)

/-! ## Local helper lemmas -/

private theorem rawFree_cells_kill {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hborrows : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false) :
    (rawFree m p).cells p.prov.id = none := by
  have hfree := rawFree_of_cell hc hgen hown hrefs hborrows hoff hborp
  rw [hfree.2]
  exact Mem.free_kills hfree.1

private theorem rawFree_cells_other {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hborrows : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false) {id : AllocId}
    (hne : id ≠ p.prov.id) :
    (rawFree m p).cells id = m.cells id := by
  have hfree := rawFree_of_cell hc hgen hown hrefs hborrows hoff hborp
  rw [hfree.2]
  exact Mem.free_other hfree.1 hne

private theorem rawFree_wf' {m : Mem} {p : Ptr} {c : Cell}
    (hwf : m.WF)
    (hc : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hown : c.owner = .zig) (hrefs : c.refs = 0) (hborrows : c.borrows = 0)
    (hoff : p.offset = 0) (hborp : p.borrowed = false) :
    (rawFree m p).WF := by
  have hfree := rawFree_of_cell hc hgen hown hrefs hborrows hoff hborp
  rw [hfree.2]
  exact Mem.free_wf hwf hfree.1

private theorem scratchWF_of_cells_eq {s : ScratchState} {m m' : Mem}
    (h : s.WF m)
    (hcell : ∀ p : Ptr, s.ptr = some p → ∀ c : Cell,
      m.cells p.prov.id = some c → m'.cells p.prov.id = some c) :
    s.WF m' := by
  unfold ScratchState.WF at h ⊢
  cases hs : s.ptr with
  | none => simpa [hs] using h
  | some p =>
      simp only [hs] at h ⊢
      obtain ⟨hge, hmax, hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext,
        hrefs, hbors⟩ := h
      exact ⟨hge, hmax, hoff, hwid, hcon, hbor, c, hcell p hs c hc, hgen, hown,
        hext, hrefs, hbors⟩

/-! ## Contract C2 — `Fused.deinit` -/

theorem Fused_deinit_contract {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st)
    (hrel : ∀ o ∈ st.deinitIds, o ∉ st.base.refs.inv.errRefs)
    (hword : ∀ o ∈ st.deinitIds, ∀ c : HeapObject,
      st.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c) :
    let out := FusedDeinitDenotes m st
    let st' := out.1
    let m' := out.2
    m'.WF ∧
    st'.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
    Invocation.MultiSafe S st'.base.refs.inv ∧
    (∀ o, st'.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o - st.deinitIds.occurs o) ∧
    st'.base.refs.stack = [] ∧ st'.base.refs.root = none ∧
    st'.base.refs.cache = st.base.refs.cache ∧
    st'.base.stackCap = 0 ∧ st'.base.onHeap = false ∧
    st'.base.keyCache = none ∧ st'.base.scratch = ScratchState.empty ∧
    st'.stackPtr = none ∧ st'.cachePtr = none ∧
    st'.base.frames = st.base.frames ∧
    st'.base.pending = st.base.pending ∧
    st'.base.cacheEnabled = st.base.cacheEnabled ∧
    (∀ p, st.base.onHeap = true → st.stackPtr = some p →
      m'.cells p.prov.id = none) ∧
    (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
      m'.cells p.prov.id = none) ∧
    (∀ q, st.base.scratch.ptr = some q → m'.cells q.prov.id = none) ∧
    (∀ id : AllocId,
      (∀ p, st.base.onHeap = true → st.stackPtr = some p →
        id ≠ p.prov.id) →
      (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
        id ≠ p.prov.id) →
      (∀ q, st.base.scratch.ptr = some q → id ≠ q.prov.id) →
      m'.cells id = m.cells id) ∧
    FusedRefs.Valid S st'.base.refs ∧
    (st.base.frames.all (fun f => f.start = 0) → FusedDomInv S m' st') := by
  let m1 := freeStackMem st m
  let m2 := freeCacheMem st m1
  let sd := scratchDeinit m2 st.base.scratch
  let scratch' : ScratchState := sd.1
  let m3 : Mem := sd.2
  let refs' : FusedRefs :=
    { st.base.refs with
      inv := releaseOneAll st.base.refs.inv st.deinitIds
      stack := []
      root := none }
  let base' : FusedBuilderState :=
    { st.base with
      refs := refs'
      stackCap := 0
      onHeap := false
      scratch := scratch'
      keyCache := none }
  let st' : FusedDomState :=
    { st with base := base', stackPtr := none, cachePtr := none }
  change m3.WF ∧
    st'.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
    Invocation.MultiSafe S st'.base.refs.inv ∧
    (∀ o, st'.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o - st.deinitIds.occurs o) ∧
    st'.base.refs.stack = [] ∧ st'.base.refs.root = none ∧
    st'.base.refs.cache = st.base.refs.cache ∧
    st'.base.stackCap = 0 ∧ st'.base.onHeap = false ∧
    st'.base.keyCache = none ∧ st'.base.scratch = ScratchState.empty ∧
    st'.stackPtr = none ∧ st'.cachePtr = none ∧
    st'.base.frames = st.base.frames ∧
    st'.base.pending = st.base.pending ∧
    st'.base.cacheEnabled = st.base.cacheEnabled ∧
    (∀ p, st.base.onHeap = true → st.stackPtr = some p →
      m3.cells p.prov.id = none) ∧
    (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
      m3.cells p.prov.id = none) ∧
    (∀ q, st.base.scratch.ptr = some q → m3.cells q.prov.id = none) ∧
    (∀ id : AllocId,
      (∀ p, st.base.onHeap = true → st.stackPtr = some p →
        id ≠ p.prov.id) →
      (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
        id ≠ p.prov.id) →
      (∀ q, st.base.scratch.ptr = some q → id ≠ q.prov.id) →
      m3.cells id = m.cells id) ∧
    FusedRefs.Valid S st'.base.refs ∧
    (st.base.frames.all (fun f => f.start = 0) → FusedDomInv S m3 st')
  have hwf : m.WF := hst.wf
  -- Stack free step.
  have hstackFacts :
      (∀ p, st.base.onHeap = true → st.stackPtr = some p →
        m1.cells p.prov.id = none) ∧
      (∀ id, (∀ p, st.base.onHeap = true → st.stackPtr = some p →
        id ≠ p.prov.id) → m1.cells id = m.cells id) ∧
      m1.WF := by
    by_cases hon : st.base.onHeap = true
    · obtain ⟨_hcap, p, hsp, hcell⟩ := hst.heapStack hon
      obtain ⟨hoff, _hwid, _hcon, hborp, c, hc, hgen, hown, _hext, hrefs,
        hbors, _hread⟩ := hcell
      have hm1eq : m1 = rawFree m p := by
        simp [m1, freeStackMem, hon, hsp]
      refine ⟨?_, ?_, ?_⟩
      · intro q hq hsq
        have hqp : q = p := by
          have hs : some q = some p := by rw [← hsq, hsp]
          exact Option.some.inj hs
        subst hqp
        rw [hm1eq]
        exact rawFree_cells_kill hc hgen hown hrefs hbors hoff hborp
      · intro id hid
        rw [hm1eq]
        exact rawFree_cells_other hc hgen hown hrefs hbors hoff hborp
          (hid p hon hsp)
      · rw [hm1eq]
        exact rawFree_wf' hwf hc hgen hown hrefs hbors hoff hborp
    · have honF : st.base.onHeap = false := by
        cases h : st.base.onHeap <;> simp_all
      have hm1eq : m1 = m := by simp [m1, freeStackMem, honF]
      refine ⟨?_, ?_, ?_⟩
      · intro q hq _
        rw [honF] at hq
        cases hq
      · intro id _
        rw [hm1eq]
      · rw [hm1eq]
        exact hwf
  -- Cache free step.
  have hcacheFacts :
      (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
        m2.cells p.prov.id = none) ∧
      (∀ id, (∀ p, st.base.onHeap = true → st.stackPtr = some p →
        id ≠ p.prov.id) →
        (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
          id ≠ p.prov.id) →
        m2.cells id = m.cells id) ∧
      m2.WF ∧
      (∀ id, m1.cells id = none →
        (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
          id ≠ p.prov.id) → m2.cells id = none) := by
    cases hk : st.base.keyCache with
    | none =>
        have hm2eq : m2 = m1 := by simp [m2, freeCacheMem, hk]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p hp _
          exact False.elim (hp rfl)
        · intro id hstack _
          rw [hm2eq]
          exact hstackFacts.2.1 id hstack
        · rw [hm2eq]
          exact hstackFacts.2.2
        · intro id hnone _
          rw [hm2eq]
          exact hnone
    | some kc =>
        obtain ⟨cp, hcp, hcellc⟩ := hst.cachePtrInv.2 kc hk
        obtain ⟨hoff, _hwid, _hcon, hbor, _hpos, c, hc, hgen, hown, _hext,
          hrefs, hbors⟩ := hcellc
        have hneStack : ∀ p, st.base.onHeap = true → st.stackPtr = some p →
            cp.prov.id ≠ p.prov.id := by
          intro p hon hsp
          exact (hst.stackCacheDistinct p cp hsp hcp).symm
        have hc1 : m1.cells cp.prov.id = some c := by
          rw [hstackFacts.2.1 cp.prov.id hneStack]
          exact hc
        have hm2eq : m2 = rawFree m1 cp := by
          simp [m2, freeCacheMem, hk, hcp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q hq hsq
          have hqp : q = cp := by
            have hs : some q = some cp := by rw [← hsq, hcp]
            exact Option.some.inj hs
          subst hqp
          rw [hm2eq]
          exact rawFree_cells_kill hc1 hgen hown hrefs hbors hoff hbor
        · intro id hstack hcache
          rw [hm2eq]
          rw [rawFree_cells_other hc1 hgen hown hrefs hbors hoff hbor
            (hcache cp (by simp) hcp)]
          exact hstackFacts.2.1 id hstack
        · rw [hm2eq]
          exact rawFree_wf' hstackFacts.2.2 hc1 hgen hown hrefs hbors hoff hbor
        · intro id hnone hcache
          rw [hm2eq]
          rw [rawFree_cells_other hc1 hgen hown hrefs hbors hoff hbor
            (hcache cp (by simp) hcp)]
          exact hnone
  -- Scratch well-formedness carried across the two frees.
  have hscratchWF2 : st.base.scratch.WF m2 := by
    apply scratchWF_of_cells_eq (h := hst.valid.2.2.2.2.2.1)
    intro q hsq c hc
    have hneStack : ∀ p, st.base.onHeap = true → st.stackPtr = some p →
        q.prov.id ≠ p.prov.id := by
      intro p hon hsp
      exact (hst.stackScratchDistinct p q hsp hsq).symm
    have hneCache : ∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
        q.prov.id ≠ p.prov.id := by
      intro p hk hcp
      exact (hst.cacheScratchDistinct p q hcp hsq).symm
    rw [hcacheFacts.2.1 q.prov.id hneStack hneCache]
    exact hc
  have hsd : scratchDeinit m2 st.base.scratch = (scratch', m3) := rfl
  have hsdSpec := scratchDeinit_spec (m := m2) (s := st.base.scratch)
    (s' := scratch') (m' := m3) hcacheFacts.2.2.1 hscratchWF2 hsd
  obtain ⟨hm3wf, hscratchEq, hscratchEmptyWF, hscratchCase⟩ := hsdSpec
  -- Scratch free step: killed and framed cells.
  have hscratchFacts :
      (∀ q, st.base.scratch.ptr = some q → m3.cells q.prov.id = none) ∧
      (∀ id, (∀ q, st.base.scratch.ptr = some q → id ≠ q.prov.id) →
        m3.cells id = m2.cells id) := by
    cases hs : st.base.scratch.ptr with
    | none =>
        have hc := hscratchCase
        simp only [hs] at hc
        obtain ⟨hm3eq, _⟩ := hc
        refine ⟨?_, ?_⟩
        · intro q hq
          cases hq
        · intro id _
          rw [hm3eq]
    | some q0 =>
        have hc := hscratchCase
        simp only [hs] at hc
        obtain ⟨_hcap, _hcell, hkill, hother⟩ := hc
        refine ⟨?_, ?_⟩
        · intro q hq
          have hqeq : q = q0 := (Option.some.inj hq).symm
          subst hqeq
          exact hkill
        · intro id hdist
          exact hother id (hdist q0 rfl)
  -- Final cell kills after all three frees.
  have hstackKillFinal : ∀ p, st.base.onHeap = true → st.stackPtr = some p →
      m3.cells p.prov.id = none := by
    intro p hon hsp
    have hkill1 := hstackFacts.1 p hon hsp
    have hkill2 : m2.cells p.prov.id = none := by
      apply hcacheFacts.2.2.2 p.prov.id hkill1
      intro cp hk hcp
      exact hst.stackCacheDistinct p cp hsp hcp
    rw [hscratchFacts.2 p.prov.id ?_]
    · exact hkill2
    · intro q hq
      exact hst.stackScratchDistinct p q hsp hq
  have hcacheKillFinal : ∀ p, st.base.keyCache ≠ none → st.cachePtr = some p →
      m3.cells p.prov.id = none := by
    intro p hk hcp
    have hkill2 := hcacheFacts.1 p hk hcp
    rw [hscratchFacts.2 p.prov.id ?_]
    · exact hkill2
    · intro q hq
      exact hst.cacheScratchDistinct p q hcp hq
  have hscratchKillFinal : ∀ q, st.base.scratch.ptr = some q →
      m3.cells q.prov.id = none := hscratchFacts.1
  have hfinalFrame : ∀ id : AllocId,
      (∀ p, st.base.onHeap = true → st.stackPtr = some p → id ≠ p.prov.id) →
      (∀ p, st.base.keyCache ≠ none → st.cachePtr = some p → id ≠ p.prov.id) →
      (∀ q, st.base.scratch.ptr = some q → id ≠ q.prov.id) →
      m3.cells id = m.cells id := by
    intro id hstack hcache hscratch
    rw [hscratchFacts.2 id hscratch]
    exact hcacheFacts.2.1 id hstack hcache
  -- Reference release over the deinit ids.
  have hcount : ∀ o, st.deinitIds.occurs o ≤ st.base.refs.inv.owned.occurs o := by
    intro o
    have hb := hst.trackedBound o
    simpa [FusedDomState.deinitIds, FusedDomState.trackedOccurs] using hb
  have hrelease := releaseOneAll_multiSafe (S := S) (s := st.base.refs.inv)
    (ids := st.deinitIds) hst.valid.1.1 hcount hrel
  have hrefsValid : FusedRefs.Valid S refs' := by
    refine ⟨hrelease.1, ?_⟩
    unfold FusedRefs.OwnedBound
    intro o
    have hcacheNil : st.base.refs.cache = [] := hst.refsCacheEmpty
    change st.base.refs.cache.occurs o +
      (refs'.stack.filterMap id).occurs o +
      rootOccurs refs'.root o ≤ refs'.inv.owned.occurs o
    have hstackNil : (refs'.stack.filterMap id).occurs o = 0 := by
      simp [refs', List.occurs]
    have hrootNil : rootOccurs refs'.root o = 0 := by
      simp [refs', rootOccurs, List.occurs]
    rw [hcacheNil, hstackNil, hrootNil]
    simp [List.occurs]
  refine ⟨hm3wf, rfl, hrelease.1, hrelease.2.1, rfl, rfl, rfl, rfl, rfl, rfl,
    hscratchEq, rfl, rfl, rfl, rfl, rfl, hstackKillFinal, hcacheKillFinal,
    hscratchKillFinal, hfinalFrame, hrefsValid, ?_⟩
  intro hallZero
  refine ⟨hm3wf, ?_, hst.framesOrdered, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hrefsValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ([] : List (Option ObjId)).length ≤ 0
      decide
    · show (0 : Nat) ≤ maxUsize
      exact Nat.zero_le _
    · simpa [st', base'] using hst.valid.2.2.2.1
    · intro f hf
      have hmem : f ∈ st.base.frames := by simpa [st', base'] using hf
      have hdec : decide (f.start = 0) = true := List.all_eq_true.mp hallZero f hmem
      have hstart : f.start = 0 := of_decide_eq_true hdec
      show f.start ≤ ([] : List (Option ObjId)).length
      simp [hstart]
    · simpa [st', base'] using hscratchEmptyWF
    · intro kc hkc
      change none = some kc at hkc
      cases hkc
  · intro hon
    have hon' : st'.base.onHeap = false := rfl
    rw [hon'] at hon
    cases hon
  · intro _
    exact ⟨rfl, Or.inl rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [st', base']
    · intro kc hkc
      change none = some kc at hkc
      cases hkc
  · simpa [st', base', refs'] using hst.refsCacheEmpty
  · intro o
    show st'.trackedOccurs o ≤ st'.base.refs.inv.owned.occurs o
    have hzero : st'.trackedOccurs o = 0 := by
      simp [FusedDomState.trackedOccurs, FusedDomState.trackedIds,
        st', base', refs', FusedRefs.stackIds, rootOccurs, List.occurs]
    rw [hzero]
    exact Nat.zero_le _
  · intro sp cp hsp _
    change none = some sp at hsp
    cases hsp
  · intro sp q hsp _
    change none = some sp at hsp
    cases hsp
  · intro cp q hcp _
    change none = some cp at hcp
    cases hcp

/-! ## Non-vacuity witnesses -/

private theorem deinitReplicateLength {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem deinitReplicateNoneFilterMapId (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem deinitReplicateNoneFilterMapObj (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap
      (fun s => Option.map KeyEntry.obj s) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private def deinitInv : Invocation :=
  ((sampleInvocation.acquire 5).acquire 3).acquire 3

private theorem deinitInv_multiSafe :
    Invocation.MultiSafe sampleSingletons deinitInv := by
  have h0 : Invocation.MultiSafe sampleSingletons sampleInvocation :=
    (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe
  have h1 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := sampleInvocation) (o := 5) h0
    (by decide : sampleInvocation.heap.live 5 = true)
  have h2 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := sampleInvocation.acquire 5) (o := 3) h1
    (by decide : (sampleInvocation.acquire 5).heap.live 3 = true)
  have h3 := Invocation.acquire_multiSafe (S := sampleSingletons)
    (s := (sampleInvocation.acquire 5).acquire 3) (o := 3) h2
    (by decide : ((sampleInvocation.acquire 5).acquire 3).heap.live 3 = true)
  exact h3

private theorem deinitInv_owned :
    deinitInv.owned = [3, 3, 5, 3] := by
  simp [deinitInv, Invocation.acquire, sampleInvocation]

private theorem deinitInv_owned_occurs3 : deinitInv.owned.occurs 3 = 3 := by
  rw [deinitInv_owned]
  decide

private theorem deinitInv_owned_occurs5 : deinitInv.owned.occurs 5 = 1 := by
  rw [deinitInv_owned]
  decide

private def deinitKeyCache : KeyCacheState :=
  { slots := some ({ obj := 3 } : KeyEntry) :: List.replicate 511 none
    used := 1
    missStreak := 0
    disabled := false }

private theorem deinitKeyCache_ids : deinitKeyCache.ids = [3] := by
  unfold KeyCacheState.ids deinitKeyCache
  have hcons :
      (some ({ obj := 3 } : KeyEntry) :: List.replicate 511 (none : Option KeyEntry)).filterMap
        (fun s => Option.map KeyEntry.obj s) =
      [3] ++ (List.replicate 511 (none : Option KeyEntry)).filterMap
        (fun s => Option.map KeyEntry.obj s) := rfl
  rw [hcons, deinitReplicateNoneFilterMapObj]
  rfl

private theorem deinitKeyCache_occupied : deinitKeyCache.occupied = 1 := by
  unfold KeyCacheState.occupied deinitKeyCache
  have hcons :
      ((some ({ obj := 3 } : KeyEntry) : Option KeyEntry) ::
          List.replicate 511 none).filterMap id =
      ({ obj := 3 } : KeyEntry) ::
        (List.replicate 511 (none : Option KeyEntry)).filterMap id := rfl
  have hf :
      ((some ({ obj := 3 } : KeyEntry) : Option KeyEntry) ::
          List.replicate 511 none).filterMap id = [({ obj := 3 } : KeyEntry)] := by
    rw [hcons, deinitReplicateNoneFilterMapId]
  rw [hf]
  rfl

private theorem deinitKeyCache_inv :
    KeyCacheState.Inv deinitInv deinitKeyCache := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (some ({ obj := 3 } : KeyEntry) :: List.replicate 511
      (none : Option KeyEntry)).length = keyCacheSlots
    rw [List.length_cons, deinitReplicateLength]
    decide
  · show (1 : Nat) ≤ keyCacheMaxLoad
    decide
  · show (1 : Nat) ≤ (some ({ obj := 3 } : KeyEntry) ::
      List.replicate 511 (none : Option KeyEntry)).length
    rw [List.length_cons, deinitReplicateLength]
    decide
  · rw [deinitKeyCache_occupied]
    rfl
  · unfold KeyCacheState.OwnedBound
    intro o
    rw [deinitKeyCache_ids]
    by_cases h : (3 : ObjId) = o
    · rw [← h]
      show ([3] : List ObjId).occurs 3 ≤ deinitInv.owned.occurs 3
      rw [deinitInv_owned_occurs3]
      decide
    · show ([3] : List ObjId).occurs o ≤ deinitInv.owned.occurs o
      simp [List.occurs, h]

private def deinitCell (extent : Nat) : Cell :=
  { gen := 0
    extent := extent
    bytes := fun _ => 0
    init := fun _ => true
    refs := 0
    borrows := 0
    owner := .zig }

private def deinitMem : Mem :=
  { cells := fun id =>
      if id = 0 then some (deinitCell 32)
      else if id = 1 then some (deinitCell 16)
      else if id = 2 then some (deinitCell 256)
      else if id = 3 then some (deinitCell 8)
      else none
    gens := fun _ => 0
    nextId := 4
    freeList := [] }

private theorem deinitMem_wf : deinitMem.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [deinitMem]
  · intro id hid
    simp [deinitMem] at hid
  · intro id c hc
    by_cases h0 : id = 0
    · subst id
      simp [deinitMem] at hc
      cases hc
      rfl
    · by_cases h1 : id = 1
      · subst id
        simp [h0, deinitMem] at hc
        cases hc
        rfl
      · by_cases h2 : id = 2
        · subst id
          simp [h0, h1, deinitMem] at hc
          cases hc
          rfl
        · by_cases h3 : id = 3
          · subst id
            simp [h0, h1, h2, deinitMem] at hc
            cases hc
            rfl
          · simp [deinitMem, h0, h1, h2, h3] at hc
  · intro id hid
    simp [deinitMem] at hid
  · intro id hne
    by_cases h0 : id = 0
    · subst id; decide
    · by_cases h1 : id = 1
      · subst id; decide
      · by_cases h2 : id = 2
        · subst id; decide
        · by_cases h3 : id = 3
          · subst id; decide
          · simp [deinitMem, h0, h1, h2, h3] at hne
  · intro id hge
    have hge' : 4 ≤ id := by simpa [deinitMem] using hge
    have h0 : id ≠ 0 := by omega
    have h1 : id ≠ 1 := by omega
    have h2 : id ≠ 2 := by omega
    have h3 : id ≠ 3 := by omega
    simp [deinitMem, h0, h1, h2, h3]

private def deinitStackPtr : Ptr :=
  { prov := { id := 0, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

private def deinitCachePtr : Ptr :=
  { prov := { id := 1, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

private def deinitScratchPtr : Ptr :=
  { prov := { id := 2, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

private def deinitHeapState : FusedDomState :=
  { base :=
      { refs :=
          { inv := deinitInv, cache := [],
            stack := [some 3, some 5], root := some 3 }
        stackCap := 4
        onHeap := true
        frames := []
        pending := none
        scratch := { ptr := some deinitScratchPtr, cap := 256 }
        keyCache := some deinitKeyCache
        cacheEnabled := true }
    stackPtr := some deinitStackPtr
    cachePtr := some deinitCachePtr
    cacheElemSize := 16 }

private theorem deinitHeapState_trackedIds :
    deinitHeapState.trackedIds = [3, 5, 3, 3] := by
  simp [deinitHeapState, FusedDomState.trackedIds, FusedRefs.stackIds,
    deinitKeyCache_ids]

private theorem deinitHeapState_deinitIds :
    deinitHeapState.deinitIds = [3, 5, 3, 3] :=
  deinitHeapState_trackedIds

private theorem deinitHeapState_deinitIds_occurs3 :
    deinitHeapState.deinitIds.occurs 3 = 3 := by
  rw [deinitHeapState_deinitIds]
  decide

private theorem deinitHeapState_deinitIds_occurs5 :
    deinitHeapState.deinitIds.occurs 5 = 1 := by
  rw [deinitHeapState_deinitIds]
  decide

private theorem deinitHeapState_trackedBound (o : ObjId) :
    deinitHeapState.trackedOccurs o ≤ deinitInv.owned.occurs o := by
  unfold FusedDomState.trackedOccurs
  rw [deinitHeapState_trackedIds, deinitInv_owned]
  by_cases h3 : o = 3
  · subst o
    decide
  · by_cases h5 : o = 5
    · subst o
      decide
    · have h3' : ¬ (3 : ObjId) = o := fun hh => h3 hh.symm
      have h5' : ¬ (5 : ObjId) = o := fun hh => h5 hh.symm
      simp [List.occurs, h3', h5']

private theorem deinitStackCell :
    FusedDomStackCell deinitHeapState deinitStackPtr deinitMem := by
  refine ⟨rfl, rfl, rfl, rfl, deinitCell 32, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · simp [deinitMem, deinitStackPtr]
  · simp [deinitHeapState, deinitCell, fusedStackElemSize]
  · intro j hj
    have hj' : j < 16 := by
      simpa [deinitHeapState, fusedStackElemSize] using hj
    refine ⟨deinitCell 32, ?_, rfl, ?_, ?_⟩
    · simp [deinitMem, deinitStackPtr]
    · show deinitStackPtr.offset + j * deinitStackPtr.width +
          deinitStackPtr.width ≤ (deinitCell 32).extent
      simp [deinitStackPtr, deinitCell]
      omega
    · intro k hk
      simp [deinitCell, deinitStackPtr]

private theorem deinitCacheCell :
    FusedDomCacheCell deinitHeapState deinitCachePtr deinitMem := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, deinitCell 16, ?_, rfl, rfl, rfl,
    rfl, rfl⟩
  simp [deinitMem, deinitCachePtr]

private theorem deinitScratchWF :
    deinitHeapState.base.scratch.WF deinitMem := by
  unfold ScratchState.WF
  simp only [deinitHeapState, deinitScratchPtr]
  refine ⟨by decide, by decide, trivial, trivial, trivial, trivial, deinitCell 256, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  simp [deinitMem, deinitScratchPtr]

private theorem deinitHeapRefsBound (o : ObjId) :
    deinitHeapState.base.refs.cache.occurs o +
        deinitHeapState.base.refs.stackIds.occurs o +
        rootOccurs deinitHeapState.base.refs.root o ≤
      deinitInv.owned.occurs o := by
  have hcache : deinitHeapState.base.refs.cache = [] := rfl
  have hstack : deinitHeapState.base.refs.stackIds = [3, 5] := rfl
  have hroot : deinitHeapState.base.refs.root = some 3 := rfl
  have hown : deinitInv.owned = [3, 3, 5, 3] := deinitInv_owned
  rw [hcache, hstack, hroot, hown]
  by_cases h3 : o = 3
  · subst o
    simp [rootOccurs, List.occurs]
  · by_cases h5 : o = 5
    · subst o
      have h3' : ¬ (3 : ObjId) = 5 := by decide
      simp [rootOccurs, List.occurs, h3']
    · have h3' : ¬ (3 : ObjId) = o := fun hh => h3 hh.symm
      have h5' : ¬ (5 : ObjId) = o := fun hh => h5 hh.symm
      simp [rootOccurs, List.occurs, h3, h5, h3', h5']

private theorem deinitHeapValid :
    FusedBuilderValid sampleSingletons deinitMem deinitHeapState.base := by
  refine ⟨⟨deinitInv_multiSafe, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold FusedRefs.OwnedBound
    intro o
    exact deinitHeapRefsBound o
  · show ([some 3, some 5] : List (Option ObjId)).length ≤ 4
    decide
  · show (4 : Nat) ≤ maxUsize
    decide
  · show (0 : Nat) ≤ maxFrames
    decide
  · intro f hf
    simp [deinitHeapState, List.mem_cons, List.not_mem_nil] at hf
  · show deinitHeapState.base.scratch.WF deinitMem
    exact deinitScratchWF
  · intro kc hkc
    have hkc' : some deinitKeyCache = some kc := by
      simpa [deinitHeapState] using hkc
    have hkcEq : kc = deinitKeyCache := (Option.some.inj hkc').symm
    subst hkcEq
    exact deinitKeyCache_inv

private theorem deinitHeapInv :
    FusedDomInv sampleSingletons deinitMem deinitHeapState := by
  refine ⟨deinitMem_wf, deinitHeapValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [deinitHeapState]
  · intro hon
    exact ⟨by decide, ⟨deinitStackPtr, rfl, deinitStackCell⟩⟩
  · intro hon
    simp [deinitHeapState] at hon
  · refine ⟨?_, ?_⟩
    · simp [deinitHeapState]
    · intro kc hkc
      have hkc' : some deinitKeyCache = some kc := by
        simpa [deinitHeapState] using hkc
      have hkcEq : kc = deinitKeyCache := (Option.some.inj hkc').symm
      subst hkcEq
      exact ⟨deinitCachePtr, rfl, deinitCacheCell⟩
  · rfl
  · intro o
    exact deinitHeapState_trackedBound o
  · intro sp cp hsp hcp
    have hsp' : deinitStackPtr = sp := by simpa [deinitHeapState] using hsp
    have hcp' : deinitCachePtr = cp := by simpa [deinitHeapState] using hcp
    rw [← hsp', ← hcp']
    simp [deinitStackPtr, deinitCachePtr]
  · intro sp q hsp hq
    have hsp' : deinitStackPtr = sp := by simpa [deinitHeapState] using hsp
    have hq' : deinitScratchPtr = q := by
      have hq0 : some deinitScratchPtr = some q := by
        simpa [deinitHeapState] using hq
      exact Option.some.inj hq0
    rw [← hsp', ← hq']
    simp [deinitStackPtr, deinitScratchPtr]
  · intro cp q hcp hq
    have hcp' : deinitCachePtr = cp := by simpa [deinitHeapState] using hcp
    have hq' : deinitScratchPtr = q := by
      have hq0 : some deinitScratchPtr = some q := by
        simpa [deinitHeapState] using hq
      exact Option.some.inj hq0
    rw [← hcp', ← hq']
    simp [deinitCachePtr, deinitScratchPtr]

private def deinitReleaseWordOf (c : HeapObject) : RefcountWord :=
  { low := if c.immortal = true then refcountLaneMax else c.refcnt, high := 0 }

private theorem deinitReleaseWordMatches_of (c : HeapObject)
    (hlt : c.refcnt < 2 ^ 31) :
    ReleaseWordMatches (deinitReleaseWordOf c) c := by
  unfold ReleaseWordMatches deinitReleaseWordOf
  constructor
  · constructor
    · constructor
      · by_cases himm : c.immortal = true
        · rw [if_pos himm]
          exact refcountLaneMax_lt_modulus
        · rw [if_neg himm]
          change c.refcnt < refcountLaneModulus
          have hmod : refcountLaneModulus = 2 ^ 32 := by decide
          omega
      · change 0 < refcountLaneModulus
        have hmod : refcountLaneModulus = 2 ^ 32 := by decide
        rw [hmod]
        decide
    · intro himm
      rw [if_pos himm]
    · intro himmF
      have hnot : ¬ c.immortal = true := by simp [himmF]
      rw [if_neg hnot]
      change c.refcnt = c.refcnt ∧ c.refcnt < refcountLaneModulus ∧ (0 : Nat) = 0
      refine ⟨rfl, ?_, rfl⟩
      have hmod : refcountLaneModulus = 2 ^ 32 := by decide
      omega
  · intro _himmF
    exact hlt

private theorem deinitHeapLookup3 :
    deinitInv.heap.lookup 3 =
      some { obj := .list [1, 7], refcnt := 3, immortal := false } := by
  simp [deinitInv, Invocation.acquire, Heap.incRef, Heap.modify,
    sampleInvocation, sampleHeap, Heap.lookup]

private theorem deinitHeapLookup5 :
    deinitInv.heap.lookup 5 =
      some { obj := .str { kind := .ascii, codePoints := [0x62] }, refcnt := 2, immortal := false } := by
  simp [deinitInv, Invocation.acquire, Heap.incRef, Heap.modify,
    sampleInvocation, sampleHeap, Heap.lookup]

private theorem deinitHeapHwordAt (o : ObjId) (ho : o = 3 ∨ o = 5) :
    ∀ c : HeapObject, deinitInv.heap.lookup o = some c →
      ∃ w : RefcountWord, ReleaseWordMatches w c := by
  intro c hc
  rcases ho with rfl | rfl
  · rw [deinitHeapLookup3] at hc
    injection hc with hcell
    subst hcell
    exact ⟨deinitReleaseWordOf _, deinitReleaseWordMatches_of _ (by decide)⟩
  · rw [deinitHeapLookup5] at hc
    injection hc with hcell
    subst hcell
    exact ⟨deinitReleaseWordOf _, deinitReleaseWordMatches_of _ (by decide)⟩

theorem witness_Fused_deinit_releases_and_frees :
    let out := FusedDeinitDenotes deinitMem deinitHeapState
    let st' := out.1
    let m' := out.2
    FusedDomInv sampleSingletons m' st' ∧
    m'.WF ∧
    st'.base.refs.inv.owned.occurs 3 = 0 ∧
    st'.base.refs.inv.owned.occurs 5 = 0 ∧
    st'.base.refs.stack = [] ∧ st'.base.refs.root = none ∧
    st'.base.refs.cache = [] ∧
    st'.base.keyCache = none ∧ st'.base.scratch = ScratchState.empty ∧
    st'.base.frames = [] ∧ st'.base.pending = none ∧
    st'.base.cacheEnabled = true ∧
    m'.cells 0 = none ∧ m'.cells 1 = none ∧ m'.cells 2 = none ∧
    m'.cells 3 = deinitMem.cells 3 ∧ m'.cells 3 = some (deinitCell 8) := by
  dsimp only [FusedDeinitDenotes]
  have hrel : ∀ o ∈ deinitHeapState.deinitIds,
      o ∉ deinitHeapState.base.refs.inv.errRefs := by
    intro o ho
    have ho' : o = 3 ∨ o = 5 := by
      rw [deinitHeapState_deinitIds] at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
    have herr : deinitHeapState.base.refs.inv.errRefs = [6] := by
      simp [deinitHeapState, deinitInv, Invocation.acquire, sampleInvocation,
        Invocation.errRefs]
    rw [herr]
    rcases ho' with rfl | rfl <;> decide
  have hword : ∀ o ∈ deinitHeapState.deinitIds, ∀ c : HeapObject,
      deinitHeapState.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c := by
    intro o ho c hc
    have ho' : o = 3 ∨ o = 5 := by
      rw [deinitHeapState_deinitIds] at ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
    have hc' : deinitInv.heap.lookup o = some c := by
      simpa [deinitHeapState] using hc
    exact deinitHeapHwordAt o ho' c hc'
  have hres := Fused_deinit_contract (S := sampleSingletons)
    (m := deinitMem) (st := deinitHeapState) deinitHeapInv hrel hword
  dsimp only [FusedDeinitDenotes] at hres
  obtain ⟨hwf, _hinvEq, _hmulti, hocc, hstack, hroot, hcache, _hcap, _hon,
    hkc, hscratch, _hsp, _hcp, hframes, hpending, hcacheEnabled, hsk,
    hck, hsq, hframe, _hvalid, hinv⟩ := hres
  have hinvEq0 : deinitHeapState.base.refs.inv = deinitInv := rfl
  have hown3 := hocc 3
  rw [hinvEq0, deinitInv_owned_occurs3, deinitHeapState_deinitIds_occurs3] at hown3
  have hown3' : (releaseOneAll deinitHeapState.base.refs.inv
      deinitHeapState.deinitIds).owned.occurs 3 = 0 := by
    rw [hinvEq0]
    simpa using hown3
  have hown5 := hocc 5
  rw [hinvEq0, deinitInv_owned_occurs5, deinitHeapState_deinitIds_occurs5] at hown5
  have hown5' : (releaseOneAll deinitHeapState.base.refs.inv
      deinitHeapState.deinitIds).owned.occurs 5 = 0 := by
    rw [hinvEq0]
    simpa using hown5
  have hall : deinitHeapState.base.frames.all (fun f => f.start = 0) = true := rfl
  have hdomInv := hinv hall
  have hc0 : (scratchDeinit
      (freeCacheMem deinitHeapState (freeStackMem deinitHeapState deinitMem))
      deinitHeapState.base.scratch).snd.cells 0 = none := by
    have h0 := hsk deinitStackPtr rfl rfl
    simpa [deinitStackPtr] using h0
  have hc1 : (scratchDeinit
      (freeCacheMem deinitHeapState (freeStackMem deinitHeapState deinitMem))
      deinitHeapState.base.scratch).snd.cells 1 = none := by
    have h1 := hck deinitCachePtr (by simp [deinitHeapState]) rfl
    simpa [deinitCachePtr] using h1
  have hc2 : (scratchDeinit
      (freeCacheMem deinitHeapState (freeStackMem deinitHeapState deinitMem))
      deinitHeapState.base.scratch).snd.cells 2 = none := by
    have h2 := hsq deinitScratchPtr rfl
    simpa [deinitScratchPtr] using h2
  have hframe3 : (scratchDeinit
      (freeCacheMem deinitHeapState (freeStackMem deinitHeapState deinitMem))
      deinitHeapState.base.scratch).snd.cells 3 = deinitMem.cells 3 := by
    apply hframe
    · intro p hon hsp
      have hsp' : deinitStackPtr = p := by simpa [deinitHeapState] using hsp
      rw [← hsp']
      decide
    · intro p hk hcp
      have hcp' : deinitCachePtr = p := by simpa [deinitHeapState] using hcp
      rw [← hcp']
      decide
    · intro q hq
      have hq' : deinitScratchPtr = q := by simpa [deinitHeapState] using hq
      rw [← hq']
      decide
  have hcell3 : (scratchDeinit
      (freeCacheMem deinitHeapState (freeStackMem deinitHeapState deinitMem))
      deinitHeapState.base.scratch).snd.cells 3 = some (deinitCell 8) := by
    rw [hframe3]
    simp [deinitMem]
  have hcacheEq : deinitHeapState.base.refs.cache = [] := rfl
  have hframesEq : deinitHeapState.base.frames = [] := rfl
  have hpendingEq : deinitHeapState.base.pending = none := rfl
  have hcacheEnabledEq : deinitHeapState.base.cacheEnabled = true := rfl
  exact ⟨hdomInv, hwf, hown3', hown5', hstack, hroot, hcacheEq, hkc,
    hscratch, hframesEq, hpendingEq, hcacheEnabledEq, hc0, hc1, hc2, hframe3,
    hcell3⟩

private def deinitInlineState : FusedDomState :=
  { base :=
      { refs := { inv := sampleInvocation, cache := [], stack := [], root := none }
        stackCap := 0
        onHeap := false
        frames := [{ isObject := false, start := 0, failed := false }]
        pending := some Fail.badTape
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := false }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

private theorem deinitInlineInv :
    FusedDomInv sampleSingletons Mem.empty deinitInlineState := by
  refine ⟨Mem.empty_WF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe
    · unfold FusedRefs.OwnedBound
      intro o
      simp [deinitInlineState, FusedRefs.stackIds, rootOccurs, List.occurs]
    · decide
    · decide
    · decide
    · intro f hf
      have hf' : f = { isObject := false, start := 0, failed := false } := by
        simpa [deinitInlineState] using hf
      subst hf'
      show (0 : Nat) ≤ 0
      decide
    · simp [ScratchState.WF, ScratchState.empty, deinitInlineState]
    · intro kc hkc
      simp [deinitInlineState] at hkc
  · simp [deinitInlineState, List.Pairwise]
  · intro hon
    simp [deinitInlineState] at hon
  · intro _
    exact ⟨rfl, Or.inl rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [deinitInlineState]
    · intro kc hkc
      simp [deinitInlineState] at hkc
  · rfl
  · intro o
    have hzero : deinitInlineState.trackedOccurs o = 0 := by
      simp [FusedDomState.trackedOccurs, FusedDomState.trackedIds,
        deinitInlineState, FusedRefs.stackIds, rootOccurs, List.occurs]
    rw [hzero]
    exact Nat.zero_le _
  · intro sp cp hsp
    simp [deinitInlineState] at hsp
  · intro sp q hsp
    simp [deinitInlineState] at hsp
  · intro cp q hcp
    simp [deinitInlineState] at hcp

theorem witness_Fused_deinit_inline_noop :
    let out := FusedDeinitDenotes Mem.empty deinitInlineState
    let st' := out.1
    let m' := out.2
    FusedDomInv sampleSingletons m' st' ∧
    m' = Mem.empty ∧
    st'.base.refs.inv = sampleInvocation ∧
    st'.base.frames = deinitInlineState.base.frames ∧
    st'.base.pending = some Fail.badTape ∧
    st'.base.cacheEnabled = false ∧
    st'.base.refs.stack = [] ∧ st'.base.refs.root = none ∧
    st'.base.onHeap = false ∧ st'.base.keyCache = none ∧
    st'.base.scratch = ScratchState.empty ∧
    st'.stackPtr = none ∧ st'.cachePtr = none := by
  let out := FusedDeinitDenotes Mem.empty deinitInlineState
  let st' := out.1
  let m' := out.2
  change FusedDomInv sampleSingletons m' st' ∧
    m' = Mem.empty ∧
    st'.base.refs.inv = sampleInvocation ∧
    st'.base.frames = deinitInlineState.base.frames ∧
    st'.base.pending = some Fail.badTape ∧
    st'.base.cacheEnabled = false ∧
    st'.base.refs.stack = [] ∧ st'.base.refs.root = none ∧
    st'.base.onHeap = false ∧ st'.base.keyCache = none ∧
    st'.base.scratch = ScratchState.empty ∧
    st'.stackPtr = none ∧ st'.cachePtr = none
  have hids : deinitInlineState.deinitIds = [] := by
    simp [deinitInlineState, FusedDomState.deinitIds, FusedDomState.trackedIds,
      FusedRefs.stackIds]
  have hrel : ∀ o ∈ deinitInlineState.deinitIds,
      o ∉ deinitInlineState.base.refs.inv.errRefs := by
    intro o ho
    rw [hids] at ho
    cases ho
  have hword : ∀ o ∈ deinitInlineState.deinitIds, ∀ c : HeapObject,
      deinitInlineState.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c := by
    intro o ho
    rw [hids] at ho
    cases ho
  have hres := Fused_deinit_contract (S := sampleSingletons)
    (m := Mem.empty) (st := deinitInlineState) deinitInlineInv hrel hword
  dsimp only [FusedDeinitDenotes] at hres
  obtain ⟨hwf, hinvEq, _hmulti, _hocc, hstack, hroot, _hcache, _hcap, hon,
    hkc, hscratch, hsp, hcp, hframes, hpending, hcacheEnabled, _hsk, _hck,
    _hsq, _hframe, _hvalid, hinv⟩ := hres
  have hall : deinitInlineState.base.frames.all (fun f => f.start = 0) = true := by
    simp [deinitInlineState]
  have hdomInv : FusedDomInv sampleSingletons m' st' := hinv hall
  have hmEq : m' = Mem.empty := by
    change (FusedDeinitDenotes Mem.empty deinitInlineState).2 = Mem.empty
    simp [FusedDeinitDenotes, freeStackMem, freeCacheMem, scratchDeinit,
      deinitInlineState, ScratchState.empty]
  have hinvEq' : st'.base.refs.inv = sampleInvocation := by
    change releaseOneAll deinitInlineState.base.refs.inv
      deinitInlineState.deinitIds = sampleInvocation
    rw [hids]
    rfl
  have hcacheEq : st'.base.refs.stack = [] := hstack
  exact ⟨hdomInv, hmEq, hinvEq', hframes, hpending, hcacheEnabled, hcacheEq,
    hroot, hon, hkc, hscratch, hsp, hcp⟩

#print axioms FusedDeinitDenotes
#print axioms Fused_deinit_contract
#print axioms witness_Fused_deinit_releases_and_frees
#print axioms witness_Fused_deinit_inline_noop

end Zjson.MemoryBridge
