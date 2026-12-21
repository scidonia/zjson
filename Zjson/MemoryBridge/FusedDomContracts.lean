/-
Source-level contracts for the remaining fused-builder method rows closed out
of `BuilderSourceWalls`:

* `Fused.ensure` (`python/src/zigolean_dom.zig` lines 1642-1662),
* `Fused.note` (lines 1668-1670, used by `pushBuilt`),
* `Fused.pushBuilt` (lines 1689-1695),
* `Fused.reserve` (lines 1700-1702),
* `Fused.pushCached` (lines 1708-1718), and
* `Fused.push` (lines 1720-1736).

This module pins the six method source slices and the local helper slices they
call, builds `FusedDomState`/`FusedDomInv` with the heap stack and key-cache
allocation cells, and states the source-branch denotations and
memory/reference/ownership contracts for the five closed rows.  The `KeyCache`
aggregate layout is closed by `KeyCacheSourceContracts` and `KeyCacheClosure`
(over the supplied x86-64 layout fact, document-relative pointer codec,
operation/deinit simulations and concrete M1 witnesses); the former
builder/input wall row `zigolean_tiny_materialize` is closed by
`BuilderSourceWalls/TinyRunClosure` and recorded in
`closedBuilderTinyMaterializeWalls`; no builder/input wall row remains.
`Fused.end` and `Fused.deinit` are closed
by `FusedDomEndContracts` and `FusedDomDeinitContracts`.
-/
import Zjson.MemoryBridge.FusedCacheContracts
import Zjson.MemoryBridge.FusedSourceContracts
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.BufferGrowth
import Zjson.MemoryBridge.RefcountLane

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

private def domJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ domJoinLines xs

private def domSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (domJoinLines seg) else none

def fusedDomSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("Fused.ensure", "python/src/zigolean_dom.zig", 1642, 1662,
      "    fn ensure(self: *Fused, need: usize) Fail!void {\n        if (need <= self.stack.len) return;\n        if (!self.on_heap and need <= fused_inline_nodes) {\n            self.stack = self.inline_stack[0..];\n            return;\n        }\n        // Fourfold growth keeps a deep sibling run to a handful of copies:\n        // the doubling growth a large flat array forces moves about three\n        // times as many pointers over its lifetime.\n        var cap: usize = if (self.stack.len == 0) fused_inline_nodes else self.stack.len;\n        while (cap < need) {\n            if (cap > std.math.maxInt(usize) / 4) return error.NoMemory;\n\n            cap *= 4;\n        }\n        const grown = try allocSlice(?*PyObject, cap);\n        if (self.stack_len != 0) @memcpy(grown[0..self.stack_len], self.stack[0..self.stack_len]);\n        if (self.on_heap) freeSlice(?*PyObject, self.stack);\n        self.stack = grown;\n        self.on_heap = true;\n    }")
  , ("Fused.note", "python/src/zigolean_dom.zig", 1668, 1670,
      "    pub inline fn note(self: *Fused, e: Fail) void {\n        if (self.pending == null) self.pending = e;\n    }")
  , ("Fused.pushBuilt", "python/src/zigolean_dom.zig", 1689, 1695,
      "    pub inline fn pushBuilt(self: *Fused, built: Fail!*PyObject) Fail!void {\n        const value = built catch |e| {\n            self.note(e);\n            return self.push(null);\n        };\n        return self.push(value);\n    }")
  , ("Fused.reserve", "python/src/zigolean_dom.zig", 1700, 1702,
      "    pub fn reserve(self: *Fused, need: usize) Fail!void {\n        try self.ensure(need);\n    }")
  , ("Fused.pushCached", "python/src/zigolean_dom.zig", 1708, 1718,
      "    pub inline fn pushCached(self: *Fused, obj: *PyObject) Fail!void {\n        if (self.depth == 0) {\n            retainCached(obj);\n            self.root = obj;\n            return;\n        }\n        if (self.stack_len == self.stack.len) try self.ensure(self.stack_len + 1);\n        retainCached(obj);\n        self.stack[self.stack_len] = obj;\n        self.stack_len += 1;\n    }")
  , ("Fused.push", "python/src/zigolean_dom.zig", 1720, 1736,
      "    inline fn push(self: *Fused, value: ?*PyObject) Fail!void {\n        if (self.depth == 0) {\n            self.root = value;\n            return;\n        }\n        if (self.stack_len == self.stack.len) {\n            self.ensure(self.stack_len + 1) catch |e| {\n                // The caller transfers its reference here; growth is the one\n                // path where the value never reaches the stack, so release it.\n                if (value) |o| Py_DecRef(o);\n                return e;\n            };\n        }\n        self.stack[self.stack_len] = value;\n        self.stack_len += 1;\n        if (value == null) self.frames[self.depth - 1].failed = true;\n    }")
  ]

def fusedDomHelperSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("freeSlice", "python/src/zigolean_dom.zig", 168, 170,
      "fn freeSlice(comptime T: type, s: []T) void {\n    if (s.len != 0) free(@ptrCast(s.ptr));\n}")
  , ("allocSlice", "python/src/zigolean_dom.zig", 178, 184,
      "fn allocSlice(comptime T: type, len: usize) Fail![]T {\n    if (len == 0) return @constCast(&[_]T{});\n    if (len > std.math.maxInt(usize) / @sizeOf(T)) return error.NoMemory;\n    const raw = untrackedAlloc(len * @sizeOf(T)) orelse return error.NoMemory;\n    const ptr: [*]T = @ptrCast(@alignCast(raw));\n    return ptr[0..len];\n}")
  ]

#eval do
  for entry in fusedDomSourceSliceTexts ++ fusedDomHelperSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match domSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Fused DOM source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Fused DOM source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Fused DOM source slice texts: {fusedDomSourceSliceTexts.length} method rows and {fusedDomHelperSourceSliceTexts.length} helper rows match exactly"

theorem fusedDomSourceSliceTexts_length : fusedDomSourceSliceTexts.length = 6 := by
  decide

theorem fusedDomHelperSourceSliceTexts_length :
    fusedDomHelperSourceSliceTexts.length = 2 := by
  decide

/-! ## Receiver and memory state -/

/-- The pinned x86-64 pointer width used for `?*PyObject` stack elements. -/
def fusedStackElemSize : Nat := 8

structure FusedDomState where
  base : FusedBuilderState
  stackPtr : Option Ptr
  cachePtr : Option Ptr
  cacheElemSize : Nat

/-- Combined tracked occurrences over the receiver stack, root and key-cache
slots.  The unused `FusedRefs.cache` list is empty in `FusedDomInv`. -/
def FusedDomState.trackedIds (st : FusedDomState) : List ObjId :=
  st.base.refs.stackIds ++ st.base.refs.root.toList ++
    (match st.base.keyCache with
     | none => []
     | some kc => kc.ids)

def FusedDomState.trackedOccurs (st : FusedDomState) (o : ObjId) : Nat :=
  st.trackedIds.occurs o

def FusedDomState.deinitIds (st : FusedDomState) : List ObjId :=
  st.trackedIds

def FusedDomState.stackLen (st : FusedDomState) : Nat :=
  st.base.refs.stack.length

/-- Heap stack cell properties: a live width-one `.zig` cell with zero
references/borrows of extent `stackCap * 8`, with every active slot's eight
bytes readable. -/
def FusedDomStackCell (st : FusedDomState) (p : Ptr) (m : Mem) : Prop :=
  p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
    ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.owner = .zig ∧ c.extent = st.base.stackCap * fusedStackElemSize ∧
      c.refs = 0 ∧ c.borrows = 0 ∧
      ∀ j, j < st.base.refs.stack.length * fusedStackElemSize → p.Readable m j

/-- Key-cache allocation cell properties with the opaque element extent. -/
def FusedDomCacheCell (st : FusedDomState) (p : Ptr) (m : Mem) : Prop :=
  p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧ p.borrowed = false ∧
    0 < st.cacheElemSize ∧
    ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.owner = .zig ∧ c.extent = st.cacheElemSize ∧
      c.refs = 0 ∧ c.borrows = 0

/-- The fused-builder receiver invariant for the method rows: the existing
ownership/frame/scratch/key-cache obligations, the heap stack cell or inline
storage, the cache allocation pointer, empty `FusedRefs.cache`, ordered frame
starts, pairwise distinct managed cells, and the combined tracked ownership
bound. -/
structure FusedDomInv (S : Singletons) (m : Mem) (st : FusedDomState) : Prop where
  wf : m.WF
  valid : FusedBuilderValid S m st.base
  framesOrdered : (st.base.frames.map FusedFrame.start).Pairwise (· ≤ ·)
  heapStack : st.base.onHeap = true →
    0 < st.base.stackCap ∧ ∃ p : Ptr,
      st.stackPtr = some p ∧ FusedDomStackCell st p m
  inlineStack : st.base.onHeap = false →
    st.stackPtr = none ∧
      (st.base.stackCap = 0 ∨ st.base.stackCap = fusedInlineNodes)
  cachePtrInv : (st.base.keyCache = none ↔ st.cachePtr = none) ∧
    ∀ kc, st.base.keyCache = some kc →
      ∃ cp : Ptr, st.cachePtr = some cp ∧ FusedDomCacheCell st cp m
  refsCacheEmpty : st.base.refs.cache = []
  trackedBound : ∀ o, st.trackedOccurs o ≤ st.base.refs.inv.owned.occurs o
  stackCacheDistinct : ∀ sp cp : Ptr, st.stackPtr = some sp →
    st.cachePtr = some cp → sp.prov.id ≠ cp.prov.id
  stackScratchDistinct : ∀ sp q : Ptr, st.stackPtr = some sp →
    st.base.scratch.ptr = some q → sp.prov.id ≠ q.prov.id
  cacheScratchDistinct : ∀ cp q : Ptr, st.cachePtr = some cp →
    st.base.scratch.ptr = some q → cp.prov.id ≠ q.prov.id

/-! ## Occurrence helper lemmas -/

private theorem dom_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem dom_occurs_cons (a : ObjId) (l : List ObjId) (o : ObjId) :
    (a :: l).occurs o = (if a = o then 1 else 0) + l.occurs o := by
  rw [List.occurs_cons]

private theorem dom_occurs_nil (o : ObjId) : ([] : List ObjId).occurs o = 0 := rfl

private theorem dom_occurs_sublist {l₁ l₂ : List ObjId} {o : ObjId}
    (h : List.Sublist l₁ l₂) : l₁.occurs o ≤ l₂.occurs o := by
  have hf := h.filter (fun x => decide (x = o))
  exact hf.length_le

private theorem dom_occurs_pos_mem {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · have hz := List.occurs_eq_zero_of_not_mem hm
    omega

private theorem dom_tracked_eq_refs_root_cache (st : FusedDomState) (o : ObjId) :
    st.trackedOccurs o =
      st.base.refs.stackIds.occurs o +
        rootOccurs st.base.refs.root o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds rootOccurs
  rw [dom_occurs_append, dom_occurs_append]
  cases st.base.keyCache with
  | none => rfl
  | some kc => simp

private theorem dom_stackIds_eq_filterMap (f : FusedRefs) :
    f.stackIds = f.stack.filterMap id := rfl

private theorem dom_node_occur (a : ObjId) (o : ObjId) :
    ([a] : List ObjId).occurs o = if a = o then 1 else 0 := by
  rw [List.occurs_cons, dom_occurs_nil, Nat.add_zero]

/-! ## Frame and state update helpers -/

/-- Mark the last open frame failed (the source `frames[depth - 1].failed =
true`). -/
def markLastFailed : List FusedFrame → List FusedFrame
  | [] => []
  | [f] => [{ f with failed := true }]
  | f :: rest => f :: markLastFailed rest

theorem markLastFailed_length (frames : List FusedFrame) :
    (markLastFailed frames).length = frames.length := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
      cases rest with
      | nil => rfl
      | cons g gs =>
          simp [markLastFailed, ih]

theorem markLastFailed_starts (frames : List FusedFrame) :
    (markLastFailed frames).map FusedFrame.start = frames.map FusedFrame.start := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
      cases rest with
      | nil => rfl
      | cons g gs =>
          simp [markLastFailed, ih]

/-- The source `Fused.note`: record a failure only when no earlier failure is
pending. -/
def FusedNoteState (st : FusedBuilderState) (e : Fail) : FusedBuilderState :=
  if st.pending = none then { st with pending := some e } else st

/-- Append a value to the active stack and mark the top frame failed on a null
value.  Used by both `push` and `pushCached` after any growth step. -/
def FusedDomState.pushStack (st : FusedDomState) (value : Option ObjId) :
    FusedDomState :=
  let frames' :=
    match value with
    | none => if st.base.frames = [] then [] else markLastFailed st.base.frames
    | some _ => st.base.frames
  { st with base := { st.base with
      refs := { st.base.refs with stack := st.base.refs.stack ++ [value] },
      frames := frames' } }

/-- Write the eight bytes of one stack slot into the heap stack cell, and
leave inline storage (no M1 cell) unchanged. -/
def writeStackSlotMem (st : FusedDomState) (m : Mem) (idx : Nat) : Mem :=
  match st.stackPtr with
  | none => m
  | some p =>
      match writeRange p (fun _ => 0) (idx * fusedStackElemSize)
          fusedStackElemSize m with
      | .ok m' => m'
      | .error _ => m

/-- Copy the active stack prefix into a fresh heap buffer: a byte copy from
the old heap cell when present, or initialization of the logical inline prefix
otherwise. -/
def copyStackPrefix (dst : Ptr) (oldPtr : Option Ptr) (count : Nat) (m : Mem) :
    Except Fault Mem :=
  if count = 0 then .ok m
  else
    match oldPtr with
    | some src => copyRange dst src 0 0 (count * fusedStackElemSize) m
    | none => writeRange dst (fun _ => 0) 0 (count * fusedStackElemSize) m

def copyStackPrefixMem (dst : Ptr) (oldPtr : Option Ptr) (count : Nat) (m : Mem) :
    Mem :=
  match copyStackPrefix dst oldPtr count m with
  | .ok m' => m'
  | .error _ => m

/-- The fourfold capacity loop of `Fused.ensure`. -/
def fusedGrowCapAux : Nat → Nat → Nat → Option Nat
  | 0, cap, need => if cap < need then none else some cap
  | f + 1, cap, need =>
      if cap < need then
        if cap > maxUsize / 4 then none
        else fusedGrowCapAux f (cap * 4) need
      else some cap

def fusedGrowCap (start need : Nat) : Option Nat :=
  fusedGrowCapAux (need + 1) start need

private theorem maxUsize_div4_eq :
    maxUsize / 4 = 4611686018427387903 := by
  decide

private theorem fusedGrowCapAux_some {f cap need c : Nat}
    (hcapMax : cap ≤ maxUsize)
    (h : fusedGrowCapAux f cap need = some c) :
    need ≤ c ∧ c ≤ maxUsize ∧ cap ≤ c := by
  induction f generalizing cap with
  | zero =>
      unfold fusedGrowCapAux at h
      by_cases hlt : cap < need
      · simp [hlt] at h
      · simp only [hlt, if_false] at h
        have hc : c = cap := Option.some.inj h.symm
        rw [hc]
        exact ⟨Nat.le_of_not_lt hlt, hcapMax, Nat.le_refl cap⟩
  | succ f ih =>
      unfold fusedGrowCapAux at h
      by_cases hlt : cap < need
      · simp only [hlt, if_true] at h
        by_cases hov : cap > maxUsize / 4
        · simp [hov] at h
        · simp only [hov, if_false] at h
          have hle : cap ≤ maxUsize / 4 := Nat.le_of_not_gt hov
          rw [maxUsize_div4_eq] at hle
          have hcapMax' : cap * 4 ≤ maxUsize := by
            unfold maxUsize
            omega
          have hrec := ih (cap := cap * 4) hcapMax' h
          exact ⟨hrec.1, hrec.2.1, by omega⟩
      · simp only [hlt, if_false] at h
        have hc : c = cap := Option.some.inj h.symm
        rw [hc]
        exact ⟨Nat.le_of_not_lt hlt, hcapMax, Nat.le_refl cap⟩

private theorem fusedGrowCap_some {start need c : Nat}
    (hstartMax : start ≤ maxUsize)
    (h : fusedGrowCap start need = some c) :
    need ≤ c ∧ c ≤ maxUsize ∧ start ≤ c :=
  fusedGrowCapAux_some hstartMax h

/-- Unconditional normalization of a zero starting capacity to the inline
capacity used by the caller. -/
def fusedEnsureStartCap (st : FusedDomState) : Nat :=
  if st.base.stackCap = 0 then fusedInlineNodes else st.base.stackCap

inductive FusedEnsureResult where
  | ok (st : FusedDomState) (mem : Mem)
  | fail (mem : Mem)

def ensureInlineState (st : FusedDomState) : FusedDomState :=
  { st with base := { st.base with stackCap := fusedInlineNodes } }

def ensureGrowState (st : FusedDomState) (cap : Nat) (p : Ptr) :
    FusedDomState :=
  { st with
    base := { st.base with stackCap := cap, onHeap := true },
    stackPtr := some p }

def ensureCopyMem (st : FusedDomState) (p : Ptr) (m1 : Mem) : Mem :=
  copyStackPrefixMem p (if st.base.onHeap then st.stackPtr else none)
    st.base.refs.stack.length m1

def ensureFreeMem (st : FusedDomState) (m2 : Mem) : Mem :=
  if st.base.onHeap then
    match st.stackPtr with
    | some old => rawFree m2 old
    | none => m2
  else m2

/-- Source `Fused.ensure`: fit, inline transition, fourfold growth/overflow,
slice allocation, prefix copy, and old-heap-buffer free. -/
def FusedEnsureDenotes (A : AllocOp) (m : Mem) (st : FusedDomState)
    (need : Nat) : FusedEnsureResult :=
  if need ≤ st.base.stackCap then
    .ok st m
  else if st.base.onHeap = false ∧ need ≤ fusedInlineNodes then
    .ok (ensureInlineState st) m
  else
    let start := fusedEnsureStartCap st
    match fusedGrowCap start need with
    | none => .fail m
    | some cap =>
        match sliceAlloc A m fusedStackElemSize cap with
        | .ok (some p) _ m1 =>
            let m2 := ensureCopyMem st p m1
            let m3 := ensureFreeMem st m2
            .ok (ensureGrowState st cap p) m3
        | .ok none _ m1 => .fail m1
        | .fail m' => .fail m'

/-! ## `Fused.ensure` -/

private theorem sliceAlloc_ok_none_shape {A : AllocOp} {m m1 : Mem}
    {elemSize len : Nat}
    (h : sliceAlloc A m elemSize len = .ok none len m1) :
    len = 0 ∧ m1 = m := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    injection h with _ hlen hm1
    exact ⟨hz, hm1.symm⟩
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
              simp [ha] at h

private theorem sliceAlloc_ok_some_not_overflow {A : AllocOp} {m m1 : Mem}
    {elemSize len : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize len = .ok (some p) len m1) :
    len ≠ 0 ∧ elemSize ≠ 0 ∧ len ≤ maxUsize / elemSize := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    by_cases hov : elemSize = 0 ∨ maxUsize / elemSize < len
    · rw [if_pos hov] at h
      cases h
    · rw [if_neg hov] at h
      refine ⟨hz, ?_, ?_⟩
      · intro h0
        exact hov (Or.inl h0)
      · exact Nat.le_of_not_gt (fun hlt => hov (Or.inr hlt))

private theorem sliceAlloc_ok_some_alloc' {A : AllocOp} {m m1 : Mem}
    {elemSize len : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize len = .ok (some p) len m1) :
    A.alloc m (len * elemSize) = some (p, m1) := by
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
              have hm2 : m1 = m2 := hm.symm
              rw [hq, hm2]

private theorem sliceAlloc_ok_len' {A : AllocOp} {m m1 : Mem}
    {elemSize len outLen : Nat} {ptr : Option Ptr}
    (h : sliceAlloc A m elemSize len = .ok ptr outLen m1) :
    outLen = len := by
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

private theorem ScratchState.WF_frame {s : ScratchState} {m m' : Mem}
    (hs : s.WF m)
    (hcell : ∀ p, s.ptr = some p → m'.cells p.prov.id = m.cells p.prov.id) :
    s.WF m' := by
  unfold ScratchState.WF at hs ⊢
  cases hp : s.ptr with
  | none => simpa [hp] using hs
  | some p =>
      simp only [hp] at hs ⊢
      obtain ⟨hge, hmax, hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext,
        hrefs, hbors⟩ := hs
      refine ⟨hge, hmax, hoff, hwid, hcon, hbor, c, ?_, hgen, hown, hext,
        hrefs, hbors⟩
      rw [hcell p hp, hc]

private theorem FusedDomStackCell.of_cells {st : FusedDomState} {p : Ptr}
    {m m' : Mem} (h : FusedDomStackCell st p m)
    (hcells : m'.cells p.prov.id = m.cells p.prov.id) :
    FusedDomStackCell st p m' := by
  obtain ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs, hbors, hread⟩ := h
  refine ⟨hoff, hwid, hcon, hbor, c, ?_, hgen, hown, hext, hrefs, hbors, ?_⟩
  · rw [hcells, hc]
  · intro j hj
    obtain ⟨c', hc', hgen', hle, hinit⟩ := hread j hj
    exact ⟨c', by rw [hcells, hc'], hgen', hle, hinit⟩

private theorem FusedDomCacheCell.of_cells {st : FusedDomState} {p : Ptr}
    {m m' : Mem} (h : FusedDomCacheCell st p m)
    (hcells : m'.cells p.prov.id = m.cells p.prov.id) :
    FusedDomCacheCell st p m' := by
  obtain ⟨hoff, hwid, hcon, hbor, hpos, c, hc, hgen, hown, hext, hrefs, hbors⟩ := h
  refine ⟨hoff, hwid, hcon, hbor, hpos, c, ?_, hgen, hown, hext, hrefs, hbors⟩
  rw [hcells, hc]

private theorem writeRange_preserves_readable_outside {dst : Ptr} {get : Nat → Nat}
    {db i n k : Nat} {m m' : Mem}
    (hw : dst.width = 1)
    (h : writeRangeAux dst get db i n m k = .ok m')
    {j : Nat} (hout : j < db + i ∨ db + n ≤ j)
    (hr : dst.Readable m j) :
    dst.Readable m' j := by
  induction k generalizing i m with
  | zero =>
      unfold writeRangeAux at h
      cases h
      exact hr
  | succ k ih =>
      by_cases hlt : i < n
      · simp only [writeRangeAux, if_pos hlt] at h
        cases hs : dst.store? m (db + i) (get i) with
        | error f => simp [hs] at h
        | ok m1 =>
            simp only [hs] at h
            have hne : j ≠ db + i := by omega
            have hread1 : dst.Readable m1 j :=
              Ptr.store_preserves_readable_of_ne hs hw hne hr
            have hout1 : j < db + (i + 1) ∨ db + n ≤ j := by omega
            exact ih (i := i + 1) (m := m1) h hout1 hread1
      · simp only [writeRangeAux, if_neg hlt] at h
        cases h
        exact hr

private theorem writeRange_preserves_readable_before {dst : Ptr} {get : Nat → Nat}
    {db n : Nat} {m m' : Mem} (hw : dst.width = 1)
    (h : writeRange dst get db n m = .ok m')
    {j : Nat} (hlt : j < db) (hr : dst.Readable m j) :
    dst.Readable m' j :=
  writeRange_preserves_readable_outside (i := 0) (k := n) hw h
    (Or.inl (by omega)) hr

private theorem writeRange_stack_slot_spec {st : FusedDomState} {m : Mem}
    {p : Ptr} (hwf : m.WF) (hptr : st.stackPtr = some p)
    (hcell : FusedDomStackCell st p m)
    (hidx : st.base.refs.stack.length < st.base.stackCap) :
    ∃ m', writeRange p (fun _ => 0)
        (st.base.refs.stack.length * fusedStackElemSize)
        fusedStackElemSize m = .ok m' ∧
      writeStackSlotMem st m st.base.refs.stack.length = m' ∧
      m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
        p.Readable m j → p.Readable m' j) ∧
      (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
        p.Readable m' j) ∧
      (∀ c : Cell, m.cells p.prov.id = some c →
        ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧
          c'.extent = c.extent ∧ c'.owner = c.owner ∧
          c'.refs = c.refs ∧ c'.borrows = c.borrows) := by
  obtain ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs, hbors, hread⟩ := hcell
  let db := st.base.refs.stack.length * fusedStackElemSize
  have hdst : ∀ j, j < fusedStackElemSize → p.InBounds m (db + j) := by
    intro j hj
    refine ⟨c, hc, hgen, ?_⟩
    rw [hext, hoff, hwid]
    simp only [Nat.zero_add, Nat.mul_one]
    have hstackle : st.base.refs.stack.length + 1 ≤ st.base.stackCap := by omega
    have h1 : st.base.refs.stack.length * fusedStackElemSize + j + 1 ≤
        (st.base.refs.stack.length + 1) * fusedStackElemSize := by
      simp [fusedStackElemSize] at hj ⊢
      omega
    have h2 : (st.base.refs.stack.length + 1) * fusedStackElemSize ≤
        st.base.stackCap * fusedStackElemSize := Nat.mul_le_mul_right _ hstackle
    show db + j + 1 ≤ st.base.stackCap * fusedStackElemSize
    dsimp [db]
    omega
  have hspec := writeRange_spec (dst := p) (get := fun _ => 0)
    (db := db) (n := fusedStackElemSize) (m := m) hwid hcon hwf hdst
  obtain ⟨m', hwr, hwf', hother, hbnds, hread8, hmeta⟩ := hspec
  have hwriteEq : writeStackSlotMem st m st.base.refs.stack.length = m' := by
    unfold writeStackSlotMem
    simp only [hptr]
    rw [hwr]
  refine ⟨m', hwr, hwriteEq, hwf', hother, ?_, ?_, hmeta⟩
  · intro j hj hr
    apply writeRange_preserves_readable_before (dst := p) (get := fun _ => 0)
      (db := db) (n := fusedStackElemSize) hwid hwr
    · dsimp [db]; exact hj
    · exact hr
  · intro j hj
    by_cases hjlt : j < db
    · exact writeRange_preserves_readable_before (dst := p) (get := fun _ => 0)
        (db := db) (n := fusedStackElemSize) hwid hwr hjlt
        (hread j (by dsimp [db] at hjlt; exact hjlt))
    · have hge : db ≤ j := Nat.le_of_not_gt hjlt
      have hj8 : j - db < fusedStackElemSize := by
        dsimp [db] at hj ⊢
        simp [fusedStackElemSize] at hj ⊢
        omega
      have h := hread8 (j - db) hj8
      rwa [Nat.add_sub_of_le hge] at h

private theorem ensure_grow_spec {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) {need : Nat}
    (hgt : st.base.stackCap < need)
    (hnotinline : ¬ (st.base.onHeap = false ∧ need ≤ fusedInlineNodes))
    {cap : Nat}
    (hcap : fusedGrowCap (fusedEnsureStartCap st) need = some cap)
    {p : Ptr} {len : Nat} {m1 : Mem}
    (hslice : sliceAlloc A m fusedStackElemSize cap = .ok (some p) len m1) :
    ∃ m2 m3 : Mem,
      ensureCopyMem st p m1 = m2 ∧ ensureFreeMem st m2 = m3 ∧
      m3.WF ∧ FusedDomInv S m3 (ensureGrowState st cap p) ∧
      (ensureGrowState st cap p).base.refs = st.base.refs ∧
      (ensureGrowState st cap p).base.frames = st.base.frames ∧
      (ensureGrowState st cap p).base.pending = st.base.pending ∧
      (ensureGrowState st cap p).base.scratch = st.base.scratch ∧
      (ensureGrowState st cap p).base.keyCache = st.base.keyCache ∧
      (ensureGrowState st cap p).base.cacheEnabled = st.base.cacheEnabled ∧
      (ensureGrowState st cap p).base.stackCap = cap ∧
      (ensureGrowState st cap p).base.onHeap = true ∧
      (ensureGrowState st cap p).stackPtr = some p ∧
      (∃ c : Cell, m3.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner = .zig ∧ c.extent = cap * fusedStackElemSize ∧
        c.refs = 0 ∧ c.borrows = 0 ∧
        ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
          p.Readable m3 j) ∧
      (∀ old : Ptr, st.stackPtr = some old → old.prov.id ≠ p.prov.id) ∧
      (st.base.onHeap = true → ∀ old : Ptr, st.stackPtr = some old →
        m3.cells old.prov.id = none) ∧
      (st.base.onHeap = false → ∀ id : AllocId, id ≠ p.prov.id →
        m3.cells id = m.cells id) ∧
      (∀ id : AllocId, id ≠ p.prov.id →
        (∀ old : Ptr, st.stackPtr = some old → id ≠ old.prov.id) →
        m3.cells id = m.cells id) := by
  have hstartMax : fusedEnsureStartCap st ≤ maxUsize := by
    unfold fusedEnsureStartCap
    by_cases hz : st.base.stackCap = 0
    · rw [if_pos hz]
      decide
    · rw [if_neg hz]
      exact hst.valid.2.2.1
  have hcapSome := fusedGrowCap_some hstartMax hcap
  obtain ⟨hneedCap, hcapMax, hstartCap⟩ := hcapSome
  have hlenEq : len = cap := sliceAlloc_ok_len' hslice
  have hsliceEq : sliceAlloc A m fusedStackElemSize cap = .ok (some p) cap m1 := by
    rw [hlenEq] at hslice
    exact hslice
  obtain ⟨hwf1, -, hspec⟩ := sliceAlloc_ok_spec hA hst.wf hsliceEq
  obtain ⟨hoff, hwid, hcon, hbor, hcell1, hother1⟩ := hspec p rfl
  obtain ⟨newc0, hnewc0, hgenNew, hownNew, hextNew, hrefsNew, hborsNew⟩ := hcell1
  have hextNew' : newc0.extent = cap * fusedStackElemSize := hextNew
  have halloc := sliceAlloc_ok_some_alloc' hsliceEq
  have hfresh := (hA m (cap * fusedStackElemSize) p m1 hst.wf halloc).2.2.2.2.2.1
  have hnotov := sliceAlloc_ok_some_not_overflow hsliceEq
  have hcapPos : 0 < cap := Nat.pos_of_ne_zero hnotov.1
  obtain ⟨vrefs, vstackcap, vmax, vframes, vstarts, vscratch, vkc⟩ := hst.valid
  have holdLenLe : st.base.refs.stack.length ≤ st.base.stackCap := vstackcap
  have holdLenLt : st.base.refs.stack.length < cap := by omega
  -- Copy the active prefix into the fresh cell.
  have hcopyprops : ∃ m2 : Mem,
      ensureCopyMem st p m1 = m2 ∧ m2.WF ∧
        (∀ id : AllocId, id ≠ p.prov.id → m2.cells id = m1.cells id) ∧
        (∀ c : Cell, m1.cells p.prov.id = some c →
          ∃ c', m2.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧
            c'.extent = c.extent ∧ c'.owner = c.owner ∧
            c'.refs = c.refs ∧ c'.borrows = c.borrows) ∧
        (∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
          p.Readable m2 j) := by
    by_cases hnonzero : st.base.refs.stack.length = 0
    · refine ⟨m1, ?_, hwf1, fun _ _ => rfl, ?_, ?_⟩
      · unfold ensureCopyMem copyStackPrefixMem
        simp [copyStackPrefix, hnonzero]
      · intro c hc
        exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
      · intro j hj
        have hj0 : j < 0 := by simpa [hnonzero] using hj
        omega
    · have hcopyN : ¬ st.base.refs.stack.length = 0 := hnonzero
      by_cases hon : st.base.onHeap = true
      · obtain ⟨hcapPosOld, oldP, holdPtr, holdCell⟩ := hst.heapStack hon
        obtain ⟨oldOff, oldWid, oldCon, oldBor, oldCellC, holdP,
          oldGen, oldOwn, oldExt, oldRefs, oldBors, oldRead⟩ := holdCell
        have holdIdNe : oldP.prov.id ≠ p.prov.id := by
          intro hEq
          have hnone : m.cells oldP.prov.id = none := by
            rw [hEq]; exact hfresh
          rw [holdP] at hnone
          cases hnone
        have hdstBounds : ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.InBounds m1 j := by
          intro j hj
          refine ⟨newc0, hnewc0, hgenNew, ?_⟩
          rw [hextNew', hoff, hwid]
          simp only [Nat.zero_add, Nat.mul_one]
          have hmul : st.base.refs.stack.length * fusedStackElemSize <
              cap * fusedStackElemSize :=
            Nat.mul_lt_mul_of_pos_right holdLenLt (by decide : 0 < fusedStackElemSize)
          omega
        have hsrcRead : ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            oldP.Readable m1 (0 + j) := by
          intro j hj
          have hcells : m1.cells oldP.prov.id = m.cells oldP.prov.id := by
            rw [hother1 oldP.prov.id holdIdNe]
          simpa using Ptr.Readable.of_cells_eq hcells (oldRead j hj)
        have hdstBounds0 : ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.InBounds m1 (0 + j) := by
          intro j hj
          simpa using hdstBounds j hj
        have hcopyRange := copyRange_spec (dst := p) (src := oldP) (db := 0)
          (sb := 0) (n := st.base.refs.stack.length * fusedStackElemSize)
          (m := m1) (fun h => holdIdNe h.symm) hwid hcon oldWid hwf1 hsrcRead hdstBounds0
        obtain ⟨m2', hcr, hwf2', hoth2', hbnd2', hread2', hmeta2'⟩ := hcopyRange
        have hread2' : ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.Readable m2' j := by
          intro j hj
          simpa using hread2' j hj
        have hcopyEq : copyStackPrefix p (if st.base.onHeap then st.stackPtr else none)
            st.base.refs.stack.length m1 = .ok m2' := by
          simp [copyStackPrefix, hcopyN, hon, holdPtr, hcr]
        have hMemEq : ensureCopyMem st p m1 = m2' := by
          unfold ensureCopyMem copyStackPrefixMem
          rw [hcopyEq]
        exact ⟨m2', hMemEq, hwf2', hoth2', hmeta2', hread2'⟩
      · have honF : st.base.onHeap = false := by
          cases h : st.base.onHeap <;> simp_all
        obtain ⟨hnonePtr, hcapInline⟩ := hst.inlineStack honF
        have hdstBounds : ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.InBounds m1 (0 + j) := by
          intro j hj
          refine ⟨newc0, hnewc0, hgenNew, ?_⟩
          rw [hextNew', hoff, hwid]
          simp only [Nat.zero_add, Nat.mul_one]
          have hmul : st.base.refs.stack.length * fusedStackElemSize <
              cap * fusedStackElemSize :=
            Nat.mul_lt_mul_of_pos_right holdLenLt (by decide : 0 < fusedStackElemSize)
          omega
        have hwr := writeRange_spec (dst := p) (get := fun _ => 0) (db := 0)
          (n := st.base.refs.stack.length * fusedStackElemSize) (m := m1)
          hwid hcon hwf1 hdstBounds
        obtain ⟨m2', hwrEq, hwf2', hoth2', hbnd2', hread2', hmeta2'⟩ := hwr
        have hcopyEq : copyStackPrefix p (if st.base.onHeap then st.stackPtr else none)
            st.base.refs.stack.length m1 = .ok m2' := by
          simp [copyStackPrefix, hcopyN, honF, hnonePtr, hwrEq]
        have hMemEq : ensureCopyMem st p m1 = m2' := by
          unfold ensureCopyMem copyStackPrefixMem
          rw [hcopyEq]
        have hread2' : ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.Readable m2' j := by
          intro j hj
          simpa using hread2' j hj
        exact ⟨m2', hMemEq, hwf2', hoth2', hmeta2', hread2'⟩
  obtain ⟨m2, hcopyMemEq, hwf2, hother2, hmeta2, hread2⟩ := hcopyprops
  have hnew2 : ∃ c : Cell, m2.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.owner = .zig ∧ c.extent = cap * fusedStackElemSize ∧ c.refs = 0 ∧
      c.borrows = 0 := by
    obtain ⟨c', hc', hgen', hext', hown', hrefs', hbors'⟩ := hmeta2 newc0 hnewc0
    exact ⟨c', hc', by rw [hgen']; exact hgenNew, by rw [hown']; exact hownNew,
      by rw [hext']; exact hextNew', by rw [hrefs']; exact hrefsNew,
      by rw [hbors']; exact hborsNew⟩
  -- Free the old heap cell if present.
  have hfreeData : ∃ m3 : Mem,
      ensureFreeMem st m2 = m3 ∧ m3.WF ∧
      (∃ c : Cell, m3.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.owner = .zig ∧ c.extent = cap * fusedStackElemSize ∧ c.refs = 0 ∧
        c.borrows = 0 ∧ ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
          p.Readable m3 j) ∧
      (∀ old : Ptr, st.stackPtr = some old → old.prov.id ≠ p.prov.id) ∧
      (st.base.onHeap = true → ∀ old : Ptr, st.stackPtr = some old →
        m3.cells old.prov.id = none) ∧
      (st.base.onHeap = false → ∀ id : AllocId, id ≠ p.prov.id →
        m3.cells id = m.cells id) ∧
      (∀ id : AllocId, id ≠ p.prov.id →
        (∀ old : Ptr, st.stackPtr = some old → id ≠ old.prov.id) →
        m3.cells id = m.cells id) := by
    by_cases hon : st.base.onHeap = true
    · obtain ⟨hcapPosOld, oldP, holdPtr, holdCell⟩ := hst.heapStack hon
      obtain ⟨oldOff, oldWid, oldCon, oldBor, cl, hcl, hclgen, hclown, hclext,
        hclrefs, hclbors, _⟩ := holdCell
      have holdIdNe : oldP.prov.id ≠ p.prov.id := by
        intro hEq
        have hnone : m.cells oldP.prov.id = none := by
          rw [hEq]; exact hfresh
        rw [hcl] at hnone
        cases hnone
      have hcl2 : m2.cells oldP.prov.id = some cl := by
        rw [hother2 oldP.prov.id holdIdNe]
        rw [hother1 oldP.prov.id holdIdNe]
        exact hcl
      have hfree := rawFree_of_cell hcl2 hclgen hclown hclrefs hclbors oldOff oldBor
      have hm3Eq : ensureFreeMem st m2 = rawFree m2 oldP := by
        unfold ensureFreeMem
        simp [hon, holdPtr]
      have hwf3 : (rawFree m2 oldP).WF := by
        rw [hfree.2]
        exact Mem.free_wf hwf2 hfree.1
      have hpIdNeOld : p.prov.id ≠ oldP.prov.id := fun h => holdIdNe h.symm
      have hcellsP : (rawFree m2 oldP).cells p.prov.id = m2.cells p.prov.id := by
        rw [hfree.2]
        exact Mem.free_other hfree.1 (id := p.prov.id) hpIdNeOld
      have hnew3 : ∃ c : Cell, (rawFree m2 oldP).cells p.prov.id = some c ∧
          c.gen = p.prov.gen ∧ c.owner = .zig ∧
          c.extent = cap * fusedStackElemSize ∧ c.refs = 0 ∧ c.borrows = 0 ∧
          ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.Readable (rawFree m2 oldP) j := by
        obtain ⟨c', hc', hgen', hown', hext', hrefs', hbors'⟩ := hnew2
        have hc3 : (rawFree m2 oldP).cells p.prov.id = some c' := by
          rw [hcellsP]; exact hc'
        refine ⟨c', hc3, hgen', hown', hext', hrefs', hbors', ?_⟩
        intro j hj
        obtain ⟨cc, hcc, hgen, hle, hinit⟩ := hread2 j hj
        exact ⟨cc, by rw [hcellsP]; exact hcc, hgen, hle, hinit⟩
      refine ⟨rawFree m2 oldP, hm3Eq, hwf3, hnew3, ?_, ?_, ?_, ?_⟩
      · intro old' hold'
        rw [holdPtr] at hold'
        injection hold' with hEq
        subst hEq
        exact holdIdNe
      · intro _ old' hold'
        rw [holdPtr] at hold'
        injection hold' with hEq
        subst hEq
        rw [hfree.2]
        exact Mem.free_kills hfree.1
      · intro hfalse
        rw [hon] at hfalse
        cases hfalse
      · intro id hidp hidold
        have hidOld : id ≠ oldP.prov.id := hidold oldP holdPtr
        rw [hfree.2]
        rw [Mem.free_other hfree.1 (id := id) hidOld]
        rw [hother2 id hidp]
        exact hother1 id hidp
    · have honF : st.base.onHeap = false := by
        cases h : st.base.onHeap <;> simp_all
      have hnonePtr : st.stackPtr = none := (hst.inlineStack honF).1
      have hm3Eq : ensureFreeMem st m2 = m2 := by
        unfold ensureFreeMem
        simp [honF]
      have hnew3 : ∃ c : Cell, m2.cells p.prov.id = some c ∧
          c.gen = p.prov.gen ∧ c.owner = .zig ∧
          c.extent = cap * fusedStackElemSize ∧ c.refs = 0 ∧ c.borrows = 0 ∧
          ∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
            p.Readable m2 j := by
        obtain ⟨c', hc', hgen', hown', hext', hrefs', hbors'⟩ := hnew2
        exact ⟨c', hc', hgen', hown', hext', hrefs', hbors', hread2⟩
      refine ⟨m2, hm3Eq, hwf2, hnew3, ?_, ?_, ?_, ?_⟩
      · intro old hold'
        rw [hnonePtr] at hold'
        cases hold'
      · intro htrue
        rw [honF] at htrue
        cases htrue
      · intro _ id hidp
        rw [hother2 id hidp]
        exact hother1 id hidp
      · intro id hidp _
        rw [hother2 id hidp]
        exact hother1 id hidp
  obtain ⟨m3, hm3def, hwf3, hnew3, holdIdNeAll, holdDead, inlineOther, frameOther⟩ := hfreeData
  -- Construct the grown receiver invariant.
  have hstackCell' : FusedDomStackCell (ensureGrowState st cap p) p m3 := by
    refine ⟨hoff, hwid, hcon, hbor, ?_⟩
    obtain ⟨c', hc', hgen', hown', hext', hrefs', hbors', hread'⟩ := hnew3
    refine ⟨c', hc', hgen', hown', ?_, hrefs', hbors', ?_⟩
    · simpa [ensureGrowState] using hext'
    · intro j hj
      exact hread' j hj
  have hscratch' : st.base.scratch.WF m3 := by
    apply ScratchState.WF_frame vscratch
    intro q hq
    obtain ⟨_, _, _, _, _, _, cq, hcq, _, _, _, _, _⟩ :=
      ScratchState.WF_some vscratch hq
    have hqIdNeP : q.prov.id ≠ p.prov.id := by
      intro hEq
      have hnone : m.cells q.prov.id = none := by
        rw [hEq]; exact hfresh
      rw [hcq] at hnone
      cases hnone
    have hqIdNeOld : ∀ old : Ptr, st.stackPtr = some old → q.prov.id ≠ old.prov.id := by
      intro old hold
      exact (hst.stackScratchDistinct old q hold hq).symm
    exact frameOther q.prov.id hqIdNeP hqIdNeOld
  have hcacheCellOld : ∀ cp : Ptr, st.cachePtr = some cp →
      FusedDomCacheCell st cp m := by
    intro cp hcp
    by_cases hkc : st.base.keyCache = none
    · have hnone := hst.cachePtrInv.1.mp hkc
      rw [hnone] at hcp
      cases hcp
    · obtain ⟨kc, hkcsome⟩ : ∃ kc, st.base.keyCache = some kc := by
        cases h : st.base.keyCache with
        | none => exact absurd h hkc
        | some kc => exact ⟨kc, rfl⟩
      obtain ⟨cp', hcpEq, hcellCP⟩ := hst.cachePtrInv.2 kc hkcsome
      rw [hcpEq] at hcp
      injection hcp with hEq
      subst hEq
      exact hcellCP
  have hcacheCell' : ∀ cp : Ptr, st.cachePtr = some cp →
      FusedDomCacheCell (ensureGrowState st cap p) cp m3 := by
    intro cp hcp
    have hcellOld := hcacheCellOld cp hcp
    have hcpIdNeP : cp.prov.id ≠ p.prov.id := by
      intro hEq
      have hnone : m.cells cp.prov.id = none := by
        rw [hEq]; exact hfresh
      obtain ⟨_, _, _, _, _, c, hc, _, _, _, _, _⟩ := hcellOld
      rw [hc] at hnone
      cases hnone
    have hcpIdNeOld : ∀ old : Ptr, st.stackPtr = some old → cp.prov.id ≠ old.prov.id := by
      intro old hold
      exact (hst.stackCacheDistinct old cp hold hcp).symm
    have hcellsEq : m3.cells cp.prov.id = m.cells cp.prov.id :=
      frameOther cp.prov.id hcpIdNeP hcpIdNeOld
    have hcellOld' : FusedDomCacheCell (ensureGrowState st cap p) cp m := by
      unfold FusedDomCacheCell at hcellOld ⊢
      simpa [ensureGrowState] using hcellOld
    have hcell := FusedDomCacheCell.of_cells hcellOld' hcellsEq
    exact hcell
  have hvalid' : FusedBuilderValid S m3 (ensureGrowState st cap p).base := by
    refine ⟨vrefs, ?_, ?_, vframes, vstarts, hscratch', ?_⟩
    · show st.base.refs.stack.length ≤ cap
      omega
    · show cap ≤ maxUsize
      exact hcapMax
    · intro kc hkcsome
      exact vkc kc (by simpa [ensureGrowState] using hkcsome)
  have hframesOrdered' : ((ensureGrowState st cap p).base.frames.map FusedFrame.start).Pairwise
      (· ≤ ·) := by
    simpa [ensureGrowState] using hst.framesOrdered
  have hcacheInv' : (ensureGrowState st cap p).base.keyCache = none ↔
      (ensureGrowState st cap p).cachePtr = none := by
    simp [ensureGrowState]
    exact hst.cachePtrInv.1
  have hcacheSome' : ∀ kc, (ensureGrowState st cap p).base.keyCache = some kc →
      ∃ cp : Ptr, (ensureGrowState st cap p).cachePtr = some cp ∧
        FusedDomCacheCell (ensureGrowState st cap p) cp m3 := by
    intro kc hkcsome
    have hkcsome' : st.base.keyCache = some kc := by simpa [ensureGrowState] using hkcsome
    obtain ⟨cp, hcp, _⟩ := hst.cachePtrInv.2 kc hkcsome'
    exact ⟨cp, by simpa [ensureGrowState] using hcp, hcacheCell' cp hcp⟩
  have hinv' : FusedDomInv S m3 (ensureGrowState st cap p) := by
    refine ⟨hwf3, hvalid', hframesOrdered', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      exact ⟨hcapPos, p, rfl, hstackCell'⟩
    · intro hfalse
      simp [ensureGrowState] at hfalse
    · exact ⟨hcacheInv', hcacheSome'⟩
    · simpa [ensureGrowState] using hst.refsCacheEmpty
    · intro o
      simpa [ensureGrowState, FusedDomState.trackedOccurs,
        FusedDomState.trackedIds] using hst.trackedBound o
    · intro sp cp hsp hcp
      simp [ensureGrowState] at hsp
      rw [← hsp]
      intro hEqId
      have hnone : m.cells cp.prov.id = none := by
        rw [← hEqId]; exact hfresh
      obtain ⟨_, _, _, _, _, c, hc, _, _, _, _, _⟩ := hcacheCellOld cp hcp
      rw [hc] at hnone
      cases hnone
    · intro sp q hsp hq
      simp [ensureGrowState] at hsp
      rw [← hsp]
      obtain ⟨_, _, _, _, _, _, cq, hcq, _, _, _, _, _⟩ :=
        ScratchState.WF_some vscratch hq
      intro hEqId
      have hnone : m.cells q.prov.id = none := by
        rw [← hEqId]; exact hfresh
      rw [hcq] at hnone
      cases hnone
    · intro cp q hcp hq
      exact hst.cacheScratchDistinct cp q hcp hq
  exact ⟨m2, m3, hcopyMemEq, hm3def, hwf3, hinv', rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hnew3, holdIdNeAll, holdDead, inlineOther, frameOther⟩

private theorem sliceAlloc_ok_none_any {A : AllocOp} {m m1 : Mem}
    {elemSize len outLen : Nat}
    (h : sliceAlloc A m elemSize len = .ok none outLen m1) :
    outLen = len ∧ m1 = m := by
  unfold sliceAlloc at h
  by_cases hz : len = 0
  · rw [if_pos hz] at h
    injection h with _ hout hm
    exact ⟨hout.symm.trans hz.symm, hm.symm⟩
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
              simp [ha] at h

private theorem ensure_inline_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st)
    (honF : st.base.onHeap = false) (hle : st.base.refs.stack.length + 1 ≤ fusedInlineNodes) :
    FusedDomInv S m (ensureInlineState st) := by
  have hv := hst.valid
  rcases hv with ⟨hvrefs, hvstack, hvmax, hvfrm, hvstarts, hvscratch, hvkc⟩
  have hstackLe : st.base.refs.stack.length ≤ fusedInlineNodes := by omega
  have hbool : (ensureInlineState st).base.onHeap = false := by
    simp [ensureInlineState, honF]
  refine ⟨hst.wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hvrefs, hstackLe, ?_, hvfrm, hvstarts, hvscratch, ?_⟩
    · show fusedInlineNodes ≤ maxUsize
      decide
    · intro kc hkc
      exact hvkc kc (by simpa [ensureInlineState] using hkc)
  · simpa [ensureInlineState] using hst.framesOrdered
  · intro htrue
    change st.base.onHeap = true at htrue
    rw [honF] at htrue
    cases htrue
  · intro _
    have hnonePtr : st.stackPtr = none := (hst.inlineStack honF).1
    exact ⟨by simpa [ensureInlineState] using hnonePtr, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simpa [ensureInlineState] using hst.cachePtrInv.1
    · intro kc hkc
      obtain ⟨cp, hcp, hcell⟩ := hst.cachePtrInv.2 kc
        (by simpa [ensureInlineState] using hkc)
      exact ⟨cp, hcp, hcell⟩
  · simpa [ensureInlineState] using hst.refsCacheEmpty
  · intro o
    simpa [ensureInlineState, FusedDomState.trackedOccurs,
      FusedDomState.trackedIds] using hst.trackedBound o
  · intro sp cp hsp _
    have hnonePtr : st.stackPtr = none := (hst.inlineStack honF).1
    have hfalse : False := by simpa [ensureInlineState, hnonePtr] using hsp
    exact False.elim hfalse
  · intro sp q hsp _
    have hnonePtr : st.stackPtr = none := (hst.inlineStack honF).1
    have hfalse : False := by simpa [ensureInlineState, hnonePtr] using hsp
    exact False.elim hfalse
  · intro cp q hcp hq
    exact hst.cacheScratchDistinct cp q hcp hq

private theorem ensure_fail_clause {S : Singletons} {m m' : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st) (hm : m' = m) :
    m' = m ∧ FusedDomInv S m st :=
  ⟨hm, hst⟩

/-- Source `Fused.ensure` contract: fit returns unchanged; inline transition
installs inline capacity 64 with no memory change; growth performs overflow
handling, allocates an 8-byte-element slice of the fourfold capacity, copies the
active prefix, frees the old heap buffer only when `on_heap`, and leaves
ownership, frames, pending, scratch, key cache and cache flag unchanged.
Failure leaves memory and receiver unchanged. -/
theorem Fused_ensure_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hwf : m.WF) (hst : FusedDomInv S m st) (need : Nat) :
    (match FusedEnsureDenotes A m st need with
    | .fail m' => m' = m ∧ FusedDomInv S m st
    | .ok st' m' =>
        m'.WF ∧ FusedDomInv S m' st' ∧
        st'.base.refs = st.base.refs ∧
        st'.base.frames = st.base.frames ∧
        st'.base.pending = st.base.pending ∧
        st'.base.scratch = st.base.scratch ∧
        st'.base.keyCache = st.base.keyCache ∧
        st'.base.cacheEnabled = st.base.cacheEnabled ∧
        (need ≤ st.base.stackCap → st' = st ∧ m' = m) ∧
        (st.base.stackCap < need ∧ st.base.onHeap = false ∧ need ≤ fusedInlineNodes →
          st'.base.stackCap = fusedInlineNodes ∧ st'.stackPtr = none ∧ m' = m) ∧
        (st.base.stackCap < need →
          ¬ (st.base.onHeap = false ∧ need ≤ fusedInlineNodes) →
          ∃ cap : Nat, ∃ pp : Ptr, ∃ cell : Cell,
            fusedGrowCap (fusedEnsureStartCap st) need = some cap ∧
            need ≤ cap ∧
            st'.base.stackCap = cap ∧ st'.base.onHeap = true ∧
            st'.stackPtr = some pp ∧
            (∀ old : Ptr, st.stackPtr = some old → old.prov.id ≠ pp.prov.id) ∧
            m'.cells pp.prov.id = some cell ∧
            cell.gen = pp.prov.gen ∧ cell.owner = .zig ∧
            cell.extent = cap * fusedStackElemSize ∧
            cell.refs = 0 ∧ cell.borrows = 0 ∧
            (∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
              pp.Readable m' j) ∧
            (st.base.onHeap = true → ∀ old' : Ptr, st.stackPtr = some old' →
              m'.cells old'.prov.id = none) ∧
            (st.base.onHeap = true → ∀ old' : Ptr, st.stackPtr = some old' →
              ∀ id : AllocId, id ≠ pp.prov.id → id ≠ old'.prov.id →
                m'.cells id = m.cells id) ∧
            (st.base.onHeap = false → ∀ id : AllocId, id ≠ pp.prov.id →
              m'.cells id = m.cells id))) := by
  by_cases hfit : need ≤ st.base.stackCap
  · have hDen : FusedEnsureDenotes A m st need = .ok st m := by
      simp [FusedEnsureDenotes, if_pos hfit]
    rw [hDen]
    refine ⟨hst.wf, hst, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro _; exact ⟨rfl, rfl⟩
    · intro h
      obtain ⟨hgt, -, -⟩ := h
      exact False.elim (by omega)
    · intro hgt
      exact False.elim (by omega)
  · have hgt : st.base.stackCap < need := by omega
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · have hDen : FusedEnsureDenotes A m st need = .ok (ensureInlineState st) m := by
        simp [FusedEnsureDenotes, if_neg hfit, if_pos hinl]
      rw [hDen]
      have honF := hinl.1
      have hle := hinl.2
      have hinv' : FusedDomInv S m (ensureInlineState st) := by
        apply ensure_inline_inv hst honF
        have hstackLe : st.base.refs.stack.length ≤ st.base.stackCap := hst.valid.2.1
        omega
      refine ⟨hst.wf, hinv', rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro h; exact absurd h hfit
      · intro h
        obtain ⟨-, -, hle⟩ := h
        exact ⟨rfl, by simpa [ensureInlineState] using (hst.inlineStack honF).1, rfl⟩
      · intro _ hnot; exact absurd hinl hnot
    · cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none =>
          have hDen : FusedEnsureDenotes A m st need = .fail m := by
            unfold FusedEnsureDenotes
            rw [if_neg hfit, if_neg hinl]
            dsimp only
            rw [hg]
          rw [hDen]
          exact ensure_fail_clause hst rfl
      | some cap =>
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail m' =>
              have hDen : FusedEnsureDenotes A m st need = .fail m' := by
                unfold FusedEnsureDenotes
                rw [if_neg hfit, if_neg hinl]
                dsimp only
                rw [hg]
                dsimp only
                rw [hs]
              rw [hDen]
              exact ensure_fail_clause hst (sliceAlloc_fail_unchanged hs)
          | ok ptr len m1 =>
              cases ptr with
              | none =>
                  have hDen : FusedEnsureDenotes A m st need = .fail m1 := by
                    unfold FusedEnsureDenotes
                    rw [if_neg hfit, if_neg hinl]
                    dsimp only
                    rw [hg]
                    dsimp only
                    rw [hs]
                  rw [hDen]
                  have hshape := sliceAlloc_ok_none_any hs
                  exact ensure_fail_clause hst hshape.2
              | some p =>
                  obtain ⟨m2, m3, hcopyEq, hfreeEq, hwf3, hinv3,
                    hbaseRefs, hbaseFrames, hbasePending, hbaseScratch,
                    hbaseKeyCache, hbaseCacheEnabled, hcapSet, honSet,
                    hptrSet, hnewCell, holdNe, holdDead, inlineOther,
                    frameOther⟩ :=
                    ensure_grow_spec hA hst hgt hinl hg hs
                  have hDen : FusedEnsureDenotes A m st need =
                      .ok (ensureGrowState st cap p) m3 := by
                    unfold FusedEnsureDenotes
                    rw [if_neg hfit, if_neg hinl]
                    dsimp only
                    rw [hg]
                    dsimp only
                    rw [hs]
                    dsimp only
                    rw [hcopyEq, hfreeEq]
                  rw [hDen]
                  dsimp only
                  refine ⟨hwf3, hinv3, hbaseRefs, hbaseFrames, hbasePending,
                    hbaseScratch, hbaseKeyCache, hbaseCacheEnabled, ?_, ?_, ?_⟩
                  · intro h; exact absurd h hfit
                  · intro h
                    obtain ⟨-, honF, hle⟩ := h
                    exact absurd ⟨honF, hle⟩ hinl
                  · intro _ hnot
                    obtain ⟨cell, hcellp, hcellgen, hcellown, hcellext,
                      hcellrefs, hcellbor, hcellread⟩ := hnewCell
                    have hstartMax' : fusedEnsureStartCap st ≤ maxUsize := by
                      unfold fusedEnsureStartCap
                      by_cases hz : st.base.stackCap = 0
                      · rw [if_pos hz]; decide
                      · rw [if_neg hz]; exact hst.valid.2.2.1
                    have hneedCap : need ≤ cap := (fusedGrowCap_some hstartMax' hg).1
                    refine ⟨cap, p, cell, rfl, hneedCap, rfl, rfl, rfl, holdNe,
                      hcellp, hcellgen, hcellown, hcellext, hcellrefs, hcellbor,
                      hcellread, holdDead, ?_, inlineOther⟩
                    intro _ old' hold' id hidp hidold
                    exact frameOther id hidp (by
                      intro old hold
                      have hOldEq : some old = some old' := hold.symm.trans hold'
                      injection hOldEq with hOldEq'
                      rw [hOldEq']
                      exact hidold)

/-- Source `Fused.reserve` delegates directly to `ensure`. -/
def FusedReserveDenotes (A : AllocOp) (m : Mem) (st : FusedDomState)
    (need : Nat) : FusedEnsureResult :=
  FusedEnsureDenotes A m st need

theorem Fused_reserve_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hwf : m.WF) (hst : FusedDomInv S m st) (need : Nat) :
    FusedReserveDenotes A m st need = FusedEnsureDenotes A m st need ∧
    (match FusedReserveDenotes A m st need with
    | .fail m' => m' = m ∧ FusedDomInv S m st
    | .ok st' m' =>
        m'.WF ∧ FusedDomInv S m' st' ∧
        st'.base.refs = st.base.refs ∧
        st'.base.frames = st.base.frames ∧
        st'.base.pending = st.base.pending ∧
        st'.base.scratch = st.base.scratch ∧
        st'.base.keyCache = st.base.keyCache ∧
        st'.base.cacheEnabled = st.base.cacheEnabled ∧
        (need ≤ st.base.stackCap → st' = st ∧ m' = m) ∧
        (st.base.stackCap < need ∧ st.base.onHeap = false ∧ need ≤ fusedInlineNodes →
          st'.base.stackCap = fusedInlineNodes ∧ st'.stackPtr = none ∧ m' = m) ∧
        (st.base.stackCap < need →
          ¬ (st.base.onHeap = false ∧ need ≤ fusedInlineNodes) →
          ∃ cap : Nat, ∃ pp : Ptr, ∃ cell : Cell,
            fusedGrowCap (fusedEnsureStartCap st) need = some cap ∧
            need ≤ cap ∧
            st'.base.stackCap = cap ∧ st'.base.onHeap = true ∧
            st'.stackPtr = some pp ∧
            (∀ old : Ptr, st.stackPtr = some old → old.prov.id ≠ pp.prov.id) ∧
            m'.cells pp.prov.id = some cell ∧
            cell.gen = pp.prov.gen ∧ cell.owner = .zig ∧
            cell.extent = cap * fusedStackElemSize ∧
            cell.refs = 0 ∧ cell.borrows = 0 ∧
            (∀ j, j < st.base.refs.stack.length * fusedStackElemSize →
              pp.Readable m' j) ∧
            (st.base.onHeap = true → ∀ old' : Ptr, st.stackPtr = some old' →
              m'.cells old'.prov.id = none) ∧
            (st.base.onHeap = true → ∀ old' : Ptr, st.stackPtr = some old' →
              ∀ id : AllocId, id ≠ pp.prov.id → id ≠ old'.prov.id →
                m'.cells id = m.cells id) ∧
            (st.base.onHeap = false → ∀ id : AllocId, id ≠ pp.prov.id →
              m'.cells id = m.cells id))) := by
  exact ⟨rfl, Fused_ensure_contract hA hwf hst need⟩

private theorem stackIds_append_some (f : FusedRefs) (a : ObjId) :
    ({ f with stack := f.stack ++ [some a] } : FusedRefs).stackIds =
      f.stackIds ++ [a] := by
  unfold FusedRefs.stackIds
  simp [List.filterMap_append]

private theorem stackIds_append_none (f : FusedRefs) :
    ({ f with stack := f.stack ++ [none] } : FusedRefs).stackIds =
      f.stackIds := by
  unfold FusedRefs.stackIds
  simp [List.filterMap_append]

private theorem rootOccurs_some (a o : ObjId) :
    rootOccurs (some a) o = (if a = o then 1 else 0) := by
  unfold rootOccurs
  exact dom_node_occur a o

private theorem rootOccurs_none (o : ObjId) : rootOccurs none o = 0 := by
  unfold rootOccurs
  exact dom_occurs_nil o

def pushTrackedInc (value : Option ObjId) (o : ObjId) : Nat :=
  match value with
  | none => 0
  | some a => if a = o then 1 else 0

def pushFrames (frames : List FusedFrame) (value : Option ObjId) :
    List FusedFrame :=
  match value with
  | none => if frames = [] then [] else markLastFailed frames
  | some _ => frames

def pushFramesNe (frames : List FusedFrame) (value : Option ObjId) :
    List FusedFrame :=
  match value with
  | none => markLastFailed frames
  | some _ => frames

private theorem pushStack_tracked_occurs (st : FusedDomState)
    (value : Option ObjId) (o : ObjId) :
    (st.pushStack value).trackedOccurs o =
      st.trackedOccurs o + pushTrackedInc value o := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds FusedDomState.pushStack
  dsimp only
  cases value with
  | none =>
      have hstack : ({ st.base.refs with stack := st.base.refs.stack ++ [none] } : FusedRefs).stackIds =
          st.base.refs.stackIds := by
        simpa using stackIds_append_none st.base.refs
      simp only [hstack, List.append_assoc, pushTrackedInc, dom_occurs_append]
      omega
  | some a =>
      have hstack : ({ st.base.refs with stack := st.base.refs.stack ++ [some a] } : FusedRefs).stackIds =
          st.base.refs.stackIds ++ [a] := by
        simpa using stackIds_append_some st.base.refs a
      simp only [hstack, List.append_assoc, pushTrackedInc, dom_occurs_append,
        dom_node_occur]
      by_cases hao : a = o
      · simp [hao] <;> omega
      · simp [hao] <;> omega

private theorem pushStack_frames_eq (st : FusedDomState)
    (value : Option ObjId) :
    (st.pushStack value).base.frames = pushFrames st.base.frames value := by
  cases value <;> rfl

private theorem pushStack_frames_ordered {st : FusedDomState}
    (hord : (st.base.frames.map FusedFrame.start).Pairwise (· ≤ ·))
    (value : Option ObjId) :
    ((st.pushStack value).base.frames.map FusedFrame.start).Pairwise (· ≤ ·) := by
  rw [pushStack_frames_eq]
  unfold pushFrames
  cases value with
  | some _ => exact hord
  | none =>
      by_cases hempty : st.base.frames = []
      · simp [hempty]
      · simp only [hempty, if_false]
        rw [markLastFailed_starts]
        exact hord


private theorem markLastFailed_start_mem (frames : List FusedFrame)
    (g : FusedFrame) (hg : g ∈ markLastFailed frames) :
    ∃ f ∈ frames, f.start = g.start := by
  induction frames with
  | nil => cases hg
  | cons f rest ih =>
      cases rest with
      | nil =>
          have hgEq : g = { f with failed := true } := by
            simpa [markLastFailed] using hg
          subst hgEq
          exact ⟨f, by simp, rfl⟩
      | cons g0 gs =>
          simp only [markLastFailed, List.mem_cons] at hg
          rcases hg with hEq | htail
          · rw [hEq]
            exact ⟨f, by simp, rfl⟩
          · obtain ⟨h', hmem, hstart⟩ := ih htail
            exact ⟨h', by simp [hmem], hstart⟩

private theorem push_stack_step {S : Singletons} {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st)
    (hlt : st.base.refs.stack.length < st.base.stackCap)
    (value : Option ObjId)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o) :
    let st1 := st.pushStack value
    let m1 := writeStackSlotMem st m st.base.refs.stack.length
    m1.WF ∧ FusedDomInv S m1 st1 ∧
      st1.base.refs.inv = st.base.refs.inv ∧
      st1.base.refs.root = st.base.refs.root ∧
      st1.base.refs.stack = st.base.refs.stack ++ [value] ∧
      st1.base.refs.cache = st.base.refs.cache ∧
      st1.base.stackCap = st.base.stackCap ∧
      st1.base.onHeap = st.base.onHeap ∧
      st1.stackPtr = st.stackPtr ∧
      st1.base.keyCache = st.base.keyCache ∧
      st1.base.scratch = st.base.scratch ∧
      st1.base.cacheEnabled = st.base.cacheEnabled ∧
      st1.base.pending = st.base.pending ∧
      st1.base.frames = pushFrames st.base.frames value ∧
      (st.base.onHeap = false → m1 = m) ∧
      (st.base.onHeap = true → ∃ p : Ptr, ∃ m' : Mem,
        st.stackPtr = some p ∧ st1.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize m = .ok m' ∧ m1 = m' ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m1 j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = m.cells id)) ∧
      (∀ o, st1.trackedOccurs o = st.trackedOccurs o + pushTrackedInc value o) := by
  intro st1 m1
  have hfields : st1.base.refs.inv = st.base.refs.inv ∧
      st1.base.refs.root = st.base.refs.root ∧
      st1.base.refs.stack = st.base.refs.stack ++ [value] ∧
      st1.base.refs.cache = st.base.refs.cache ∧
      st1.base.stackCap = st.base.stackCap ∧
      st1.base.onHeap = st.base.onHeap ∧
      st1.stackPtr = st.stackPtr ∧
      st1.base.keyCache = st.base.keyCache ∧
      st1.base.scratch = st.base.scratch ∧
      st1.base.cacheEnabled = st.base.cacheEnabled ∧
      st1.base.pending = st.base.pending ∧
      st1.base.frames = pushFrames st.base.frames value := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    cases value <;> rfl
  rcases hfields with ⟨hinvEq, hrootEq, hstackEq, hcacheEq, hcapEq, honEq,
    hptrEq, hkeyEq, hscratchEq, hcacheEnEq, hpendingEq, hframesEq⟩
  have htracked' : ∀ o, st1.trackedOccurs o = st.trackedOccurs o + pushTrackedInc value o := by
    intro o
    have h := pushStack_tracked_occurs st value o
    change (st.pushStack value).trackedOccurs o =
      st.trackedOccurs o + pushTrackedInc value o
    exact h
  -- memory properties
  have hmem : m1.WF ∧
      (st.base.onHeap = false → m1 = m) ∧
      (st.base.onHeap = true → ∃ p : Ptr, ∃ m' : Mem,
        st.stackPtr = some p ∧ st1.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize m = .ok m' ∧ m1 = m' ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m1 j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = m.cells id)) := by
    by_cases hon : st.base.onHeap = true
    · obtain ⟨hcapPos, p, hptr, hcell⟩ := hst.heapStack hon
      obtain ⟨m', hwr, hwriteEq, hwf', hother', hreadOld', hreadNew', hmeta'⟩ :=
        writeRange_stack_slot_spec hst.wf hptr hcell hlt
      have hm1eq : m1 = m' := hwriteEq
      have hst1ptr : st1.stackPtr = some p := by
        rw [hptrEq, hptr]
      refine ⟨by rw [hm1eq]; exact hwf', ?_, ?_⟩
      · intro hfalse
        rw [hon] at hfalse
        cases hfalse
      · intro _
        refine ⟨p, m', hptr, hst1ptr, hwr, hm1eq, ?_, ?_⟩
        · rw [hm1eq]; exact hreadNew'
        · rw [hm1eq]; exact hother'
    · have honF : st.base.onHeap = false := by
        cases h : st.base.onHeap <;> simp_all
      have hnonePtr : st.stackPtr = none := (hst.inlineStack honF).1
      have hm1eq : m1 = m := by
        change writeStackSlotMem st m st.base.refs.stack.length = m
        unfold writeStackSlotMem
        simp [hnonePtr]
      refine ⟨by rw [hm1eq]; exact hst.wf, ?_, ?_⟩
      · intro _; exact hm1eq
      · intro htrue
        rw [honF] at htrue
        cases htrue
  obtain ⟨hwf1, mInlineEq, mHeapSpec⟩ := hmem
  -- combined tracked bound after the append
  have htrackedBound' : ∀ o, st1.trackedOccurs o ≤ st1.base.refs.inv.owned.occurs o := by
    intro o
    rw [htracked' o, hinvEq]
    cases value with
    | none => simpa [pushTrackedInc] using hst.trackedBound o
    | some a =>
        by_cases hao : a = o
        · have hsl := hslack o (by simp [hao])
          simpa [pushTrackedInc, hao] using hsl
        · simpa [pushTrackedInc, hao] using hst.trackedBound o
  have hownedBound' : st1.base.refs.OwnedBound := by
    intro o
    have hcacheOcc : st1.base.refs.cache.occurs o = 0 := by
      rw [hcacheEq, hst.refsCacheEmpty]
      rfl
    have htr := dom_tracked_eq_refs_root_cache st1 o
    have hb := htrackedBound' o
    have hkcNonneg : 0 ≤ (match st1.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) := by
      cases st1.base.keyCache <;> simp
    change st1.base.refs.cache.occurs o + st1.base.refs.stackIds.occurs o +
      rootOccurs st1.base.refs.root o ≤ st1.base.refs.inv.owned.occurs o
    rw [hcacheOcc]
    rw [htr] at hb
    omega
  have hmulti : Invocation.MultiSafe S st1.base.refs.inv := by
    rw [hinvEq]; exact hst.valid.1.1
  have hvalid' : FusedBuilderValid S m1 st1.base := by
    rcases hst.valid with ⟨hrefs, hstackcap, hmax, hframes, hstarts, hscratch, hkc⟩
    refine ⟨⟨hmulti, hownedBound'⟩, ?_, hmax, ?_, ?_, ?_, ?_⟩
    · rw [hstackEq, List.length_append]
      simp only [List.length_singleton]
      omega
    · rw [hframesEq]
      unfold pushFrames
      cases value with
      | none =>
          by_cases hempty : st.base.frames = []
          · simp [hempty, hframes]
          · simp only [hempty, if_false]
            rw [markLastFailed_length]
            exact hframes
      | some _ => exact hframes
    · intro f hf
      rw [hstackEq, List.length_append]
      simp only [List.length_singleton]
      rw [hframesEq] at hf
      unfold pushFrames at hf
      cases value with
      | some _ =>
          have hf' : f ∈ st.base.frames := hf
          have := hstarts f hf'
          omega
      | none =>
          by_cases hempty : st.base.frames = []
          · simp [hempty] at hf
          · simp only [hempty, if_false] at hf
            obtain ⟨g0, hg0, hstartEq⟩ := markLastFailed_start_mem st.base.frames f hf
            have := hstarts g0 hg0
            omega
    · rw [hscratchEq]
      by_cases hon : st.base.onHeap = true
      · obtain ⟨p, m', hptr, hst1ptr, hwr, hm1eq, hreadNew, hother⟩ := mHeapSpec hon
        apply ScratchState.WF_frame hscratch
        intro q hq
        obtain ⟨_, _, _, _, _, _, cq, hcq, _, _, _, _, _⟩ :=
          ScratchState.WF_some hscratch hq
        have hqIdNeP : q.prov.id ≠ p.prov.id :=
          (hst.stackScratchDistinct p q hptr hq).symm
        exact hother q.prov.id hqIdNeP
      · have honF : st.base.onHeap = false := by
          cases h : st.base.onHeap <;> simp_all
        rw [mInlineEq honF]
        exact hscratch
    · intro kc hkcsome
      rw [hkeyEq] at hkcsome
      exact hkc kc hkcsome
  have hframesOrd' : (st1.base.frames.map FusedFrame.start).Pairwise (· ≤ ·) := by
    rw [hframesEq]
    unfold pushFrames
    cases value with
    | none =>
        by_cases hempty : st.base.frames = []
        · simp [hempty]
        · simp only [hempty, if_false]
          rw [markLastFailed_starts]
          exact hst.framesOrdered
    | some _ => exact hst.framesOrdered
  have hheapInv' : st1.base.onHeap = true →
      0 < st1.base.stackCap ∧ ∃ p : Ptr,
        st1.stackPtr = some p ∧ FusedDomStackCell st1 p m1 := by
    intro hon1
    rw [honEq] at hon1
    obtain ⟨hcapPos, p0, hptr0, hcell0⟩ := hst.heapStack hon1
    obtain ⟨m', hwr, hwriteEq, hwf', hother', hreadOld', hreadNew', hmeta'⟩ :=
      writeRange_stack_slot_spec hst.wf hptr0 hcell0 hlt
    have hm1eq : m1 = m' := hwriteEq
    have hst1ptr : st1.stackPtr = some p0 := by rw [hptrEq, hptr0]
    rw [hcapEq]
    refine ⟨hcapPos, p0, hst1ptr, ?_⟩
    obtain ⟨hoff, hwid, hcon, hbor, c0, hc0, hgen0, hown0, hext0, hrefs0, hbors0, _⟩ := hcell0
    obtain ⟨c', hc', hgen', hext', hown', hrefs', hbors'⟩ :=
      hmeta' c0 hc0
    refine ⟨hoff, hwid, hcon, hbor, c', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm1eq]; exact hc'
    · rw [hgen']; exact hgen0
    · rw [hown']; exact hown0
    · rw [hext']; exact hext0
    · rw [hrefs']; exact hrefs0
    · rw [hbors']; exact hbors0
    · intro j hj
      rw [hstackEq] at hj
      simp only [List.length_append, List.length_singleton] at hj
      rw [hm1eq]
      exact hreadNew' j hj
  have hcptrEq' : st1.cachePtr = st.cachePtr := by rfl
  have hinv' : FusedDomInv S m1 st1 := by
    refine ⟨hwf1, hvalid', hframesOrd', hheapInv', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro honF
      rw [honEq] at honF
      obtain ⟨hnone, hcapIn⟩ := hst.inlineStack honF
      exact ⟨by rw [hptrEq, hnone], by rw [hcapEq]; exact hcapIn⟩
    · refine ⟨?_, ?_⟩
      · rw [hkeyEq, hcptrEq']
        exact hst.cachePtrInv.1
      · intro kc hkcsome
        rw [hkeyEq] at hkcsome
        obtain ⟨cp, hcp, hcellCP⟩ := hst.cachePtrInv.2 kc hkcsome
        refine ⟨cp, by rw [hcptrEq']; exact hcp, ?_⟩
        have hcellCP' : FusedDomCacheCell st1 cp m := by
          have hce : st1.cacheElemSize = st.cacheElemSize := rfl
          unfold FusedDomCacheCell at hcellCP ⊢
          simp only [hce]
          exact hcellCP
        refine FusedDomCacheCell.of_cells hcellCP' ?_
        by_cases hon : st.base.onHeap = true
        · obtain ⟨p, m', hptr, hst1ptr, hwr, hm1eq, hreadNew, hother⟩ := mHeapSpec hon
          have hcpIdNeP : cp.prov.id ≠ p.prov.id :=
            (hst.stackCacheDistinct p cp hptr hcp).symm
          exact hother cp.prov.id hcpIdNeP
        · have honF : st.base.onHeap = false := by
            cases h : st.base.onHeap <;> simp_all
          rw [mInlineEq honF]
    · rw [hcacheEq]
      exact hst.refsCacheEmpty
    · exact htrackedBound'
    · intro sp cp hsp hcp
      rw [hptrEq] at hsp
      rw [hcptrEq'] at hcp
      exact hst.stackCacheDistinct sp cp hsp hcp
    · intro sp q hsp hq
      rw [hptrEq] at hsp
      rw [hscratchEq] at hq
      exact hst.stackScratchDistinct sp q hsp hq
    · intro cp q hcp hq
      rw [hcptrEq'] at hcp
      rw [hscratchEq] at hq
      exact hst.cacheScratchDistinct cp q hcp hq
  exact ⟨hwf1, hinv', hinvEq, hrootEq, hstackEq, hcacheEq, hcapEq, honEq,
    hptrEq, hkeyEq, hscratchEq, hcacheEnEq, hpendingEq, hframesEq,
    mInlineEq, mHeapSpec, htracked'⟩

def FusedDomState.setRoot (st : FusedDomState) (value : Option ObjId) :
    FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with root := value } } }

private theorem push_root_step {S : Singletons} {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st)
    (value : Option ObjId)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o) :
    let st1 := st.setRoot value
    FusedDomInv S m st1 ∧
      st1.base.refs.inv = st.base.refs.inv ∧
      st1.base.refs.root = value ∧
      st1.base.refs.stack = st.base.refs.stack ∧
      st1.base.refs.cache = st.base.refs.cache ∧
      st1.base.frames = st.base.frames ∧
      st1.base.stackCap = st.base.stackCap ∧
      st1.base.onHeap = st.base.onHeap ∧
      st1.stackPtr = st.stackPtr ∧
      st1.cachePtr = st.cachePtr ∧
      st1.base.keyCache = st.base.keyCache ∧
      st1.base.scratch = st.base.scratch ∧
      st1.base.pending = st.base.pending ∧
      st1.base.cacheEnabled = st.base.cacheEnabled ∧
      (∀ o, st1.trackedOccurs o ≤ st.base.refs.inv.owned.occurs o) ∧
      (∀ o, st1.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o) := by
  intro st1
  have hfields : st1.base.refs.inv = st.base.refs.inv ∧
      st1.base.refs.root = value ∧
      st1.base.refs.stack = st.base.refs.stack ∧
      st1.base.refs.cache = st.base.refs.cache ∧
      st1.base.frames = st.base.frames ∧
      st1.base.stackCap = st.base.stackCap ∧
      st1.base.onHeap = st.base.onHeap ∧
      st1.stackPtr = st.stackPtr ∧
      st1.cachePtr = st.cachePtr ∧
      st1.base.keyCache = st.base.keyCache ∧
      st1.base.scratch = st.base.scratch ∧
      st1.base.pending = st.base.pending ∧
      st1.base.cacheEnabled = st.base.cacheEnabled := by
    simp [st1, FusedDomState.setRoot]
  rcases hfields with ⟨hinvEq, hrootEq, hstackEq, hcacheEq, hframesEq, hcapEq,
    honEq, hptrEq, hcptrEq, hkeyEq, hscratchEq, hpendingEq, hcacheEnEq⟩
  have htrackedBound' : ∀ o, st1.trackedOccurs o ≤ st1.base.refs.inv.owned.occurs o := by
    intro o
    rw [hinvEq]
    have htrOld := dom_tracked_eq_refs_root_cache st o
    have htrNew := dom_tracked_eq_refs_root_cache st1 o
    have hstackOcc : st1.base.refs.stackIds.occurs o = st.base.refs.stackIds.occurs o := by
      have hstackIds : st1.base.refs.stackIds = st.base.refs.stackIds := by
        simp [FusedRefs.stackIds, hstackEq]
      rw [hstackIds]
    have hkcOcc : (match st1.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) =
        (match st.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) := by
      rw [hkeyEq]
    have hrootNew : rootOccurs st1.base.refs.root o = rootOccurs value o := by
      rw [hrootEq]
    have hb := hst.trackedBound o
    rw [htrOld] at hb
    rw [htrNew, hstackOcc, hkcOcc, hrootNew]
    cases value with
    | none =>
        simp only [rootOccurs_none, Nat.add_zero]
        omega
    | some a =>
        by_cases hao : a = o
        · rw [rootOccurs_some, if_pos hao]
          have hsl := hslack o (by simp [hao])
          rw [htrOld] at hsl
          omega
        · rw [rootOccurs_some, if_neg hao]
          omega
  have hownedBound' : st1.base.refs.OwnedBound := by
    intro o
    have hcacheOcc : st1.base.refs.cache.occurs o = 0 := by
      rw [hcacheEq, hst.refsCacheEmpty]; rfl
    have htr := dom_tracked_eq_refs_root_cache st1 o
    have hb := htrackedBound' o
    have hkcNonneg : 0 ≤ (match st1.base.keyCache with
        | none => 0
        | some kc => kc.ids.occurs o) := by
      cases st1.base.keyCache <;> simp
    change st1.base.refs.cache.occurs o + st1.base.refs.stackIds.occurs o +
      rootOccurs st1.base.refs.root o ≤ st1.base.refs.inv.owned.occurs o
    rw [hcacheOcc]
    rw [htr] at hb
    omega
  have hmulti : Invocation.MultiSafe S st1.base.refs.inv := by
    rw [hinvEq]; exact hst.valid.1.1
  have hvalid' : FusedBuilderValid S m st1.base := by
    rcases hst.valid with ⟨hrefs, hstacklen, hmax, hframes, hstarts, hscratch, hkc⟩
    refine ⟨⟨hmulti, hownedBound'⟩, ?_, hmax, ?_, ?_, ?_, ?_⟩
    · rw [hstackEq]; exact hstacklen
    · rw [hframesEq]; exact hframes
    · intro f hf
      rw [hframesEq] at hf
      have := hstarts f hf
      rw [hstackEq]
      exact this
    · rw [hscratchEq]; exact hscratch
    · intro kc hkcsome
      rw [hkeyEq] at hkcsome
      exact hkc kc hkcsome
  have hinv' : FusedDomInv S m st1 := by
    refine ⟨hst.wf, hvalid', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hframesEq]; exact hst.framesOrdered
    · intro hon
      rw [honEq] at hon
      obtain ⟨hcapPos, p, hptr, hcell⟩ := hst.heapStack hon
      rw [hcapEq]
      refine ⟨hcapPos, p, by rw [hptrEq]; exact hptr, ?_⟩
      unfold FusedDomStackCell at hcell ⊢
      simpa [st1, FusedDomState.setRoot, hcapEq] using hcell
    · intro honF
      rw [honEq] at honF
      obtain ⟨hnone, hcapIn⟩ := hst.inlineStack honF
      rw [hcapEq]
      exact ⟨by rw [hptrEq]; exact hnone, hcapIn⟩
    · refine ⟨?_, ?_⟩
      · constructor
        · intro hkc
          have hkc' : st.base.keyCache = none := by simpa [hkeyEq] using hkc
          have hcp := hst.cachePtrInv.1.mp hkc'
          simpa [st1, FusedDomState.setRoot, hcptrEq] using hcp
        · intro hcpnone
          have hcp' : st.cachePtr = none := by simpa [st1, FusedDomState.setRoot, hcptrEq] using hcpnone
          have hkc := hst.cachePtrInv.1.mpr hcp'
          simpa [hkeyEq] using hkc
      · intro kc hkcsome
        have hkcsome' : st.base.keyCache = some kc := by simpa [hkeyEq] using hkcsome
        obtain ⟨cp, hcp, hcellCP⟩ := hst.cachePtrInv.2 kc hkcsome'
        refine ⟨cp, by simpa [st1, FusedDomState.setRoot, hcptrEq] using hcp, ?_⟩
        unfold FusedDomCacheCell at hcellCP ⊢
        simpa [st1, FusedDomState.setRoot, hcapEq] using hcellCP
    · rw [hcacheEq]; exact hst.refsCacheEmpty
    · exact htrackedBound'
    · intro sp cp hsp hcp
      rw [hptrEq] at hsp
      rw [hcptrEq] at hcp
      exact hst.stackCacheDistinct sp cp hsp hcp
    · intro sp q hsp hq
      rw [hptrEq] at hsp
      rw [hscratchEq] at hq
      exact hst.stackScratchDistinct sp q hsp hq
    · intro cp q hcp hq
      rw [hcptrEq] at hcp
      rw [hscratchEq] at hq
      exact hst.cacheScratchDistinct cp q hcp hq
  exact ⟨hinv', hinvEq, hrootEq, hstackEq, hcacheEq, hframesEq, hcapEq,
    honEq, hptrEq, hcptrEq, hkeyEq, hscratchEq, hpendingEq, hcacheEnEq,
    htrackedBound', fun o => rfl⟩

private theorem occurs_releaseOne (s : Invocation) (a o : ObjId)
    (ha : a ∈ s.owned) :
    (s.releaseOne a).owned.occurs o =
      s.owned.occurs o - (if a = o then 1 else 0) := by
  change (s.owned.removeFirstOwned a).occurs o = _
  by_cases h : a = o
  · subst h
    simp [List.occurs_removeFirstOwned ha]
  · have hne : o ≠ a := fun hh => h hh.symm
    rw [List.occurs_removeFirstOwned_of_ne (l := s.owned) (o := a) (x := o) hne]
    simp [h]

private theorem release_one_state_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st) {o : ObjId}
    (hslack : st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (herr : o ∉ st.base.refs.inv.errRefs) :
    let st1 := { st with base := { st.base with
      refs := { st.base.refs with inv := st.base.refs.inv.releaseOne o } } }
    Invocation.MultiSafe S st1.base.refs.inv ∧
      FusedDomInv S m st1 ∧
      st1.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o - 1 ∧
      (∀ x, x ≠ o → st1.base.refs.inv.owned.occurs x =
        st.base.refs.inv.owned.occurs x) := by
  intro st1
  have hownPos : 0 < st.base.refs.inv.owned.occurs o := by omega
  have hownMem : o ∈ st.base.refs.inv.owned := dom_occurs_pos_mem hownPos
  have hsafe1 : Invocation.MultiSafe S (st.base.refs.inv.releaseOne o) :=
    Invocation.releaseOne_multiSafe hst.valid.1.1 hownMem herr
  have hocc := occurs_releaseOne st.base.refs.inv o o hownMem
  have hoccEq : st1.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o - 1 := by
    simp [st1, hocc]
  have hoccNe : ∀ x, x ≠ o → st1.base.refs.inv.owned.occurs x =
      st.base.refs.inv.owned.occurs x := by
    intro x hx
    have hox := occurs_releaseOne st.base.refs.inv o x hownMem
    have hxo : ¬ (o = x) := fun h => hx h.symm
    simp [st1, hox, hxo]
  have htrackedEq : ∀ x, st1.trackedOccurs x = st.trackedOccurs x := by
    intro x
    have hstackIds : st1.base.refs.stackIds = st.base.refs.stackIds := by
      simp [st1, FusedRefs.stackIds]
    have hrootEq' : st1.base.refs.root = st.base.refs.root := by simp [st1]
    have hkeyEq' : st1.base.keyCache = st.base.keyCache := by simp [st1]
    unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
    rw [hstackIds, hrootEq', hkeyEq']
  have htrackedBound' : ∀ x, st1.trackedOccurs x ≤ st1.base.refs.inv.owned.occurs x := by
    intro x
    rw [htrackedEq x]
    by_cases hxo : x = o
    · rw [hxo]
      rw [hoccEq]
      have hs := hslack
      omega
    · rw [hoccNe x hxo]
      exact hst.trackedBound x
  have hownedBound' : st1.base.refs.OwnedBound := by
    intro x
    have hcacheEq : st1.base.refs.cache = st.base.refs.cache := by simp [st1]
    have hcacheEmpty' : st1.base.refs.cache.occurs x = 0 := by
      rw [hcacheEq, hst.refsCacheEmpty]; rfl
    have htrN := dom_tracked_eq_refs_root_cache st1 x
    have hb := htrackedBound' x
    rw [htrN] at hb
    rw [hcacheEmpty']
    simp only [Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_right _ _) hb
  have hkcBound' : ∀ kc, st.base.keyCache = some kc →
      KeyCacheState.OwnedBound kc st1.base.refs.inv := by
    intro kc hkcsome x
    have hInv := hst.valid.2.2.2.2.2.2 kc hkcsome
    have hbound := hInv.2.2.2.2 x
    have htrOld := dom_tracked_eq_refs_root_cache st x
    have hkcLeTracked : kc.ids.occurs x ≤ st.trackedOccurs x := by
      rw [htrOld]
      simp only [hkcsome]
      omega
    by_cases hxo : x = o
    · rw [hxo] at hbound hkcLeTracked ⊢
      rw [hoccEq]
      have hs := hslack
      omega
    · rw [hoccNe x hxo]
      exact hbound
  have hvalid' : FusedBuilderValid S m st1.base := by
    rcases hst.valid with ⟨hrefs, hstacklen, hmax, hframes, hstarts, hscratch, hkc⟩
    refine ⟨⟨hsafe1, hownedBound'⟩, ?_, hmax, ?_, ?_, ?_, ?_⟩
    · simp only [st1]; exact hstacklen
    · simp only [st1]; exact hframes
    · intro f hf
      simp only [st1] at hf
      have := hstarts f hf
      simpa [st1] using this
    · simpa [st1] using hscratch
    · intro kc hkcsome
      have hkcsome' : st.base.keyCache = some kc := by simpa [st1] using hkcsome
      have hInv := hkc kc hkcsome'
      rcases hInv with ⟨hslots, hused, hle, hoccK, _⟩
      exact ⟨hslots, hused, hle, hoccK, hkcBound' kc hkcsome'⟩
  have hinv' : FusedDomInv S m st1 := by
    refine ⟨hst.wf, hvalid', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [st1] using hst.framesOrdered
    · intro hon
      have hon' : st.base.onHeap = true := by simpa [st1] using hon
      obtain ⟨hpos, p, hptr, hcell⟩ := hst.heapStack hon'
      refine ⟨hpos, p, by simpa [st1] using hptr, ?_⟩
      unfold FusedDomStackCell at hcell ⊢
      simpa [st1] using hcell
    · intro honF
      have honF' : st.base.onHeap = false := by simpa [st1] using honF
      simpa [st1] using hst.inlineStack honF'
    · refine ⟨?_, ?_⟩
      · simpa [st1] using hst.cachePtrInv.1
      · intro kc hkcsome
        have hkcsome' : st.base.keyCache = some kc := by simpa [st1] using hkcsome
        obtain ⟨cp, hcp, hcell⟩ := hst.cachePtrInv.2 kc hkcsome'
        refine ⟨cp, by simpa [st1] using hcp, ?_⟩
        unfold FusedDomCacheCell at hcell ⊢
        simpa [st1] using hcell
    · simpa [st1] using hst.refsCacheEmpty
    · exact htrackedBound'
    · intro sp cp hsp hcp
      exact hst.stackCacheDistinct sp cp (by simpa [st1] using hsp) (by simpa [st1] using hcp)
    · intro sp q hsp hq
      exact hst.stackScratchDistinct sp q (by simpa [st1] using hsp) (by simpa [st1] using hq)
    · intro cp q hcp hq
      exact hst.cacheScratchDistinct cp q (by simpa [st1] using hcp) (by simpa [st1] using hq)
  exact ⟨hsafe1, hinv', hoccEq, hoccNe⟩

inductive FusedPushResult where
  | ok (st : FusedDomState) (mem : Mem)
  | error (e : Fail) (st : FusedDomState) (mem : Mem)

/-- Source `Fused.push`: depth-zero root write without capacity check; otherwise
append to the active stack after `ensure` when the active length equals the
slice length; on growth failure null leaves the receiver unchanged and a
non-null value is released through `Py_DecRef`. -/
def FusedPushDenotes (A : AllocOp) (E : Env) (m : Mem)
    (st : FusedDomState) (value : Option ObjId) : FusedPushResult :=
  if st.base.frames = [] then
    .ok (st.setRoot value) m
  else if st.base.refs.stack.length < st.base.stackCap then
    .ok (st.pushStack value) (writeStackSlotMem st m st.base.refs.stack.length)
  else
    match FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
    | .ok es me =>
        .ok (es.pushStack value) (writeStackSlotMem es me st.base.refs.stack.length)
    | .fail mf =>
        match value with
        | none => .error .noMemory st mf
        | some o =>
            .error .noMemory
              { st with base := { st.base with
                  refs := { st.base.refs with
                    inv := st.base.refs.inv.releaseOne o } } } mf

def retainRootState (st : FusedDomState) (obj : ObjId) : FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with
        inv := st.base.refs.inv.retainCachedModel obj,
        root := some obj } } }

def retainPushStackState (st : FusedDomState) (obj : ObjId) : FusedDomState :=
  { st with base := { st.base with
      refs := { st.base.refs with
        inv := st.base.refs.inv.retainCachedModel obj,
        stack := st.base.refs.stack ++ [some obj] } } }

/-- Source `Fused.pushCached`: retain after ensure succeeds; depth-zero writes
the root, otherwise append to the active stack.  A failed ensure returns
`NoMemory` without retaining or modifying the receiver. -/
def FusedPushCachedDenotes (A : AllocOp) (m : Mem)
    (st : FusedDomState) (obj : ObjId) : FusedPushResult :=
  if st.base.frames = [] then
    .ok (retainRootState st obj) m
  else if st.base.refs.stack.length < st.base.stackCap then
    let st1 := retainPushStackState st obj
    .ok st1 (writeStackSlotMem st1 m st.base.refs.stack.length)
  else
    match FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
    | .ok es me =>
        let st1 := retainPushStackState es obj
        .ok st1 (writeStackSlotMem st1 me es.base.refs.stack.length)
    | .fail mf =>
        .error .noMemory st mf

/-- Source `Fused.pushBuilt`: a successful construction pushes the non-null
value; a failed construction notes the failure and pushes null. -/
def FusedPushBuiltDenotes (A : AllocOp) (E : Env) (m : Mem)
    (st : FusedDomState) (built : Except Fail ObjId) : FusedPushResult :=
  match built with
  | .ok o => FusedPushDenotes A E m st (some o)
  | .error e =>
      let st1 : FusedDomState :=
        { st with base := FusedNoteState st.base e }
      FusedPushDenotes A E m st1 none

private theorem setRoot_tracked_occurs (st : FusedDomState)
    (value : Option ObjId) (o : ObjId) :
    (st.setRoot value).trackedOccurs o =
      st.base.refs.stackIds.occurs o + rootOccurs value o +
        (match st.base.keyCache with
         | none => 0
         | some kc => kc.ids.occurs o) := by
  have hstackIds : (st.setRoot value).base.refs.stackIds =
      st.base.refs.stackIds := by
    simp [FusedDomState.setRoot, FusedRefs.stackIds]
  have hrootList : (st.setRoot value).base.refs.root.toList = value.toList := by
    simp [FusedDomState.setRoot]
  have hkcSmall : (match (st.setRoot value).base.keyCache with
      | none => ([] : List ObjId)
      | some kc => kc.ids) =
      (match st.base.keyCache with
       | none => ([] : List ObjId)
       | some kc => kc.ids) := by
    simp [FusedDomState.setRoot]
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
  rw [hstackIds, hrootList, hkcSmall]
  simp only [dom_occurs_append, rootOccurs]
  cases st.base.keyCache with
  | none => simp [dom_occurs_nil, List.occurs]
  | some kc => simp

private theorem push_ensure_success_facts {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) {need : Nat}
    (hgt : st.base.stackCap < need)
    {es : FusedDomState} {me : Mem}
    (hEnsure : FusedEnsureDenotes A m st need = .ok es me) :
    me.WF ∧ FusedDomInv S me es ∧
      es.base.refs = st.base.refs ∧
      es.base.frames = st.base.frames ∧
      es.base.pending = st.base.pending ∧
      es.base.scratch = st.base.scratch ∧
      es.base.keyCache = st.base.keyCache ∧
      es.base.cacheEnabled = st.base.cacheEnabled ∧
      need ≤ es.base.stackCap := by
  have hEns := Fused_ensure_contract hA hst.wf hst need
  rw [hEnsure] at hEns
  obtain ⟨hwf, hinv, hrefs, hframes, hpending, hscratch, hkey, hcache, hfit,
    hinl, hgrow⟩ := hEns
  refine ⟨hwf, hinv, hrefs, hframes, hpending, hscratch, hkey, hcache, ?_⟩
  by_cases hfit' : need ≤ st.base.stackCap
  · have := hfit hfit'
    omega
  · have hgt' : st.base.stackCap < need := by omega
    by_cases hinl' : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · have hc := (hinl ⟨hgt', hinl'.1, hinl'.2⟩).1
      omega
    · obtain ⟨cap, pp, cell, hcap, hneed, hcapSet, -⟩ := hgrow hgt' hinl'
      omega

private theorem push_ensure_fail_eq {A : AllocOp} {m mf : Mem}
    {st : FusedDomState} {need : Nat}
    (h : FusedEnsureDenotes A m st need = .fail mf) :
    mf = m := by
  -- `FusedEnsureDenotes` returns `.fail` only with the input memory.
  unfold FusedEnsureDenotes at h
  by_cases hfit : need ≤ st.base.stackCap
  · rw [if_pos hfit] at h; cases h
  · rw [if_neg hfit] at h
    by_cases hinl : st.base.onHeap = false ∧ need ≤ fusedInlineNodes
    · rw [if_pos hinl] at h; cases h
    · rw [if_neg hinl] at h
      dsimp only at h
      cases hg : fusedGrowCap (fusedEnsureStartCap st) need with
      | none => simp [hg] at h; exact h.symm
      | some cap =>
          cases hs : sliceAlloc A m fusedStackElemSize cap with
          | fail m' =>
              have hm' : m' = m := sliceAlloc_fail_unchanged hs
              simp [hg, hs] at h
              have h2 : mf = m' := h.symm
              exact h2.trans hm'
          | ok ptr len m1 =>
              cases ptr with
              | none =>
                  have hm1 : m1 = m := (sliceAlloc_ok_none_any hs).2
                  simp [hg, hs] at h
                  exact (h.symm).trans hm1
              | some p => simp [hg, hs] at h

private theorem push_root_out {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (hst : FusedDomInv S m st)
    (value : Option ObjId)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (hframes : st.base.frames = []) :
    FusedPushDenotes A E m st value = .ok (st.setRoot value) m ∧
      FusedDomInv S m (st.setRoot value) ∧
      Invocation.MultiSafe S (st.setRoot value).base.refs.inv ∧
      (st.setRoot value).base.refs.root = value ∧
      (st.setRoot value).base.refs.stack = st.base.refs.stack ∧
      (st.setRoot value).base.frames = [] ∧
      (st.setRoot value).base.refs.inv = st.base.refs.inv ∧
      (st.setRoot value).base.keyCache = st.base.keyCache ∧
      (st.setRoot value).cachePtr = st.cachePtr ∧
      (st.setRoot value).base.refs.cache = st.base.refs.cache ∧
      (∀ o, (st.setRoot value).trackedOccurs o ≤
        st.base.refs.inv.owned.occurs o) := by
  have hden : FusedPushDenotes A E m st value = .ok (st.setRoot value) m := by
    simp [FusedPushDenotes, hframes]
  have hroot := push_root_step hst value hslack
  obtain ⟨hinv, hinvEq, hrootEq, hstackEq, hcacheEq, hframesEq, hcapEq,
    honEq, hptrEq, hcptrEq, hkeyEq, hscratchEq, hpendingEq, hcacheEnEq,
    htrackedBound, hownedEq⟩ := hroot
  refine ⟨hden, hinv, ?_, hrootEq, hstackEq, ?_, hinvEq, hkeyEq, hcptrEq,
    hcacheEq, htrackedBound⟩
  · rw [hinvEq]; exact hst.valid.1.1
  · rw [hframesEq]; exact hframes

private theorem push_stack_out {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (hst : FusedDomInv S m st)
    (value : Option ObjId)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (hne : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap) :
    let st1 := st.pushStack value
    let m1 := writeStackSlotMem st m st.base.refs.stack.length
    FusedPushDenotes A E m st value = .ok st1 m1 ∧
      m1.WF ∧ FusedDomInv S m1 st1 ∧
      Invocation.MultiSafe S st1.base.refs.inv ∧
      st1.base.refs.stack = st.base.refs.stack ++ [value] ∧
      st1.base.refs.inv = st.base.refs.inv ∧
      st1.base.refs.root = st.base.refs.root ∧
      st1.base.frames = pushFramesNe st.base.frames value ∧
      st1.base.stackCap = st.base.stackCap ∧
      st1.base.onHeap = st.base.onHeap ∧
      st1.stackPtr = st.stackPtr ∧
      st1.base.keyCache = st.base.keyCache ∧
      st1.base.scratch = st.base.scratch ∧
      st1.base.cacheEnabled = st.base.cacheEnabled ∧
      st1.base.pending = st.base.pending ∧
      (st.base.onHeap = false → m1 = m) ∧
      (st.base.onHeap = true → ∃ p : Ptr, ∃ m' : Mem,
        st.stackPtr = some p ∧ st1.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize m = .ok m' ∧ m1 = m' ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m1 j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = m.cells id)) ∧
      (∀ o, st1.trackedOccurs o = st.trackedOccurs o + pushTrackedInc value o) := by
  intro st1 m1
  have hden : FusedPushDenotes A E m st value = .ok st1 m1 := by
    simp [FusedPushDenotes, hne, hlt, st1, m1]
  have hstep := push_stack_step hst hlt value hslack
  obtain ⟨hwf, hinv, hinvEq, hrootEq, hstackEq, hcacheEq, hcapEq, honEq,
    hptrEq, hkeyEq, hscratchEq, hcacheEnEq, hpendingEq, hframesEq,
    mInlineEq, mHeapSpec, htracked⟩ := hstep
  refine ⟨hden, hwf, hinv, ?_, hstackEq, hinvEq, hrootEq, ?_, hcapEq, honEq,
    hptrEq, hkeyEq, hscratchEq, hcacheEnEq, hpendingEq, mInlineEq, mHeapSpec,
    htracked⟩
  · rw [hinvEq]; exact hst.valid.1.1
  · rw [hframesEq]
    unfold pushFrames
    cases value with
    | none => simp [pushFramesNe, hne]
    | some _ => simp [pushFramesNe]

private theorem push_equal_ok_out {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (value : Option ObjId)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (hne : st.base.frames ≠ [])
    (heq : st.base.refs.stack.length = st.base.stackCap)
    {es : FusedDomState} {me : Mem}
    (hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .ok es me) :
    let st1 := es.pushStack value
    let m1 := writeStackSlotMem es me es.base.refs.stack.length
    FusedPushDenotes A E m st value = .ok st1 m1 ∧
      m1.WF ∧ FusedDomInv S m1 st1 ∧
      Invocation.MultiSafe S st1.base.refs.inv ∧
      st1.base.refs.stack = st.base.refs.stack ++ [value] ∧
      st1.base.refs.inv = es.base.refs.inv ∧
      st1.base.refs.root = st.base.refs.root ∧
      st1.base.frames = pushFramesNe st.base.frames value ∧
      st1.base.stackCap = es.base.stackCap ∧
      st1.base.onHeap = es.base.onHeap ∧
      st1.stackPtr = es.stackPtr ∧
      st1.base.keyCache = es.base.keyCache ∧
      (es.base.onHeap = false → m1 = me) ∧
      (es.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
        es.stackPtr = some p ∧ st1.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize me = .ok m0 ∧ m1 = m0 ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m1 j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = me.cells id)) := by
  intro st1 m1
  have hneedGt : st.base.stackCap < st.base.refs.stack.length + 1 := by omega
  obtain ⟨hwfE, hinvE, hrefsE, hframesE, hpendingE, hscratchE, hkeyE, hcacheE,
    hneedLe⟩ := push_ensure_success_facts hA hst hneedGt hEnsure
  have hstackLenE : es.base.refs.stack.length = st.base.refs.stack.length := by
    rw [hrefsE]
  have hltE : es.base.refs.stack.length < es.base.stackCap := by omega
  have hslackE : ∀ o, value = some o →
      es.trackedOccurs o + 1 ≤ es.base.refs.inv.owned.occurs o := by
    intro o ho
    have hs := hslack o ho
    have htrackE : es.trackedOccurs o = st.trackedOccurs o := by
      unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
      rw [hrefsE, hkeyE]
    have hownE : es.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o := by rw [hrefsE]
    rw [htrackE, hownE]; exact hs
  have hstep := push_stack_step hinvE hltE value hslackE
  obtain ⟨hwf2, hinv2, hinvEn, hrootEn, hstackEn, hcacheEn, hcapEn, honEn,
    hptrEn, hkeyEn, hscratchEn, hcacheEn2, hpendingEn, hframesEn,
    mInlineE, mHeapE, htrackedEn⟩ := hstep
  have hnotlt : ¬ st.base.refs.stack.length < st.base.stackCap := by omega
  have hden : FusedPushDenotes A E m st value = .ok st1 m1 := by
    have hstackLenEq : es.base.refs.stack.length = st.base.refs.stack.length := by
      rw [hrefsE]
    unfold FusedPushDenotes
    rw [if_neg hne, if_neg hnotlt]
    dsimp only
    rw [hEnsure]
    change FusedPushResult.ok (es.pushStack value)
        (writeStackSlotMem es me st.base.refs.stack.length) = .ok st1 m1
    rw [show st.base.refs.stack.length = es.base.refs.stack.length from hstackLenEq.symm]
  have hstackOut : st1.base.refs.stack = st.base.refs.stack ++ [value] := by
    rw [hstackEn, hrefsE]
  have hrootOut : st1.base.refs.root = st.base.refs.root := by
    rw [hrootEn, hrefsE]
  have hframesOut : st1.base.frames = pushFramesNe st.base.frames value := by
    rw [hframesEn]
    unfold pushFrames
    cases value with
    | none =>
        simp [pushFramesNe, hframesE, hne]
    | some _ =>
        simp [pushFramesNe, hframesE]
  have hmemOut : es.base.onHeap = false → m1 = me := mInlineE
  have hmHeapOut : es.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
      es.stackPtr = some p ∧ st1.stackPtr = some p ∧
      writeRange p (fun _ => 0)
        (st.base.refs.stack.length * fusedStackElemSize)
        fusedStackElemSize me = .ok m0 ∧ m1 = m0 ∧
      (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
        p.Readable m1 j) ∧
      (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = me.cells id) := by
    intro hon
    obtain ⟨p, m0, hptr, hst1ptr, hwr, hm0, hread, hother⟩ := mHeapE hon
    refine ⟨p, m0, hptr, hst1ptr, ?_, hm0, ?_, hother⟩
    · simpa [hstackLenE] using hwr
    · intro j hj
      exact hread j (by simpa [hstackLenE] using hj)
  refine ⟨hden, hwf2, hinv2, ?_, hstackOut, hinvEn, hrootOut, hframesOut,
    hcapEn, honEn, hptrEn, hkeyEn, hmemOut, hmHeapOut⟩
  · rw [hinvEn, hrefsE]; exact hst.valid.1.1

private theorem push_equal_fail_out {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (hst : FusedDomInv S m st)
    (value : Option ObjId)
    (herr : ∀ o, value = some o → o ∉ st.base.refs.inv.errRefs)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o)
    (hne : st.base.frames ≠ [])
    (heq : st.base.refs.stack.length = st.base.stackCap)
    {mf : Mem}
    (hFail : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .fail mf) :
    mf = m ∧
      (value = none →
        FusedPushDenotes A E m st value = .error .noMemory st m) ∧
      (∀ o, value = some o →
        let t := st.base.refs.inv.releaseOne o
        (decRefOne E).postOk st.base.refs.inv [.obj (some o)] .null [] t ∧
        FusedPushDenotes A E m st value = .error .noMemory
          { st with base := { st.base with
              refs := { st.base.refs with inv := t } } } m ∧
        Invocation.MultiSafe S t ∧
        FusedDomInv S m
          { st with base := { st.base with
              refs := { st.base.refs with inv := t } } } ∧
        t.owned.occurs o = st.base.refs.inv.owned.occurs o - 1 ∧
        (∀ x, x ≠ o → t.owned.occurs x = st.base.refs.inv.owned.occurs x)) := by
  have hmf : mf = m := push_ensure_fail_eq hFail
  have hnotlt : ¬ st.base.refs.stack.length < st.base.stackCap := by omega
  refine ⟨hmf, ?_, ?_⟩
  · intro hvNone
    simp [FusedPushDenotes, hne, hnotlt, hFail, hmf, hvNone]
  · intro o hvo
    let t := st.base.refs.inv.releaseOne o
    let stErr : FusedDomState :=
      { st with base := { st.base with
          refs := { st.base.refs with inv := t } } }
    have hrel := release_one_state_inv hst (hslack o hvo) (herr o hvo)
    obtain ⟨hsafe1, hinvErr, hoccEq, hoccNe⟩ := hrel
    have hpost : (decRefOne E).postOk st.base.refs.inv [.obj (some o)] .null [] t := by
      simp [decRefOne, t]
    have hden : FusedPushDenotes A E m st value = .error .noMemory stErr m := by
      simp [FusedPushDenotes, hne, hnotlt, hFail, hmf, hvo, stErr, t]
    exact ⟨hpost, hden, hsafe1, hinvErr, hoccEq, hoccNe⟩

theorem Fused_push_contract {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (value : Option ObjId)
    (herr : ∀ o, value = some o → o ∉ st.base.refs.inv.errRefs)
    (hslack : ∀ o, value = some o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o) :
    (st.base.frames = [] →
      FusedPushDenotes A E m st value = .ok (st.setRoot value) m ∧
      FusedDomInv S m (st.setRoot value) ∧
      Invocation.MultiSafe S (st.setRoot value).base.refs.inv ∧
      (st.setRoot value).base.refs.root = value ∧
      (st.setRoot value).base.refs.stack = st.base.refs.stack ∧
      (st.setRoot value).base.frames = [] ∧
      (st.setRoot value).base.refs.inv = st.base.refs.inv ∧
      (st.setRoot value).base.keyCache = st.base.keyCache ∧
      (st.setRoot value).cachePtr = st.cachePtr) ∧
    (st.base.frames ≠ [] → st.base.refs.stack.length < st.base.stackCap →
      let st1 := st.pushStack value
      let m1 := writeStackSlotMem st m st.base.refs.stack.length
      FusedPushDenotes A E m st value = .ok st1 m1 ∧
      m1.WF ∧ FusedDomInv S m1 st1 ∧
      st1.base.refs.stack = st.base.refs.stack ++ [value] ∧
      st1.base.refs.inv = st.base.refs.inv ∧
      st1.base.refs.root = st.base.refs.root ∧
      st1.base.frames = pushFramesNe st.base.frames value ∧
      (st.base.onHeap = false → m1 = m) ∧
      (st.base.onHeap = true → ∃ p : Ptr, ∃ m' : Mem,
        st.stackPtr = some p ∧ st1.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize m = .ok m' ∧ m1 = m' ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m1 j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = m.cells id)) ∧
      (∀ o, st1.trackedOccurs o = st.trackedOccurs o + pushTrackedInc value o)) ∧
    (st.base.frames ≠ [] → st.base.refs.stack.length = st.base.stackCap →
      (∀ es me, FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .ok es me →
        let st1 := es.pushStack value
        let m1 := writeStackSlotMem es me es.base.refs.stack.length
        FusedPushDenotes A E m st value = .ok st1 m1 ∧
        m1.WF ∧ FusedDomInv S m1 st1 ∧
        st1.base.refs.stack = st.base.refs.stack ++ [value] ∧
        st1.base.refs.inv = es.base.refs.inv ∧
        st1.base.refs.root = st.base.refs.root ∧
        st1.base.frames = pushFramesNe st.base.frames value ∧
        st1.base.stackCap = es.base.stackCap ∧
        st1.base.onHeap = es.base.onHeap ∧
        st1.stackPtr = es.stackPtr ∧
        st1.base.keyCache = es.base.keyCache ∧
        (es.base.onHeap = false → m1 = me) ∧
        (es.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
          es.stackPtr = some p ∧ st1.stackPtr = some p ∧
          writeRange p (fun _ => 0)
            (st.base.refs.stack.length * fusedStackElemSize)
            fusedStackElemSize me = .ok m0 ∧ m1 = m0 ∧
          (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
            p.Readable m1 j) ∧
          (∀ id : AllocId, id ≠ p.prov.id → m1.cells id = me.cells id))) ∧
      (∀ mf, FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .fail mf →
        mf = m ∧
        (value = none →
          FusedPushDenotes A E m st value = .error .noMemory st m) ∧
        (∀ o, value = some o →
          let t := st.base.refs.inv.releaseOne o
          (decRefOne E).postOk st.base.refs.inv [.obj (some o)] .null [] t ∧
          FusedPushDenotes A E m st value = .error .noMemory
            { st with base := { st.base with
                refs := { st.base.refs with inv := t } } } m ∧
          Invocation.MultiSafe S t ∧
          FusedDomInv S m
            { st with base := { st.base with
                refs := { st.base.refs with inv := t } } } ∧
          t.owned.occurs o = st.base.refs.inv.owned.occurs o - 1 ∧
          (∀ x, x ≠ o → t.owned.occurs x = st.base.refs.inv.owned.occurs x)))) ∧
    (∀ st' m', FusedPushDenotes A E m st value = .ok st' m' →
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      (∀ o, st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o) ∧
      (∀ o, st'.trackedOccurs o ≤ st'.base.refs.inv.owned.occurs o)) ∧
    (∀ e st' m', FusedPushDenotes A E m st value = .error e st' m' →
      e = .noMemory ∧ m' = m ∧
      ((st.base.frames ≠ [] ∧ st.base.refs.stack.length = st.base.stackCap ∧
          value = none ∧ st' = st) ∨
       ∃ o, value = some o ∧ st.base.frames ≠ [] ∧
        st.base.refs.stack.length = st.base.stackCap ∧
        st'.base.refs.inv = st.base.refs.inv.releaseOne o ∧
        Invocation.MultiSafe S st'.base.refs.inv)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hframes0
    obtain ⟨hden, hinv, hmulti, hroot, hstack, hframes, hinvEq, hkey, hcptr,
      hcache, htracked⟩ := push_root_out hst value hslack hframes0
    exact ⟨hden, hinv, hmulti, hroot, hstack, hframes, hinvEq, hkey, hcptr⟩
  · intro hne hlt
    obtain ⟨hden, hwf, hinv, -, hstack, hinvEq, hroot, hframes, -, -, -, -, -, -, -,
      mInline, mHeap, htracked⟩ := push_stack_out hst value hslack hne hlt
    exact ⟨hden, hwf, hinv, hstack, hinvEq, hroot, hframes, mInline, mHeap, htracked⟩
  · intro hne heq
    constructor
    · intro es me hEnsure
      obtain ⟨hden, hwf, hinv, -, hstack, hinvEq, hroot, hframes, hcap, hon,
        hptr, hkey⟩ := push_equal_ok_out hA hst value hslack hne heq hEnsure
      exact ⟨hden, hwf, hinv, hstack, hinvEq, hroot, hframes, hcap, hon, hptr, hkey⟩
    · intro mf hFail
      exact push_equal_fail_out (E := E) hst value herr hslack hne heq hFail
  · intro st' m' hok
    by_cases hframes0 : st.base.frames = []
    · obtain ⟨hden, hinv, hmulti, hroot, hstack, hframes, hinvEq, hkey, hcptr,
        hcache, htracked⟩ := push_root_out hst value hslack hframes0
      rw [hden] at hok
      injection hok with hstEq hmEq
      subst hstEq; subst hmEq
      refine ⟨hst.wf, hinv, hmulti, ?_, htracked⟩
      intro o; rw [hinvEq]
    · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hroot, hframes,
          hcap, hon, hptr, hkey, hscratch, hcacheEn, hpending, mInline,
          mHeap, htracked⟩ := push_stack_out hst value hslack hframes0 hlt
        rw [hden] at hok
        injection hok with hstEq hmEq
        subst hstEq; subst hmEq
        refine ⟨hwf, hinv, hmulti, ?_, ?_⟩
        · intro o; rw [hinvEq]
        · exact fun o => (hinv.trackedBound) o
      · have heq : st.base.refs.stack.length = st.base.stackCap := by
          have := hst.valid.2.1
          omega
        -- ok result must arise from a successful ensure
        cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
        | ok es me =>
            obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hroot,
              hframes, hcap, hon, hptr, hkey⟩ :=
              push_equal_ok_out hA hst value hslack hframes0 heq hEnsure
            have hneedGt : st.base.stackCap < st.base.refs.stack.length + 1 := by omega
            have hrefsE := (push_ensure_success_facts hA hst hneedGt hEnsure).2.2.1
            rw [hden] at hok
            injection hok with hstEq hmEq
            subst st'; subst m'
            refine ⟨hwf, hinv, hmulti, ?_, ?_⟩
            · intro o; rw [hinvEq, hrefsE]
            · exact fun o => hinv.trackedBound o
        | fail mf =>
            have hden := (push_equal_fail_out (E := E) hst value herr hslack hframes0 heq hEnsure).2.1
            -- an error branch cannot equal `.ok`
            exfalso
            by_cases hv : value = none
            · have hEq := hden hv
              rw [hEq] at hok
              cases hok
            · have hvsome : ∃ o, value = some o := by
                cases value with
                | none => contradiction
                | some o => exact ⟨o, rfl⟩
              obtain ⟨o, hvo⟩ := hvsome
              have hEq := (push_equal_fail_out (E := E) hst value herr hslack hframes0 heq hEnsure).2.2 o hvo
              have hdenE := hEq.2.1
              rw [hdenE] at hok
              cases hok
  · intro e st' m' herrRes
    -- error result classification
    by_cases hframes0 : st.base.frames = []
    · obtain ⟨hden, -⟩ := push_root_out hst value hslack hframes0
      rw [hden] at herrRes
      cases herrRes
    · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · obtain ⟨hden, -⟩ := push_stack_out hst value hslack hframes0 hlt
        rw [hden] at herrRes
        cases herrRes
      · have heq : st.base.refs.stack.length = st.base.stackCap := by
          have := hst.valid.2.1
          omega
        cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
        | ok es me =>
            obtain ⟨hden, -⟩ := push_equal_ok_out hA hst value hslack hframes0 heq hEnsure
            rw [hden] at herrRes
            cases herrRes
        | fail mf =>
            obtain ⟨hmf, hnull, hsome⟩ :=
              push_equal_fail_out (E := E) hst value herr hslack hframes0 heq hEnsure
            by_cases hv : value = none
            · have hden := hnull hv
              rw [hden] at herrRes
              injection herrRes with he hstEq hmEq
              rw [← hstEq, ← hmEq]
              exact ⟨he.symm, rfl, Or.inl ⟨hframes0, heq, hv, rfl⟩⟩
            · obtain ⟨o, hvo⟩ : ∃ o, value = some o := by
                cases value with
                | none => contradiction
                | some o => exact ⟨o, rfl⟩
              obtain ⟨hpost, hden, hsafe1, hinvErr, hoccEq, hoccNe⟩ := hsome o hvo
              rw [hden] at herrRes
              injection herrRes with he hstEq hmEq
              rw [← hstEq, ← hmEq]
              exact ⟨he.symm, rfl, Or.inr ⟨o, hvo, hframes0, heq, rfl, hsafe1⟩⟩

private theorem occurs_retainCachedModel (s : Invocation) {k o : ObjId}
    (hlive : s.heap.live k = true) :
    (s.retainCachedModel k).owned.occurs o =
      s.owned.occurs o + (if o = k then 1 else 0) := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none =>
      have hlive' : s.heap.live k = false := by
        unfold Heap.live
        rw [hl]
        rfl
      rw [hlive'] at hlive
      exact Bool.noConfusion hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega
      · simp only [himm, if_false]
        change (s.acquire k).owned.occurs o = _
        unfold Invocation.acquire
        change (k :: s.owned).occurs o =
          s.owned.occurs o + (if o = k then 1 else 0)
        rw [List.occurs_cons]
        by_cases h : k = o
        · have hok : o = k := h.symm
          rw [if_pos h, if_pos hok]
          omega
        · have hok : ¬ o = k := fun hh => h hh.symm
          rw [if_neg h, if_neg hok]
          omega

private theorem retain_only_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st) {obj : ObjId}
    (hlive : st.base.refs.inv.heap.live obj = true) :
    let stR := { st with base := { st.base with
      refs := { st.base.refs with
        inv := st.base.refs.inv.retainCachedModel obj } } }
    FusedDomInv S m stR ∧
      Invocation.MultiSafe S stR.base.refs.inv ∧
      stR.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, stR.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0)) ∧
      (∀ o, stR.trackedOccurs o = st.trackedOccurs o) ∧
      stR.base.refs.stack = st.base.refs.stack ∧
      stR.base.refs.root = st.base.refs.root ∧
      stR.base.keyCache = st.base.keyCache ∧
      stR.base.frames = st.base.frames ∧
      stR.base.stackCap = st.base.stackCap ∧
      stR.base.onHeap = st.base.onHeap ∧
      stR.stackPtr = st.stackPtr ∧
      stR.cachePtr = st.cachePtr := by
  intro stR
  have hret := retainCachedModel_multiSafe (S := S) (s := st.base.refs.inv)
    (o := obj) hst.valid.1.1 hlive
  have hoccGeneral : ∀ o, (st.base.refs.inv.retainCachedModel obj).owned.occurs o =
      st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0) := by
    intro o
    exact occurs_retainCachedModel (s := st.base.refs.inv) (k := obj) (o := o) hlive
  have hoccObj : stR.base.refs.inv.owned.occurs obj =
      st.base.refs.inv.owned.occurs obj + 1 := by
    simpa [stR] using hret.2
  have hstackIdsR : stR.base.refs.stackIds = st.base.refs.stackIds := by
    simp [stR, FusedRefs.stackIds]
  have hrootEqR : stR.base.refs.root = st.base.refs.root := by simp [stR]
  have hkeyEqR : stR.base.keyCache = st.base.keyCache := by simp [stR]
  have htrackedEq : ∀ o, stR.trackedOccurs o = st.trackedOccurs o := by
    intro o
    unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
    rw [hstackIdsR, hrootEqR, hkeyEqR]
  have htrackedBound' : ∀ o, stR.trackedOccurs o ≤ stR.base.refs.inv.owned.occurs o := by
    intro o
    rw [htrackedEq o]
    have hb := hst.trackedBound o
    have ho := hoccGeneral o
    have ho' : stR.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0) := by
      simpa [stR] using ho
    rw [ho']
    exact Nat.le_trans hb (Nat.le_add_right _ _)
  have hownedBound' : stR.base.refs.OwnedBound := by
    intro o
    have hcacheEq : stR.base.refs.cache = st.base.refs.cache := by simp [stR]
    have hcacheEmpty' : stR.base.refs.cache.occurs o = 0 := by
      rw [hcacheEq, hst.refsCacheEmpty]; rfl
    have htrN := dom_tracked_eq_refs_root_cache stR o
    have hb := htrackedBound' o
    rw [htrN] at hb
    rw [hcacheEmpty']
    simp only [Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_right _ _) hb
  have hkcBound' : ∀ kc, st.base.keyCache = some kc →
      KeyCacheState.OwnedBound kc stR.base.refs.inv := by
    intro kc hkcsome x
    have hInv := hst.valid.2.2.2.2.2.2 kc hkcsome
    have hbound := hInv.2.2.2.2 x
    have htrOld := dom_tracked_eq_refs_root_cache st x
    have hkcLe : kc.ids.occurs x ≤ st.trackedOccurs x := by
      rw [htrOld]
      simp only [hkcsome]
      omega
    have ho := hoccGeneral x
    have ho' : stR.base.refs.inv.owned.occurs x =
        st.base.refs.inv.owned.occurs x + (if x = obj then 1 else 0) := by
      simpa [stR] using ho
    rw [ho']
    exact Nat.le_trans hbound (Nat.le_add_right _ _)
  have hvalid' : FusedBuilderValid S m stR.base := by
    rcases hst.valid with ⟨hrefs, hstacklen, hmax, hframes, hstarts, hscratch, hkc⟩
    refine ⟨⟨hret.1, hownedBound'⟩, ?_, hmax, ?_, ?_, ?_, ?_⟩
    · simp only [stR]; exact hstacklen
    · simp only [stR]; exact hframes
    · intro f hf
      simp only [stR] at hf
      have := hstarts f hf
      simpa [stR] using this
    · simpa [stR] using hscratch
    · intro kc hkcsome
      have hkcsome' : st.base.keyCache = some kc := by simpa [stR] using hkcsome
      have hInv := hkc kc hkcsome'
      rcases hInv with ⟨hslots, hused, hle, hoccK, _⟩
      exact ⟨hslots, hused, hle, hoccK, hkcBound' kc hkcsome'⟩
  have hinv' : FusedDomInv S m stR := by
    refine ⟨hst.wf, hvalid', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [stR] using hst.framesOrdered
    · intro hon
      have hon' : st.base.onHeap = true := by simpa [stR] using hon
      obtain ⟨hpos, p, hptr, hcell⟩ := hst.heapStack hon'
      refine ⟨?_, p, by simpa [stR] using hptr, ?_⟩
      · simpa [stR] using hpos
      · unfold FusedDomStackCell at hcell ⊢
        simpa [stR] using hcell
    · intro honF
      have honF' : st.base.onHeap = false := by simpa [stR] using honF
      simpa [stR] using hst.inlineStack honF'
    · refine ⟨?_, ?_⟩
      · simpa [stR] using hst.cachePtrInv.1
      · intro kc hkcsome
        have hkcsome' : st.base.keyCache = some kc := by simpa [stR] using hkcsome
        obtain ⟨cp, hcp, hcell⟩ := hst.cachePtrInv.2 kc hkcsome'
        refine ⟨cp, by simpa [stR] using hcp, ?_⟩
        unfold FusedDomCacheCell at hcell ⊢
        simpa [stR] using hcell
    · simpa [stR] using hst.refsCacheEmpty
    · exact htrackedBound'
    · intro sp cp hsp hcp
      exact hst.stackCacheDistinct sp cp (by simpa [stR] using hsp) (by simpa [stR] using hcp)
    · intro sp q hsp hq
      exact hst.stackScratchDistinct sp q (by simpa [stR] using hsp) (by simpa [stR] using hq)
    · intro cp q hcp hq
      exact hst.cacheScratchDistinct cp q (by simpa [stR] using hcp) (by simpa [stR] using hq)
  have hstackEq : stR.base.refs.stack = st.base.refs.stack := by simp [stR]
  have hrootEq : stR.base.refs.root = st.base.refs.root := by simp [stR]
  have hkeyEq : stR.base.keyCache = st.base.keyCache := by simp [stR]
  have hframesEq : stR.base.frames = st.base.frames := by simp [stR]
  have hcapEq : stR.base.stackCap = st.base.stackCap := by simp [stR]
  have honEq : stR.base.onHeap = st.base.onHeap := by simp [stR]
  have hptrEq : stR.stackPtr = st.stackPtr := by simp [stR]
  have hcptrEq : stR.cachePtr = st.cachePtr := by simp [stR]
  exact ⟨hinv', hret.1, hoccObj, fun o => by simpa [stR] using hoccGeneral o,
    htrackedEq, hstackEq, hrootEq, hkeyEq, hframesEq, hcapEq, honEq, hptrEq, hcptrEq⟩

private theorem retain_root_out {S : Singletons} {A : AllocOp}
    {m : Mem} {st : FusedDomState} (hst : FusedDomInv S m st)
    (obj : ObjId) (hlive : st.base.refs.inv.heap.live obj = true)
    (hframes : st.base.frames = []) :
    let st' := retainRootState st obj
    FusedPushCachedDenotes A m st obj = .ok st' m ∧
      FusedDomInv S m st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.root = some obj ∧
      st'.base.refs.stack = st.base.refs.stack ∧
      st'.base.frames = [] ∧
      st'.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0)) ∧
      st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj := by
  intro st'
  have hret := retain_only_inv hst hlive
  obtain ⟨hinvR, hmultiR, hoccObj, hoccGen, htrackEq, hstackR, hrootR,
    hkeyR, hframesR, hcapR, honR, hptrR, hcptrR⟩ := hret
  let stR : FusedDomState := { st with base := { st.base with
    refs := { st.base.refs with
      inv := st.base.refs.inv.retainCachedModel obj } } }
  have hslackR : ∀ o, (some obj : Option ObjId) = some o →
      stR.trackedOccurs o + 1 ≤ stR.base.refs.inv.owned.occurs o := by
    intro o ho
    injection ho with hEq
    subst o
    have hb := hst.trackedBound obj
    have htr := htrackEq obj
    have hoEq := hoccGen obj
    have hite : (if obj = obj then (1 : Nat) else 0) = 1 := by simp
    rw [htr, hoEq, hite]
    omega
  have hroot := push_root_step hinvR (some obj) hslackR
  obtain ⟨hinvSet, hinvEqSet, hrootEqSet, hstackEqSet, hcacheEqSet,
    hframesEqSet, hcapEqSet, honEqSet, hptrEqSet, hcptrEqSet, hkeyEqSet,
    hscratchEqSet, hpendingEqSet, hcacheEnEqSet, htrackedSet, hownedSet⟩ := hroot
  have hstateEq : stR.setRoot (some obj) = st' := by
    simp [stR, st', retainRootState, FusedDomState.setRoot]
  have hden : FusedPushCachedDenotes A m st obj = .ok st' m := by
    simp [FusedPushCachedDenotes, hframes, st']
  refine ⟨hden, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hstateEq]; exact hinvSet
  · rw [← hstateEq]; exact hmultiR
  · simp [st', retainRootState]
  · simp [st', retainRootState]
  · simp [st', retainRootState, hframes]
  · simpa [st', retainRootState] using hoccObj
  · intro o
    simpa [st', retainRootState] using hoccGen o
  · simp [st', retainRootState]

private theorem retain_stack_out {S : Singletons} {A : AllocOp}
    {m : Mem} {st : FusedDomState} (hst : FusedDomInv S m st)
    (obj : ObjId) (hlive : st.base.refs.inv.heap.live obj = true)
    (hne : st.base.frames ≠ [])
    (hlt : st.base.refs.stack.length < st.base.stackCap) :
    let st' := retainPushStackState st obj
    let m' := writeStackSlotMem st' m st.base.refs.stack.length
    FusedPushCachedDenotes A m st obj = .ok st' m' ∧
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.stack = st.base.refs.stack ++ [some obj] ∧
      st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
      st'.base.frames = st.base.frames ∧
      st'.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0)) ∧
      (st.base.onHeap = false → m' = m) ∧
      (st.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
        st.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize m = .ok m0 ∧ m' = m0 ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m' j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id)) := by
  intro st' m'
  have hret := retain_only_inv hst hlive
  obtain ⟨hinvR, hmultiR, hoccObj, hoccGen, htrackEq, hstackR, hrootR,
    hkeyR, hframesR, hcapR, honR, hptrR, hcptrR⟩ := hret
  let stR : FusedDomState := { st with base := { st.base with
    refs := { st.base.refs with
      inv := st.base.refs.inv.retainCachedModel obj } } }
  have htrackEqR : stR.trackedOccurs = st.trackedOccurs := by
    funext o; exact htrackEq o
  have hoccGenR : ∀ o, stR.base.refs.inv.owned.occurs o =
      st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0) := by
    intro o
    have ho := hoccGen o
    simpa [stR] using ho
  have hoccObjR : stR.base.refs.inv.owned.occurs obj =
      st.base.refs.inv.owned.occurs obj + 1 := by
    simpa [stR] using hoccObj
  have hslackR : ∀ o, (some obj : Option ObjId) = some o →
      stR.trackedOccurs o + 1 ≤ stR.base.refs.inv.owned.occurs o := by
    intro o ho
    injection ho with hEq
    subst o
    have hb := hst.trackedBound obj
    have htr : stR.trackedOccurs obj = st.trackedOccurs obj := htrackEq obj
    rw [htr, hoccObjR]
    omega
  have hstep := push_stack_step hinvR hlt (some obj) hslackR
  obtain ⟨hwf, hinv, hinvEq, hrootEq, hstackEq, hcacheEq, hcapEq, honEq,
    hptrEq, hkeyEq, hscratchEq, hcacheEnEq, hpendingEq, hframesEq,
    mInline, mHeap, htracked⟩ := hstep
  have hstateEq : stR.pushStack (some obj) = st' := by
    simp [stR, st', retainPushStackState, FusedDomState.pushStack]
  have hmEq : writeStackSlotMem stR m st.base.refs.stack.length = m' := by
    have hptrInv : stR.stackPtr = st.stackPtr := by rw [hptrR]
    have hptrSt' : st'.stackPtr = st.stackPtr := by simp [st', retainPushStackState]
    simp [writeStackSlotMem, m', hptrInv, hptrSt']
  have hden : FusedPushCachedDenotes A m st obj = .ok st' m' := by
    simp [FusedPushCachedDenotes, hne, hlt, st', m']
  have hmHeapOut : st.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
      st.stackPtr = some p ∧
      writeRange p (fun _ => 0)
        (st.base.refs.stack.length * fusedStackElemSize)
        fusedStackElemSize m = .ok m0 ∧ m' = m0 ∧
      (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
        p.Readable m' j) ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) := by
    intro hon
    have honR : stR.base.onHeap = true := by simpa [stR] using hon
    obtain ⟨p, m0, hptr, hst1ptr, hwr, hm0, hread, hother⟩ := mHeap honR
    have hm'eq : m' = m0 := by
      rw [← hmEq]
      exact hm0
    refine ⟨p, m0, by simpa [stR] using hptr, hwr, hm'eq, ?_, ?_⟩
    · simpa [hm'eq, hm0] using hread
    · simpa [hm'eq, hm0] using hother
  refine ⟨hden, by rw [← hmEq]; exact hwf, by rw [← hstateEq]; exact hinv,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmHeapOut⟩
  · rw [← hstateEq, hinvEq]
    exact hmultiR
  · rw [← hstateEq]
    simpa [stR] using hstackEq
  · rw [← hstateEq, hinvEq]
  · simp [st', retainPushStackState]
  · simpa [st', retainPushStackState] using hoccObj
  · intro o
    simpa [st', retainPushStackState] using hoccGen o
  · intro honF
    have honR : stR.base.onHeap = false := by simpa [stR] using honF
    rw [← hmEq, mInline honR]

private theorem retain_equal_ok_out {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (obj : ObjId)
    (hlive : st.base.refs.inv.heap.live obj = true)
    (hne : st.base.frames ≠ [])
    (heq : st.base.refs.stack.length = st.base.stackCap)
    {es : FusedDomState} {me : Mem}
    (hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .ok es me) :
    let st' := retainPushStackState es obj
    let m' := writeStackSlotMem st' me es.base.refs.stack.length
    FusedPushCachedDenotes A m st obj = .ok st' m' ∧
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.stack = st.base.refs.stack ++ [some obj] ∧
      st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
      st'.base.frames = st.base.frames ∧
      st'.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0)) ∧
      st'.base.stackCap = es.base.stackCap ∧
      st'.base.onHeap = es.base.onHeap ∧
      st'.stackPtr = es.stackPtr ∧
      st'.base.keyCache = es.base.keyCache ∧
      (es.base.onHeap = false → m' = me) ∧
      (es.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
        es.stackPtr = some p ∧ st'.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize me = .ok m0 ∧ m' = m0 ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m' j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = me.cells id)) := by
  intro st' m'
  have hneedGt : st.base.stackCap < st.base.refs.stack.length + 1 := by omega
  obtain ⟨hwfE, hinvE, hrefsE, hframesE, hpendingE, hscratchE, hkeyE, hcacheE,
    hneedLe⟩ := push_ensure_success_facts hA hst hneedGt hEnsure
  have hliveE : es.base.refs.inv.heap.live obj = true := by
    rw [hrefsE]; exact hlive
  have hret := retain_only_inv hinvE hliveE
  obtain ⟨hinvR, hmultiR, hoccObj, hoccGen, htrackEq, hstackR, hrootR,
    hkeyR, hframesR, hcapR, honR, hptrR, hcptrR⟩ := hret
  let esR : FusedDomState := { es with base := { es.base with
    refs := { es.base.refs with
      inv := es.base.refs.inv.retainCachedModel obj } } }
  have htrackEqR : ∀ o, esR.trackedOccurs o = es.trackedOccurs o := by
    intro o
    have h := htrackEq o
    change esR.trackedOccurs o = es.trackedOccurs o
    exact h
  have hoccGenR : ∀ o, esR.base.refs.inv.owned.occurs o =
      es.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0) := by
    intro o
    have h := hoccGen o
    simpa [esR] using h
  have hoccObjR : esR.base.refs.inv.owned.occurs obj =
      es.base.refs.inv.owned.occurs obj + 1 := by
    simpa [esR] using hoccObj
  have hstackLenE : es.base.refs.stack.length = st.base.refs.stack.length := by
    rw [hrefsE]
  have hltE : es.base.refs.stack.length < es.base.stackCap := by omega
  have hslackR : ∀ o, (some obj : Option ObjId) = some o →
      esR.trackedOccurs o + 1 ≤ esR.base.refs.inv.owned.occurs o := by
    intro o ho
    injection ho with hEq
    subst o
    have htr := htrackEqR obj
    have hb := hinvE.trackedBound obj
    rw [htr, hoccObjR]
    omega
  have hstep := push_stack_step hinvR hltE (some obj) hslackR
  obtain ⟨hwf, hinv, hinvEq, hrootEq, hstackEq, hcacheEq, hcapEq, honEq,
    hptrEq, hkeyEq, hscratchEq, hcacheEnEq, hpendingEq, hframesEq,
    mInline, mHeap, htracked⟩ := hstep
  have hstateEq : esR.pushStack (some obj) = st' := by
    simp [esR, st', retainPushStackState, FusedDomState.pushStack]
  have hmEq : writeStackSlotMem esR me es.base.refs.stack.length = m' := by
    have hptrEqR : esR.stackPtr = es.stackPtr := by rw [hptrR]
    have hptrEqST' : st'.stackPtr = es.stackPtr := by
      simp [st', retainPushStackState]
    simp [writeStackSlotMem, m', hptrEqR, hptrEqST']
  have hnotlt : ¬ st.base.refs.stack.length < st.base.stackCap := by omega
  have hden : FusedPushCachedDenotes A m st obj = .ok st' m' := by
    simp [FusedPushCachedDenotes, hne, hnotlt, hEnsure, st', m']
  have hstackOut : st'.base.refs.stack = st.base.refs.stack ++ [some obj] := by
    rw [← hstateEq, hstackEq, hrefsE]
  have hrootOut : st'.base.refs.root = st.base.refs.root := by
    rw [← hstateEq, hrootEq, hrefsE]
  have hframesOut : st'.base.frames = st.base.frames := by
    rw [← hstateEq, hframesEq]
    simp [pushFrames, esR, hframesE]
  have hkeyOut : st'.base.keyCache = es.base.keyCache := by
    rw [← hstateEq]
    exact hkeyEq
  have hcapOut : st'.base.stackCap = es.base.stackCap := by
    rw [← hstateEq]; exact hcapEq
  have honOut : st'.base.onHeap = es.base.onHeap := by
    rw [← hstateEq]; exact honEq
  have hptrOut : st'.stackPtr = es.stackPtr := by
    rw [← hstateEq]; exact hptrEq
  have hmultiOut : Invocation.MultiSafe S st'.base.refs.inv := by
    rw [← hstateEq, hinvEq]
    exact hmultiR
  have hlenR : es.base.refs.stack.length = st.base.refs.stack.length := by
    rw [hrefsE]
  have hmemOut : es.base.onHeap = false → m' = me := by
    intro hon
    have honR : esR.base.onHeap = false := by simpa [esR] using hon
    rw [← hmEq]
    exact mInline honR
  have hmHeapOut : es.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
      es.stackPtr = some p ∧ st'.stackPtr = some p ∧
      writeRange p (fun _ => 0)
        (st.base.refs.stack.length * fusedStackElemSize)
        fusedStackElemSize me = .ok m0 ∧ m' = m0 ∧
      (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
        p.Readable m' j) ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = me.cells id) := by
    intro hon
    have honR : esR.base.onHeap = true := by simpa [esR] using hon
    obtain ⟨p, m0, hptr, hst1ptr, hwr, hm0, hread, hother⟩ := mHeap honR
    have hptr' : es.stackPtr = some p := by
      rw [← hptrR]
      exact hptr
    have hst1ptr' : st'.stackPtr = some p := by
      rw [← hstateEq]
      exact hst1ptr
    have hm'eq : m' = m0 := by
      rw [← hmEq]
      exact hm0
    refine ⟨p, m0, hptr', hst1ptr', ?_, hm'eq, ?_, ?_⟩
    · simpa [hlenR] using hwr
    · intro j hj
      have hj' : j < (esR.base.refs.stack.length + 1) * fusedStackElemSize := by
        rwa [hlenR]
      simpa [hm'eq, hm0] using hread j hj'
    · intro id hid
      simpa [hm'eq, hm0] using hother id hid
  refine ⟨hden, by rw [← hmEq]; exact hwf, by rw [← hstateEq]; exact hinv,
    hmultiOut, hstackOut, ?_, ?_, ?_, ?_, hcapOut, honOut, hptrOut, hkeyOut,
    hmemOut, hmHeapOut⟩
  · have hL : esR.base.refs.inv = es.base.refs.inv.retainCachedModel obj := rfl
    rw [← hstateEq, hinvEq, hL, hrefsE]
  · exact hframesOut
  · have hoccSt : st'.base.refs.inv.owned.occurs obj =
        es.base.refs.inv.owned.occurs obj + 1 := by
      rw [← hstateEq, hinvEq]
      simpa [esR] using hoccObjR
    rw [hoccSt, hrefsE]
  · intro o
    have hoccSt : st'.base.refs.inv.owned.occurs o =
        es.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0) := by
      rw [← hstateEq, hinvEq]
      simpa [esR] using hoccGenR o
    rw [hoccSt, hrefsE]

private theorem retain_equal_fail_out {S : Singletons} {A : AllocOp}
    {m : Mem} {st : FusedDomState} (hst : FusedDomInv S m st)
    (obj : ObjId) (hne : st.base.frames ≠ [])
    (heq : st.base.refs.stack.length = st.base.stackCap)
    {mf : Mem}
    (hFail : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .fail mf) :
    mf = m ∧
      FusedPushCachedDenotes A m st obj = .error .noMemory st m ∧
      FusedDomInv S m st ∧
      Invocation.MultiSafe S st.base.refs.inv ∧
      st.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj := by
  have hmf := push_ensure_fail_eq hFail
  have hnotlt : ¬ st.base.refs.stack.length < st.base.stackCap := by omega
  have hden : FusedPushCachedDenotes A m st obj = .error .noMemory st m := by
    simp [FusedPushCachedDenotes, hne, hnotlt, hFail, hmf]
  exact ⟨hmf, hden, hst, hst.valid.1.1, rfl⟩

theorem Fused_pushCached_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (obj : ObjId)
    (hlive : st.base.refs.inv.heap.live obj = true) :
    (st.base.frames = [] →
      FusedPushCachedDenotes A m st obj = .ok (retainRootState st obj) m ∧
      FusedDomInv S m (retainRootState st obj) ∧
      Invocation.MultiSafe S (retainRootState st obj).base.refs.inv ∧
      (retainRootState st obj).base.refs.root = some obj ∧
      (retainRootState st obj).base.refs.stack = st.base.refs.stack ∧
      (retainRootState st obj).base.frames = [] ∧
      (retainRootState st obj).base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, (retainRootState st obj).base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0))) ∧
    (st.base.frames ≠ [] → st.base.refs.stack.length < st.base.stackCap →
      let st' := retainPushStackState st obj
      let m' := writeStackSlotMem st' m st.base.refs.stack.length
      FusedPushCachedDenotes A m st obj = .ok st' m' ∧
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.stack = st.base.refs.stack ++ [some obj] ∧
      st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
      st'.base.frames = st.base.frames ∧
      st'.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0)) ∧
      (st.base.onHeap = false → m' = m) ∧
      (st.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
        st.stackPtr = some p ∧
        writeRange p (fun _ => 0)
          (st.base.refs.stack.length * fusedStackElemSize)
          fusedStackElemSize m = .ok m0 ∧ m' = m0 ∧
        (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
          p.Readable m' j) ∧
        (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id))) ∧
    (st.base.frames ≠ [] → st.base.refs.stack.length = st.base.stackCap →
      (∀ es me, FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .ok es me →
        let st' := retainPushStackState es obj
        let m' := writeStackSlotMem st' me es.base.refs.stack.length
        FusedPushCachedDenotes A m st obj = .ok st' m' ∧
        m'.WF ∧ FusedDomInv S m' st' ∧
        Invocation.MultiSafe S st'.base.refs.inv ∧
        st'.base.refs.stack = st.base.refs.stack ++ [some obj] ∧
        st'.base.refs.inv = st.base.refs.inv.retainCachedModel obj ∧
        st'.base.frames = st.base.frames ∧
        st'.base.refs.inv.owned.occurs obj =
          st.base.refs.inv.owned.occurs obj + 1 ∧
        (∀ o, st'.base.refs.inv.owned.occurs o =
          st.base.refs.inv.owned.occurs o + (if o = obj then 1 else 0)) ∧
        st'.base.stackCap = es.base.stackCap ∧
        st'.base.onHeap = es.base.onHeap ∧
        st'.stackPtr = es.stackPtr ∧
        st'.base.keyCache = es.base.keyCache ∧
        (es.base.onHeap = false → m' = me) ∧
        (es.base.onHeap = true → ∃ p : Ptr, ∃ m0 : Mem,
          es.stackPtr = some p ∧ st'.stackPtr = some p ∧
          writeRange p (fun _ => 0)
            (st.base.refs.stack.length * fusedStackElemSize)
            fusedStackElemSize me = .ok m0 ∧ m' = m0 ∧
          (∀ j, j < (st.base.refs.stack.length + 1) * fusedStackElemSize →
            p.Readable m' j) ∧
          (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = me.cells id))) ∧
      (∀ mf, FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) = .fail mf →
        mf = m ∧
        FusedPushCachedDenotes A m st obj = .error .noMemory st m ∧
        FusedDomInv S m st ∧
        Invocation.MultiSafe S st.base.refs.inv ∧
        st.base.refs.inv.owned.occurs obj =
          st.base.refs.inv.owned.occurs obj)) ∧
    (∀ st' m', FusedPushCachedDenotes A m st obj = .ok st' m' →
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv ∧
      st'.base.refs.inv.owned.occurs obj =
        st.base.refs.inv.owned.occurs obj + 1 ∧
      (∀ o, o ≠ obj → st'.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o)) ∧
    (∀ e st' m', FusedPushCachedDenotes A m st obj = .error e st' m' →
      e = .noMemory ∧ m' = m ∧ st' = st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hframes
    obtain ⟨hden, hinv, hmulti, hroot, hstack, hframesOut, hoccObj, hoccGen, -⟩ :=
      retain_root_out hst obj hlive hframes
    exact ⟨hden, hinv, hmulti, hroot, hstack, hframesOut, hoccObj, hoccGen⟩
  · intro hne hlt
    exact retain_stack_out hst obj hlive hne hlt
  · intro hne heq
    constructor
    · intro es me hEnsure
      exact retain_equal_ok_out hA hst obj hlive hne heq hEnsure
    · intro mf hFail
      exact retain_equal_fail_out hst obj hne heq hFail
  · intro st' m' hok
    by_cases hframes : st.base.frames = []
    · obtain ⟨hden, hinv, hmulti, hroot, hstack, hframesOut, hoccObj, hoccGen, -⟩ :=
        retain_root_out hst obj hlive hframes
      rw [hden] at hok
      injection hok with hstEq hmEq
      subst st'; subst m'
      refine ⟨hst.wf, hinv, hmulti, by simpa [retainRootState] using hoccObj, ?_⟩
      intro o ho
      have := hoccGen o
      simpa [retainRootState, if_neg ho] using this
    · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hframes, hoccObj,
          hoccGen, mInline, mHeap⟩ := retain_stack_out hst obj hlive hframes hlt
        rw [hden] at hok
        injection hok with hstEq hmEq
        subst st'; subst m'
        refine ⟨hwf, hinv, hmulti, ?_, ?_⟩
        · exact hoccObj
        · intro o ho
          have := hoccGen o
          simpa [retainPushStackState, if_neg ho] using this
      · have heq : st.base.refs.stack.length = st.base.stackCap := by
          have := hst.valid.2.1
          omega
        cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
        | ok es me =>
            obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hframes, hoccObj,
              hoccGen, hcap, hkey⟩ :=
              retain_equal_ok_out hA hst obj hlive hframes heq hEnsure
            rw [hden] at hok
            injection hok with hstEq hmEq
            subst st'; subst m'
            refine ⟨hwf, hinv, hmulti, ?_, ?_⟩
            · exact hoccObj
            · intro o ho
              have := hoccGen o
              simpa [if_neg ho] using this
        | fail mf =>
            obtain ⟨hmf, hden, -, -, -⟩ :=
              retain_equal_fail_out hst obj hframes heq hEnsure
            rw [hden] at hok
            cases hok
  · intro e st' m' herrRes
    by_cases hframes : st.base.frames = []
    · obtain ⟨hden, -⟩ := retain_root_out hst obj hlive hframes
      rw [hden] at herrRes
      cases herrRes
    · by_cases hlt : st.base.refs.stack.length < st.base.stackCap
      · obtain ⟨hden, -⟩ := retain_stack_out hst obj hlive hframes hlt
        rw [hden] at herrRes
        cases herrRes
      · have heq : st.base.refs.stack.length = st.base.stackCap := by
          have := hst.valid.2.1
          omega
        cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
        | ok es me =>
            obtain ⟨hden, -⟩ := retain_equal_ok_out hA hst obj hlive hframes heq hEnsure
            rw [hden] at herrRes
            cases herrRes
        | fail mf =>
            obtain ⟨hmf, hden, hinv, hmulti, hocc⟩ :=
              retain_equal_fail_out hst obj hframes heq hEnsure
            rw [hden] at herrRes
            injection herrRes with he hstEq hmEq
            exact ⟨he.symm, hmEq.symm, hstEq.symm⟩

private theorem push_ok_pending {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState} (hA : A.Admissible)
    (hst : FusedDomInv S m st) (value : Option ObjId)
    {st' : FusedDomState} {m' : Mem}
    (hres : FusedPushDenotes A E m st value = .ok st' m') :
    st'.base.pending = st.base.pending := by
  unfold FusedPushDenotes at hres
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at hres
    injection hres with hstEq hmEq
    subst st'; simp [FusedDomState.setRoot]
  · rw [if_neg hf] at hres
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at hres
      injection hres with hstEq hmEq
      subst st'; simp [FusedDomState.pushStack]
    · rw [if_neg hlt] at hres
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hEnsure] at hres
          injection hres with hstEq hmEq
          subst st'
          have hneedGt : st.base.stackCap < st.base.refs.stack.length + 1 := by
            have := hst.valid.2.1; omega
          have hpendingEns := (push_ensure_success_facts hA hst hneedGt hEnsure).2.2.2.2.1
          simp [FusedDomState.pushStack, hpendingEns]
      | fail mf =>
          rw [hEnsure] at hres
          cases value with
          | none => cases hres
          | some o => cases hres

private theorem push_error_pending {S : Singletons} {A : AllocOp} {E : Env}
    {m : Mem} {st : FusedDomState}
    (value : Option ObjId)
    {e : Fail} {st' : FusedDomState} {m' : Mem}
    (hres : FusedPushDenotes A E m st value = .error e st' m') :
    st'.base.pending = st.base.pending := by
  unfold FusedPushDenotes at hres
  by_cases hf : st.base.frames = []
  · rw [if_pos hf] at hres; cases hres
  · rw [if_neg hf] at hres
    by_cases hlt : st.base.refs.stack.length < st.base.stackCap
    · rw [if_pos hlt] at hres; cases hres
    · rw [if_neg hlt] at hres
      cases hEnsure : FusedEnsureDenotes A m st (st.base.refs.stack.length + 1) with
      | ok es me =>
          rw [hEnsure] at hres
          cases hres
      | fail mf =>
          rw [hEnsure] at hres
          cases value with
          | none =>
              simp at hres
              rcases hres with ⟨-, hstEq, -⟩
              rw [← hstEq]
          | some o =>
              simp at hres
              rcases hres with ⟨-, hstEq, -⟩
              rw [← hstEq]

private theorem note_state_inv {S : Singletons} {m : Mem}
    {st : FusedDomState} (hst : FusedDomInv S m st) (e : Fail) :
    let stN : FusedDomState := { st with base := FusedNoteState st.base e }
    FusedDomInv S m stN ∧
      Invocation.MultiSafe S stN.base.refs.inv ∧
      stN.base.pending = (if st.base.pending = none then some e else st.base.pending) ∧
      stN.base.refs = st.base.refs ∧
      stN.base.frames = st.base.frames ∧
      stN.base.scratch = st.base.scratch ∧
      stN.base.keyCache = st.base.keyCache ∧
      stN.base.cacheEnabled = st.base.cacheEnabled ∧
      stN.base.stackCap = st.base.stackCap ∧
      stN.base.onHeap = st.base.onHeap ∧
      stN.stackPtr = st.stackPtr ∧
      stN.cachePtr = st.cachePtr := by
  intro stN
  have hpend : stN.base.pending =
      (if st.base.pending = none then some e else st.base.pending) := by
    unfold stN FusedNoteState
    by_cases hp : st.base.pending = none
    · simp [hp]
    · simp [hp]
  have hfields : stN.base.refs = st.base.refs ∧
      stN.base.frames = st.base.frames ∧
      stN.base.scratch = st.base.scratch ∧
      stN.base.keyCache = st.base.keyCache ∧
      stN.base.cacheEnabled = st.base.cacheEnabled ∧
      stN.base.stackCap = st.base.stackCap ∧
      stN.base.onHeap = st.base.onHeap ∧
      stN.stackPtr = st.stackPtr ∧
      stN.cachePtr = st.cachePtr := by
    unfold stN FusedNoteState
    by_cases hp : st.base.pending = none <;> simp [hp]
  rcases hfields with ⟨hrefs, hframes, hscratch, hkey, hcacheEn, hcap, hon,
    hptr, hcptr⟩
  have hvalidN : FusedBuilderValid S m stN.base := by
    simpa [FusedBuilderValid, hrefs, hcap, hframes, hscratch, hkey]
      using hst.valid
  have hinv : FusedDomInv S m stN := by
    refine ⟨hst.wf, hvalidN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hframes] using hst.framesOrdered
    · intro honN
      have honS : st.base.onHeap = true := by rwa [hon] at honN
      obtain ⟨hpos, p, hptrS, hcell⟩ := hst.heapStack honS
      refine ⟨by rwa [hcap], p, by rwa [hptr], ?_⟩
      unfold FusedDomStackCell at hcell ⊢
      simpa [hcap, hrefs] using hcell
    · intro honF
      have honF' : st.base.onHeap = false := by rwa [hon] at honF
      have h := hst.inlineStack honF'
      refine ⟨by rw [hptr]; exact h.1, ?_⟩
      simpa [hcap] using h.2
    · have h := hst.cachePtrInv
      constructor
      · constructor
        · intro hk
          have hk' : st.base.keyCache = none := by rwa [hkey] at hk
          have hc : st.cachePtr = none := h.1.mp hk'
          rwa [hcptr]
        · intro hpnone
          have hp' : st.cachePtr = none := by rwa [hcptr] at hpnone
          have hk : st.base.keyCache = none := h.1.mpr hp'
          rwa [hkey]
      · intro kc hkc
        have hkc' : st.base.keyCache = some kc := by rwa [hkey] at hkc
        obtain ⟨cp, hcp, hcell⟩ := h.2 kc hkc'
        refine ⟨cp, by rwa [hcptr], ?_⟩
        exact hcell
    · simpa [hrefs] using hst.refsCacheEmpty
    · simp only [FusedDomState.trackedOccurs, FusedDomState.trackedIds,
        hrefs, hkey]
      exact hst.trackedBound
    · exact hst.stackCacheDistinct
    · intro sp q hsp hq
      exact hst.stackScratchDistinct sp q hsp (by rwa [hscratch] at hq)
    · intro cp q hcp hq
      exact hst.cacheScratchDistinct cp q hcp (by rwa [hscratch] at hq)
  refine ⟨hinv, ?_, hpend, hrefs, hframes, hscratch, hkey, hcacheEn, hcap,
    hon, hptr, hcptr⟩
  rw [hrefs]; exact hst.valid.1.1

theorem Fused_pushBuilt_contract {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) {m : Mem} {st : FusedDomState}
    (hst : FusedDomInv S m st) (built : Except Fail ObjId)
    (herrok : ∀ o, built = .ok o → o ∉ st.base.refs.inv.errRefs)
    (hslackok : ∀ o, built = .ok o →
      st.trackedOccurs o + 1 ≤ st.base.refs.inv.owned.occurs o) :
    (∀ o, built = .ok o →
      FusedPushBuiltDenotes A E m st built =
        FusedPushDenotes A E m st (some o) ∧
      (∀ st' m', FusedPushDenotes A E m st (some o) = .ok st' m' →
        m'.WF ∧ FusedDomInv S m' st' ∧
        st'.base.pending = st.base.pending ∧
        Invocation.MultiSafe S st'.base.refs.inv ∧
        st'.base.refs.inv.owned.occurs o =
          st.base.refs.inv.owned.occurs o) ∧
      (∀ e st' m', FusedPushDenotes A E m st (some o) = .error e st' m' →
        e = .noMemory ∧ m' = m ∧ st'.base.pending = st.base.pending)) ∧
    (∀ e, built = .error e →
      let stN : FusedDomState := { st with base := FusedNoteState st.base e }
      FusedPushBuiltDenotes A E m st built =
        FusedPushDenotes A E m stN none ∧
      stN.base.pending = (if st.base.pending = none then some e else st.base.pending) ∧
      FusedDomInv S m stN ∧
      Invocation.MultiSafe S stN.base.refs.inv ∧
      (∀ st' m', FusedPushDenotes A E m stN none = .ok st' m' →
        m'.WF ∧ FusedDomInv S m' st' ∧
        st'.base.pending = stN.base.pending ∧
        Invocation.MultiSafe S st'.base.refs.inv) ∧
      (∀ e2 st' m', FusedPushDenotes A E m stN none = .error e2 st' m' →
        e2 = .noMemory ∧ m' = m ∧ st'.base.pending = stN.base.pending)) ∧
    (∀ st' m', FusedPushBuiltDenotes A E m st built = .ok st' m' →
      m'.WF ∧ FusedDomInv S m' st' ∧
      Invocation.MultiSafe S st'.base.refs.inv) ∧
    (∀ e st' m', FusedPushBuiltDenotes A E m st built = .error e st' m' →
      e = .noMemory ∧ m' = m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o hok
    have herrV : ∀ x, (some o : Option ObjId) = some x →
        x ∉ st.base.refs.inv.errRefs := by
      intro x hx; injection hx with hEq; subst x; exact herrok o hok
    have hslackV : ∀ x, (some o : Option ObjId) = some x →
        st.trackedOccurs x + 1 ≤ st.base.refs.inv.owned.occurs x := by
      intro x hx; injection hx with hEq; subst x; exact hslackok o hok
    have hpush := Fused_push_contract (S := S) (A := A) (E := E) hA hst
      (some o) herrV hslackV
    obtain ⟨_, _, _, hpushOk, hpushErr⟩ := hpush
    have hden : FusedPushBuiltDenotes A E m st built =
        FusedPushDenotes A E m st (some o) := by
      simp [FusedPushBuiltDenotes, hok]
    refine ⟨hden, ?_, ?_⟩
    · intro st' m' hres
      obtain ⟨hwf, hinv, hmulti, howned, -⟩ := hpushOk st' m' hres
      exact ⟨hwf, hinv, push_ok_pending hA hst (some o) hres, hmulti, howned o⟩
    · intro e st' m' hres
      obtain ⟨he, hm, -⟩ := hpushErr e st' m' hres
      exact ⟨he, hm, push_error_pending (S := S) (some o) hres⟩
  · intro e herrBuilt
    let stN : FusedDomState := { st with base := FusedNoteState st.base e }
    obtain ⟨hinvN, hmultiN, hpend, hrefsN, hframesN, hscratchN, hkeyN,
      hcacheEnN, hcapN, honN, hptrN, hcptrN⟩ := note_state_inv hst e
    have hden : FusedPushBuiltDenotes A E m st built =
        FusedPushDenotes A E m stN none := by
      simp [FusedPushBuiltDenotes, herrBuilt, stN]
    have herrV : ∀ x, (none : Option ObjId) = some x →
        x ∉ stN.base.refs.inv.errRefs := by intro x hx; cases hx
    have hslackV : ∀ x, (none : Option ObjId) = some x →
        stN.trackedOccurs x + 1 ≤ stN.base.refs.inv.owned.occurs x := by
      intro x hx; cases hx
    have hpush := Fused_push_contract (S := S) (A := A) (E := E) hA hinvN
      none herrV hslackV
    obtain ⟨_, _, _, hpushOk, hpushErr⟩ := hpush
    refine ⟨hden, hpend, hinvN, hmultiN, ?_, ?_⟩
    · intro st' m' hres
      obtain ⟨hwf, hinv, hmulti, -, -⟩ := hpushOk st' m' hres
      exact ⟨hwf, hinv, push_ok_pending hA hinvN none hres, hmulti⟩
    · intro e2 st' m' hres
      obtain ⟨he, hm, -⟩ := hpushErr e2 st' m' hres
      exact ⟨he, hm, push_error_pending (S := S) none hres⟩
  · intro st' m' hok
    cases built with
    | ok o =>
        have herrV : ∀ x, (some o : Option ObjId) = some x →
            x ∉ st.base.refs.inv.errRefs := by
          intro x hx; injection hx with hEq; subst x; exact herrok o rfl
        have hslackV : ∀ x, (some o : Option ObjId) = some x →
            st.trackedOccurs x + 1 ≤ st.base.refs.inv.owned.occurs x := by
          intro x hx; injection hx with hEq; subst x; exact hslackok o rfl
        have hpush := Fused_push_contract (S := S) (A := A) (E := E) hA hst
          (some o) herrV hslackV
        obtain ⟨_, _, _, hpushOk, _⟩ := hpush
        have hden : FusedPushBuiltDenotes A E m st (.ok o) =
            FusedPushDenotes A E m st (some o) := by simp [FusedPushBuiltDenotes]
        rw [hden] at hok
        obtain ⟨hwf, hinv, hmulti, -, -⟩ := hpushOk st' m' hok
        exact ⟨hwf, hinv, hmulti⟩
    | error e =>
        let stN : FusedDomState := { st with base := FusedNoteState st.base e }
        obtain ⟨hinvN, hmultiN, hpend, hrefsN, hframesN, hscratchN, hkeyN,
          hcacheEnN, hcapN, honN, hptrN, hcptrN⟩ := note_state_inv hst e
        have hden : FusedPushBuiltDenotes A E m st (.error e) =
            FusedPushDenotes A E m stN none := by
          simp [FusedPushBuiltDenotes, stN]
        have herrV : ∀ x, (none : Option ObjId) = some x →
            x ∉ stN.base.refs.inv.errRefs := by intro x hx; cases hx
        have hslackV : ∀ x, (none : Option ObjId) = some x →
            stN.trackedOccurs x + 1 ≤ stN.base.refs.inv.owned.occurs x := by
          intro x hx; cases hx
        have hpush := Fused_push_contract (S := S) (A := A) (E := E) hA hinvN
          none herrV hslackV
        obtain ⟨_, _, _, hpushOk, _⟩ := hpush
        rw [hden] at hok
        obtain ⟨hwf, hinv, hmulti, -, -⟩ := hpushOk st' m' hok
        exact ⟨hwf, hinv, hmulti⟩
  · intro e st' m' herrRes
    cases built with
    | ok o =>
        have herrV : ∀ x, (some o : Option ObjId) = some x →
            x ∉ st.base.refs.inv.errRefs := by
          intro x hx; injection hx with hEq; subst x; exact herrok o rfl
        have hslackV : ∀ x, (some o : Option ObjId) = some x →
            st.trackedOccurs x + 1 ≤ st.base.refs.inv.owned.occurs x := by
          intro x hx; injection hx with hEq; subst x; exact hslackok o rfl
        have hpush := Fused_push_contract (S := S) (A := A) (E := E) hA hst
          (some o) herrV hslackV
        obtain ⟨_, _, _, _, hpushErr⟩ := hpush
        have hden : FusedPushBuiltDenotes A E m st (.ok o) =
            FusedPushDenotes A E m st (some o) := by simp [FusedPushBuiltDenotes]
        rw [hden] at herrRes
        obtain ⟨he, hm, -⟩ := hpushErr e st' m' herrRes
        exact ⟨he, hm⟩
    | error e0 =>
        let stN : FusedDomState := { st with base := FusedNoteState st.base e0 }
        obtain ⟨hinvN, hmultiN, hpend, hrefsN, hframesN, hscratchN, hkeyN,
          hcacheEnN, hcapN, honN, hptrN, hcptrN⟩ := note_state_inv hst e0
        have hden : FusedPushBuiltDenotes A E m st (.error e0) =
            FusedPushDenotes A E m stN none := by
          simp [FusedPushBuiltDenotes, stN]
        have herrV : ∀ x, (none : Option ObjId) = some x →
            x ∉ stN.base.refs.inv.errRefs := by intro x hx; cases hx
        have hslackV : ∀ x, (none : Option ObjId) = some x →
            stN.trackedOccurs x + 1 ≤ stN.base.refs.inv.owned.occurs x := by
          intro x hx; cases hx
        have hpush := Fused_push_contract (S := S) (A := A) (E := E) hA hinvN
          none herrV hslackV
        obtain ⟨_, _, _, _, hpushErr⟩ := hpush
        rw [hden] at herrRes
        obtain ⟨he, hm, -⟩ := hpushErr e st' m' herrRes
        exact ⟨he, hm⟩

/-! ## Non-vacuity witnesses -/

private def domNoAlloc : AllocOp := { alloc := fun _ _ => none }

private theorem domNoAlloc_admissible : domNoAlloc.Admissible := by
  intro m n p m' hwf h
  simp [domNoAlloc] at h

private theorem domSampleMultiSafe :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private theorem dom_sample_owned_occurs3 :
    sampleInvocation.owned.occurs 3 = 1 := by
  change ([3] : List ObjId).occurs 3 = 1
  rw [dom_node_occur]
  simp

private theorem dom_sample_not_err3 :
    (3 : ObjId) ∉ sampleInvocation.errRefs := by
  decide

private theorem dom_replicate_none_filterMap (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

@[reducible] private def domFrame : FusedFrame :=
  { isObject := false, start := 0, failed := false }

@[reducible] private def domFullNoneStack : List (Option ObjId) :=
  List.replicate fusedInlineNodes none

private theorem domFullNoneStack_length :
    domFullNoneStack.length = fusedInlineNodes := by
  simp [domFullNoneStack]

private theorem domFullNoneStack_filterMap :
    domFullNoneStack.filterMap id = [] := by
  simpa [domFullNoneStack] using dom_replicate_none_filterMap fusedInlineNodes

private theorem dom_bound_empty (o : ObjId) :
    (([] : List (Option ObjId)).filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
  rw [show ([].occurs o) = 0 from rfl]
  exact Nat.zero_le _

private theorem dom_bound_one (o : ObjId) :
    (([some 3] : List (Option ObjId)).filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  change ([3] : List ObjId).occurs o ≤ ([3] : List ObjId).occurs o
  exact Nat.le_refl _

private theorem dom_bound_full (o : ObjId) :
    (domFullNoneStack.filterMap id).occurs o ≤
      sampleInvocation.owned.occurs o := by
  rw [domFullNoneStack_filterMap]
  change ([] : List ObjId).occurs o ≤ sampleInvocation.owned.occurs o
  rw [show ([].occurs o) = 0 from rfl]
  exact Nat.zero_le _

@[reducible] private def domInlineState (stack : List (Option ObjId)) (cap : Nat)
    (frames : List FusedFrame) (pending : Option Fail) : FusedDomState :=
  { base :=
      { refs := { inv := sampleInvocation, cache := [], stack := stack, root := none }
        stackCap := cap
        onHeap := false
        frames := frames
        pending := pending
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := true }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

private theorem domInlineValid_of (stack : List (Option ObjId)) (cap : Nat)
    (frames : List FusedFrame) (pending : Option Fail)
    (hbound : ∀ o, (stack.filterMap id).occurs o ≤ sampleInvocation.owned.occurs o)
    (hlen : stack.length ≤ cap) (hcap : cap ≤ maxUsize)
    (hflen : frames.length ≤ maxFrames)
    (hstart : ∀ f ∈ frames, f.start ≤ stack.length) :
    FusedBuilderValid sampleSingletons Mem.empty
      (domInlineState stack cap frames pending).base := by
  refine ⟨⟨domSampleMultiSafe, ?_⟩, hlen, hcap, hflen, hstart, ?_, ?_⟩
  · intro o
    have hb := hbound o
    have hz : ([] : List ObjId).occurs o = 0 := rfl
    have hroot : rootOccurs none o = 0 := by simp [rootOccurs, List.occurs]
    simp only [domInlineState, FusedRefs.OwnedBound, FusedRefs.stackIds,
      hz, hroot, Nat.zero_add, Nat.add_zero]
    exact hb
  · simp [domInlineState, ScratchState.WF, ScratchState.empty]
  · intro kc hkc
    simp [domInlineState] at hkc

private theorem domInlineInv (stack : List (Option ObjId)) (cap : Nat)
    (frames : List FusedFrame) (pending : Option Fail)
    (hvalid : FusedBuilderValid sampleSingletons Mem.empty
      (domInlineState stack cap frames pending).base)
    (hord : (frames.map FusedFrame.start).Pairwise (· ≤ ·))
    (hcap : cap = 0 ∨ cap = fusedInlineNodes) :
    FusedDomInv sampleSingletons Mem.empty
      (domInlineState stack cap frames pending) := by
  refine ⟨Mem.empty_WF, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [domInlineState] using hord
  · intro hon
    simp [domInlineState] at hon
  · intro honF
    exact ⟨rfl, hcap⟩
  · refine ⟨?_, ?_⟩
    · simp [domInlineState]
    · intro kc hkc
      simp [domInlineState] at hkc
  · rfl
  · intro o
    have hb := hvalid.1.2 o
    have htr : (domInlineState stack cap frames pending).trackedOccurs o =
        (stack.filterMap id).occurs o := by
      rw [dom_tracked_eq_refs_root_cache]
      simp [domInlineState, FusedRefs.stackIds, rootOccurs_none, List.occurs]
    rw [htr]
    unfold FusedRefs.OwnedBound at hb
    simpa [domInlineState, FusedRefs.stackIds, rootOccurs_none, List.occurs]
      using hb
  · intro sp cp hsp
    simp [domInlineState] at hsp
  · intro sp q hsp
    simp [domInlineState] at hsp
  · intro cp q hcp
    simp [domInlineState] at hcp

@[reducible] private def domEmptyCap0State : FusedDomState :=
  domInlineState [] 0 [] none

@[reducible] private def domRootEmptyState (pending : Option Fail) : FusedDomState :=
  domInlineState [] fusedInlineNodes [] pending

@[reducible] private def domOneInlineState : FusedDomState :=
  domInlineState [some 3] fusedInlineNodes [] none

@[reducible] private def domFrameEmptyState : FusedDomState :=
  domInlineState [] fusedInlineNodes [domFrame] none

@[reducible] private def domFrameCap0State : FusedDomState :=
  domInlineState [] 0 [domFrame] none

@[reducible] private def domFrameFullState : FusedDomState :=
  domInlineState domFullNoneStack fusedInlineNodes [domFrame] none

@[reducible] private def domPendingRootState : FusedDomState :=
  domRootEmptyState (some Fail.badTape)

private theorem domEmptyCap0Inv :
    FusedDomInv sampleSingletons Mem.empty domEmptyCap0State := by
  apply domInlineInv
  · apply domInlineValid_of
    · exact dom_bound_empty
    · decide
    · decide
    · decide
    · intro f hf; cases hf
  · simp [List.Pairwise]
  · exact Or.inl rfl

private theorem domRootEmptyInv (pending : Option Fail) :
    FusedDomInv sampleSingletons Mem.empty (domRootEmptyState pending) := by
  apply domInlineInv
  · apply domInlineValid_of
    · exact dom_bound_empty
    · decide
    · decide
    · decide
    · intro f hf; cases hf
  · simp [List.Pairwise]
  · exact Or.inr rfl

private theorem domOneInv :
    FusedDomInv sampleSingletons Mem.empty domOneInlineState := by
  apply domInlineInv
  · apply domInlineValid_of
    · exact dom_bound_one
    · decide
    · decide
    · decide
    · intro f hf; cases hf
  · simp [List.Pairwise]
  · exact Or.inr rfl

private theorem domFrameEmptyInv :
    FusedDomInv sampleSingletons Mem.empty domFrameEmptyState := by
  apply domInlineInv
  · apply domInlineValid_of
    · exact dom_bound_empty
    · decide
    · decide
    · decide
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      simp [domFrame]
  · simp
  · exact Or.inr rfl

private theorem domFrameCap0Inv :
    FusedDomInv sampleSingletons Mem.empty domFrameCap0State := by
  apply domInlineInv
  · apply domInlineValid_of
    · exact dom_bound_empty
    · decide
    · decide
    · decide
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      simp [domFrame]
  · simp
  · exact Or.inl rfl

private theorem domFrameFullInv :
    FusedDomInv sampleSingletons Mem.empty domFrameFullState := by
  apply domInlineInv
  · apply domInlineValid_of
    · exact dom_bound_full
    · simp [domFrameFullState, domInlineState, domFullNoneStack, fusedInlineNodes]
    · decide
    · decide
    · intro f hf
      simp only [List.mem_singleton] at hf
      subst f
      simp [domFrame, domFrameFullState, domInlineState, domFullNoneStack,
        fusedInlineNodes]
  · simp
  · exact Or.inr rfl

private theorem domPendingRootInv :
    FusedDomInv sampleSingletons Mem.empty domPendingRootState :=
  domRootEmptyInv (some Fail.badTape)

private theorem domEnsureInlineDenotes :
    FusedEnsureDenotes m1Alloc Mem.empty domEmptyCap0State 1 =
      .ok (ensureInlineState domEmptyCap0State) Mem.empty := by
  unfold FusedEnsureDenotes
  simp [domEmptyCap0State, domInlineState, ensureInlineState, fusedInlineNodes]

@[reducible] private def domGrowPtr : Ptr :=
  (Mem.empty.alloc (256 * fusedStackElemSize) .zig).1

@[reducible] private def domGrowMem : Mem :=
  (Mem.empty.alloc (256 * fusedStackElemSize) .zig).2

@[reducible] private def domGrowState : FusedDomState :=
  ensureGrowState domOneInlineState 256 domGrowPtr

@[reducible] private def domGrowStateMem : Mem :=
  ensureFreeMem domOneInlineState
    (ensureCopyMem domOneInlineState domGrowPtr domGrowMem)

private theorem domGrowCap64 :
    fusedGrowCap 64 65 = some 256 := by decide

private theorem domGrowCap_eq :
    fusedGrowCap (fusedEnsureStartCap domOneInlineState) 65 = some 256 := by
  have hstart : fusedEnsureStartCap domOneInlineState = 64 := by
    simp [domOneInlineState, domInlineState, fusedEnsureStartCap, fusedInlineNodes]
  rw [hstart, domGrowCap64]

private theorem domGrowSlice_eq :
    sliceAlloc m1Alloc Mem.empty fusedStackElemSize 256 =
      .ok (some domGrowPtr) 256 domGrowMem := by
  unfold sliceAlloc
  rw [if_neg (by decide : (256 : Nat) ≠ 0)]
  rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨ maxUsize / fusedStackElemSize < 256))]
  simp [m1Alloc, domGrowPtr, domGrowMem]

private theorem domEnsureGrowDenotes :
    FusedEnsureDenotes m1Alloc Mem.empty domOneInlineState 65 =
      .ok domGrowState domGrowStateMem := by
  unfold FusedEnsureDenotes
  have hnotfit : ¬ (65 : Nat) ≤ domOneInlineState.base.stackCap := by
    simp [domOneInlineState, domInlineState, fusedInlineNodes]
  have hnotinline : ¬ (domOneInlineState.base.onHeap = false ∧
      (65 : Nat) ≤ fusedInlineNodes) := by
    simp [domOneInlineState, domInlineState, fusedInlineNodes]
  rw [if_neg hnotfit, if_neg hnotinline]
  dsimp only
  have hstart : fusedEnsureStartCap domOneInlineState = 64 := by
    simp [domOneInlineState, domInlineState, fusedEnsureStartCap, fusedInlineNodes]
  rw [hstart, domGrowCap64]
  dsimp only
  rw [domGrowSlice_eq]

private theorem domGrowStateFacts :
    FusedDomInv sampleSingletons domGrowStateMem domGrowState ∧
      domGrowStateMem.WF ∧
      domGrowState.base.refs.stack = [some 3] ∧
      domGrowState.base.stackCap = 256 ∧
      domGrowState.base.onHeap = true ∧
      domGrowState.stackPtr = some domGrowPtr ∧
      ∃ cell, domGrowStateMem.cells domGrowPtr.prov.id = some cell ∧
        cell.extent = 256 * fusedStackElemSize ∧ cell.owner = .zig ∧
        cell.refs = 0 ∧ cell.borrows = 0 := by
  have hgt : domOneInlineState.base.stackCap < 65 := by
    simp [domOneInlineState, domInlineState, fusedInlineNodes]
  have hnotinline : ¬ (domOneInlineState.base.onHeap = false ∧
      (65 : Nat) ≤ fusedInlineNodes) := by
    simp [domOneInlineState, domInlineState, fusedInlineNodes]
  obtain ⟨m2, m3, hcopyEq, hfreeEq, hwf3, hinv3, hbaseRefs, hbaseFrames,
    hbasePending, hbaseScratch, hbaseKeyCache, hbaseCacheEnabled, hcapSet,
    honSet, hptrSet, hnewCell, holdNe, holdDead, inlineOther⟩ :=
    ensure_grow_spec (S := sampleSingletons) (A := m1Alloc)
      m1Alloc_admissible domOneInv hgt hnotinline domGrowCap_eq domGrowSlice_eq
  have hm : domGrowStateMem = m3 := by
    simp [domGrowStateMem, hcopyEq, hfreeEq]
  have hstack : domGrowState.base.refs.stack = [some 3] := by
    have h1 := congrArg (fun r : FusedRefs => r.stack) hbaseRefs
    simpa [domGrowState, domOneInlineState, domInlineState] using h1
  refine ⟨by rw [hm]; exact hinv3, by rw [hm]; exact hwf3, hstack, ?_,
    ?_, ?_, ?_⟩
  · simpa [domGrowState] using hcapSet
  · simpa [domGrowState] using honSet
  · simpa [domGrowState] using hptrSet
  · obtain ⟨cell, hc, hgen, hown, hext, hrefs, hbor, hrd⟩ := hnewCell
    refine ⟨cell, by rw [hm]; exact hc, hext, hown, hrefs, hbor⟩

@[reducible] private def domGrow2Ptr : Ptr :=
  (domGrowStateMem.alloc (1024 * fusedStackElemSize) .zig).1

@[reducible] private def domGrow2Mem : Mem :=
  (domGrowStateMem.alloc (1024 * fusedStackElemSize) .zig).2

@[reducible] private def domGrow2State : FusedDomState :=
  ensureGrowState domGrowState 1024 domGrow2Ptr

@[reducible] private def domGrow2StateMem : Mem :=
  ensureFreeMem domGrowState
    (ensureCopyMem domGrowState domGrow2Ptr domGrow2Mem)

private theorem domGrow2Cap_eq :
    fusedGrowCap (fusedEnsureStartCap domGrowState) 257 = some 1024 := by
  have hstart : fusedEnsureStartCap domGrowState = 256 := by
    simp [domGrowState, ensureGrowState, fusedEnsureStartCap]
  rw [hstart]
  decide

private theorem domGrow2Cap256 :
    fusedGrowCap 256 257 = some 1024 := by decide

private theorem domGrow2Slice_eq :
    sliceAlloc m1Alloc domGrowStateMem fusedStackElemSize 1024 =
      .ok (some domGrow2Ptr) 1024 domGrow2Mem := by
  unfold sliceAlloc
  rw [if_neg (by decide : (1024 : Nat) ≠ 0)]
  rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨
    maxUsize / fusedStackElemSize < 1024))]
  simp [m1Alloc, domGrow2Ptr, domGrow2Mem]

private theorem domEnsureHeapGrowDenotes :
    FusedEnsureDenotes m1Alloc domGrowStateMem domGrowState 257 =
      .ok domGrow2State domGrow2StateMem := by
  unfold FusedEnsureDenotes
  have hnotfit : ¬ (257 : Nat) ≤ domGrowState.base.stackCap := by
    simp [domGrowState, ensureGrowState, fusedInlineNodes]
  have hnotinline : ¬ (domGrowState.base.onHeap = false ∧
      (257 : Nat) ≤ fusedInlineNodes) := by
    simp [domGrowState, ensureGrowState, fusedInlineNodes]
  rw [if_neg hnotfit, if_neg hnotinline]
  dsimp only
  have hstart : fusedEnsureStartCap domGrowState = 256 := by
    simp [domGrowState, ensureGrowState, fusedEnsureStartCap]
  rw [hstart, domGrow2Cap256]
  dsimp only
  rw [domGrow2Slice_eq]

private theorem domFrameFullEnsureFail :
    FusedEnsureDenotes domNoAlloc Mem.empty domFrameFullState 65 =
      .fail Mem.empty := by
  unfold FusedEnsureDenotes
  have hnotfit : ¬ (65 : Nat) ≤ domFrameFullState.base.stackCap := by
    simp [domFrameFullState, domInlineState, fusedInlineNodes]
  have hnotinline : ¬ (domFrameFullState.base.onHeap = false ∧
      (65 : Nat) ≤ fusedInlineNodes) := by
    simp [domFrameFullState, domInlineState, fusedInlineNodes]
  rw [if_neg hnotfit, if_neg hnotinline]
  dsimp only
  have hstart : fusedEnsureStartCap domFrameFullState = 64 := by
    simp [domFrameFullState, domInlineState, fusedEnsureStartCap, fusedInlineNodes]
  rw [hstart, domGrowCap64]
  dsimp only
  unfold sliceAlloc
  rw [if_neg (by decide : (256 : Nat) ≠ 0)]
  rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨
    maxUsize / fusedStackElemSize < 256))]
  simp [domNoAlloc]

private theorem domFrameFullEnsureFail' :
    FusedEnsureDenotes domNoAlloc Mem.empty domFrameFullState
        (domFrameFullState.base.refs.stack.length + 1) = .fail Mem.empty := by
  simpa [domFrameFullState, domInlineState, domFullNoneStack, fusedInlineNodes]
    using domFrameFullEnsureFail

private theorem domFrameFullTracked3 :
    domFrameFullState.trackedOccurs 3 = 0 := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
  simp [domFrameFullState, domInlineState, domFullNoneStack_filterMap,
    FusedRefs.stackIds, rootOccurs, List.occurs]

private theorem domRootEmptyTracked3 :
    (domRootEmptyState none).trackedOccurs 3 = 0 := by
  unfold FusedDomState.trackedOccurs FusedDomState.trackedIds
  simp [domRootEmptyState, domInlineState, FusedRefs.stackIds, rootOccurs,
    List.occurs]

theorem witness_Fused_ensure_inline :
    FusedEnsureDenotes m1Alloc Mem.empty domEmptyCap0State 1 =
        .ok (ensureInlineState domEmptyCap0State) Mem.empty ∧
      (ensureInlineState domEmptyCap0State).base.stackCap = fusedInlineNodes ∧
      (ensureInlineState domEmptyCap0State).base.onHeap = false ∧
      (ensureInlineState domEmptyCap0State).stackPtr = none ∧
      FusedDomInv sampleSingletons Mem.empty
        (ensureInlineState domEmptyCap0State) := by
  have h := Fused_ensure_contract (S := sampleSingletons) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF domEmptyCap0Inv 1
  rw [domEnsureInlineDenotes] at h
  exact ⟨domEnsureInlineDenotes, by simp [ensureInlineState, domEmptyCap0State,
    domInlineState, fusedInlineNodes], by simp [ensureInlineState],
    by simp [ensureInlineState], h.2.1⟩

theorem witness_Fused_ensure_grow :
    FusedEnsureDenotes m1Alloc Mem.empty domOneInlineState 65 =
        .ok domGrowState domGrowStateMem ∧
      domGrowState.base.stackCap = 256 ∧
      domGrowState.base.onHeap = true ∧
      domGrowState.base.refs.stack = [some 3] ∧
      FusedDomInv sampleSingletons domGrowStateMem domGrowState ∧
      ∃ cell, domGrowStateMem.cells domGrowPtr.prov.id = some cell ∧
        cell.extent = 256 * fusedStackElemSize ∧ cell.owner = .zig ∧
        cell.refs = 0 ∧ cell.borrows = 0 := by
  obtain ⟨hinv, hwf, hstack, hcap, hon, hptr, hcell⟩ := domGrowStateFacts
  exact ⟨domEnsureGrowDenotes, hcap, hon, hstack, hinv, hcell⟩

theorem witness_Fused_ensure_heap_grow_free :
    FusedEnsureDenotes m1Alloc domGrowStateMem domGrowState 257 =
        .ok domGrow2State domGrow2StateMem ∧
      domGrow2State.base.stackCap = 1024 ∧
      domGrow2State.base.onHeap = true ∧
      domGrow2State.base.refs = domGrowState.base.refs ∧
      domGrowState.base.refs.stack = [some 3] ∧
      domGrowStateMem.cells domGrowPtr.prov.id ≠ none ∧
      domGrow2StateMem.cells domGrowPtr.prov.id = none ∧
      (∃ cell, domGrow2StateMem.cells domGrow2Ptr.prov.id = some cell ∧
        cell.owner = .zig ∧ cell.extent = 1024 * fusedStackElemSize ∧
        cell.refs = 0 ∧ cell.borrows = 0) ∧
      FusedDomInv sampleSingletons domGrow2StateMem domGrow2State := by
  obtain ⟨hinvH, hwfH, hstackH, hcapH, honH, hptrH, hcellH⟩ := domGrowStateFacts
  have hgt : domGrowState.base.stackCap < 257 := by
    rw [hcapH]; decide
  have hnotinline : ¬ (domGrowState.base.onHeap = false ∧
      (257 : Nat) ≤ fusedInlineNodes) := by
    simp [honH, fusedInlineNodes]
  obtain ⟨m2, m3, hcopyEq, hfreeEq, hwf3, hinv3, hbaseRefs, hbaseFrames,
    hbasePending, hbaseScratch, hbaseKeyCache, hbaseCacheEnabled, hcapSet,
    honSet, hptrSet, hnewCell, holdNe, holdDead, inlineOther⟩ :=
    ensure_grow_spec (S := sampleSingletons) (A := m1Alloc)
      m1Alloc_admissible hinvH hgt hnotinline domGrow2Cap_eq domGrow2Slice_eq
  have hm : domGrow2StateMem = m3 := by
    simp [domGrow2StateMem, hcopyEq, hfreeEq]
  obtain ⟨cOld, hcOld, hextOld, hownOld, hrefsOld, hborOld⟩ := hcellH
  have holdPresent : domGrowStateMem.cells domGrowPtr.prov.id ≠ none := by
    rw [hcOld]; simp
  have holdAbsent : domGrow2StateMem.cells domGrowPtr.prov.id = none := by
    rw [hm]
    exact holdDead honH domGrowPtr hptrH
  have hcap2 : domGrow2State.base.stackCap = 1024 := by
    simpa [domGrow2State] using hcapSet
  have hon2 : domGrow2State.base.onHeap = true := by
    simpa [domGrow2State] using honSet
  have hrefs2 : domGrow2State.base.refs = domGrowState.base.refs := by
    simpa [domGrow2State] using hbaseRefs
  have hcell2 :
      ∃ cell, domGrow2StateMem.cells domGrow2Ptr.prov.id = some cell ∧
        cell.owner = .zig ∧ cell.extent = 1024 * fusedStackElemSize ∧
        cell.refs = 0 ∧ cell.borrows = 0 := by
    obtain ⟨cell, hc, hgen, hown, hext, hrefs, hbor, hrd⟩ := hnewCell
    refine ⟨cell, by rw [hm]; exact hc, hown, hext, hrefs, hbor⟩
  exact ⟨domEnsureHeapGrowDenotes, hcap2, hon2, hrefs2, hstackH,
    holdPresent, holdAbsent, hcell2, by rw [hm]; exact hinv3⟩

theorem witness_Fused_ensure_fail :
    FusedEnsureDenotes domNoAlloc Mem.empty domOneInlineState 65 =
        .fail Mem.empty ∧
      FusedDomInv sampleSingletons Mem.empty domOneInlineState := by
  have hnotfit : ¬ (65 : Nat) ≤ domOneInlineState.base.stackCap := by
    simp [domOneInlineState, domInlineState, fusedInlineNodes]
  have hnotinline : ¬ (domOneInlineState.base.onHeap = false ∧
      (65 : Nat) ≤ fusedInlineNodes) := by
    simp [domOneInlineState, domInlineState, fusedInlineNodes]
  have hstart : fusedEnsureStartCap domOneInlineState = 64 := by
    simp [domOneInlineState, domInlineState, fusedEnsureStartCap, fusedInlineNodes]
  have hden : FusedEnsureDenotes domNoAlloc Mem.empty domOneInlineState 65 =
      .fail Mem.empty := by
    unfold FusedEnsureDenotes
    rw [if_neg hnotfit, if_neg hnotinline]
    dsimp only
    rw [hstart, domGrowCap64]
    dsimp only
    unfold sliceAlloc
    rw [if_neg (by decide : (256 : Nat) ≠ 0)]
    rw [if_neg (by decide : ¬ (fusedStackElemSize = 0 ∨
      maxUsize / fusedStackElemSize < 256))]
    simp [domNoAlloc]
  have h := Fused_ensure_contract (S := sampleSingletons) (A := domNoAlloc)
    domNoAlloc_admissible Mem.empty_WF domOneInv 65
  rw [hden] at h
  exact ⟨hden, h.2⟩

theorem witness_Fused_reserve_inline :
    FusedReserveDenotes m1Alloc Mem.empty domEmptyCap0State 1 =
        .ok (ensureInlineState domEmptyCap0State) Mem.empty ∧
      (ensureInlineState domEmptyCap0State).base.stackCap = fusedInlineNodes ∧
      (ensureInlineState domEmptyCap0State).base.onHeap = false ∧
      (ensureInlineState domEmptyCap0State).stackPtr = none ∧
      FusedDomInv sampleSingletons Mem.empty
        (ensureInlineState domEmptyCap0State) := by
  have h := Fused_reserve_contract (S := sampleSingletons) (A := m1Alloc)
    m1Alloc_admissible Mem.empty_WF domEmptyCap0Inv 1
  have hden : FusedReserveDenotes m1Alloc Mem.empty domEmptyCap0State 1 =
      .ok (ensureInlineState domEmptyCap0State) Mem.empty := by
    unfold FusedReserveDenotes
    exact domEnsureInlineDenotes
  have hmain := h.2
  rw [hden] at hmain
  exact ⟨hden, by simp [ensureInlineState, domEmptyCap0State, domInlineState,
    fusedInlineNodes], by simp [ensureInlineState], by simp [ensureInlineState],
    hmain.2.1⟩

theorem witness_Fused_reserve_heap_grow :
    FusedReserveDenotes m1Alloc Mem.empty domOneInlineState 65 =
        .ok domGrowState domGrowStateMem ∧
      domGrowState.base.stackCap = 256 ∧
      domGrowState.base.onHeap = true ∧
      domGrowState.base.refs.stack = [some 3] ∧
      FusedDomInv sampleSingletons domGrowStateMem domGrowState := by
  obtain ⟨hinv, hwf, hstack, hcap, hon, hptr, hcell⟩ := domGrowStateFacts
  have hden : FusedReserveDenotes m1Alloc Mem.empty domOneInlineState 65 =
      .ok domGrowState domGrowStateMem := by
    unfold FusedReserveDenotes
    exact domEnsureGrowDenotes
  exact ⟨hden, hcap, hon, hstack, hinv⟩

theorem witness_Fused_push_root :
    FusedPushDenotes m1Alloc dictEnv Mem.empty (domRootEmptyState none) (some 3) =
        .ok ((domRootEmptyState none).setRoot (some 3)) Mem.empty ∧
      ((domRootEmptyState none).setRoot (some 3)).base.refs.root = some 3 ∧
      ((domRootEmptyState none).setRoot (some 3)).base.refs.stack =
        (domRootEmptyState none).base.refs.stack ∧
      ((domRootEmptyState none).setRoot (some 3)).base.refs.inv.owned.occurs 3 =
        (domRootEmptyState none).base.refs.inv.owned.occurs 3 := by
  have hst := domRootEmptyInv none
  have herr : ∀ o, (some 3 : Option ObjId) = some o →
      o ∉ (domRootEmptyState none).base.refs.inv.errRefs := by
    intro o ho; injection ho with h; subst o; exact dom_sample_not_err3
  have hslack : ∀ o, (some 3 : Option ObjId) = some o →
      (domRootEmptyState none).trackedOccurs o + 1 ≤
        (domRootEmptyState none).base.refs.inv.owned.occurs o := by
    intro o ho; injection ho with h; subst o
    rw [domRootEmptyTracked3]
    have howned : (domRootEmptyState none).base.refs.inv.owned.occurs 3 = 1 := by
      simpa [domRootEmptyState, domInlineState] using dom_sample_owned_occurs3
    omega
  have h := (Fused_push_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hst (some 3) herr hslack).1 rfl
  obtain ⟨hden, hinv, hmulti, hroot, hstack, hframes, hinvEq, hkey, hcptr⟩ := h
  exact ⟨hden, hroot, hstack, by rw [hinvEq]⟩

theorem witness_Fused_push_null_marks_frame :
    FusedPushDenotes m1Alloc dictEnv Mem.empty domFrameEmptyState none =
        .ok (domFrameEmptyState.pushStack none)
          (writeStackSlotMem domFrameEmptyState Mem.empty
            domFrameEmptyState.base.refs.stack.length) ∧
      (domFrameEmptyState.pushStack none).base.refs.stack = [none] ∧
      (domFrameEmptyState.pushStack none).base.frames =
        [{ domFrame with failed := true }] ∧
      (domFrameEmptyState.pushStack none).base.refs.inv.owned.occurs 3 =
        domFrameEmptyState.base.refs.inv.owned.occurs 3 ∧
      writeStackSlotMem domFrameEmptyState Mem.empty
        domFrameEmptyState.base.refs.stack.length = Mem.empty := by
  have hst := domFrameEmptyInv
  have hne : domFrameEmptyState.base.frames ≠ [] := by
    simp [domFrameEmptyState, domInlineState]
  have hlt : domFrameEmptyState.base.refs.stack.length <
      domFrameEmptyState.base.stackCap := by
    simp [domFrameEmptyState, domInlineState, fusedInlineNodes]
  have herr : ∀ o, (none : Option ObjId) = some o →
      o ∉ domFrameEmptyState.base.refs.inv.errRefs := by
    intro o ho; cases ho
  have hslack : ∀ o, (none : Option ObjId) = some o →
      domFrameEmptyState.trackedOccurs o + 1 ≤
        domFrameEmptyState.base.refs.inv.owned.occurs o := by
    intro o ho; cases ho
  have h := (Fused_push_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hst none herr hslack).2.1 hne hlt
  obtain ⟨hden, hwf, hinv, hstack, hinvEq, hroot, hframes, -⟩ := h
  refine ⟨hden, ?_, ?_, by rw [hinvEq], ?_⟩
  · rw [hstack]
    simp [domFrameEmptyState, domInlineState]
  · rw [hframes]
    simp [domFrameEmptyState, domInlineState, domFrame, pushFramesNe,
      markLastFailed]
  · simp [writeStackSlotMem, domFrameEmptyState, domInlineState]

theorem witness_Fused_push_grow_fail_decRef :
    (FusedPushDenotes domNoAlloc dictEnv Mem.empty domFrameFullState (some 3) =
        .error .noMemory
          { domFrameFullState with base := { domFrameFullState.base with
              refs := { domFrameFullState.base.refs with
                inv := domFrameFullState.base.refs.inv.releaseOne 3 } } }
          Mem.empty ∧
      ({ domFrameFullState with base := { domFrameFullState.base with
          refs := { domFrameFullState.base.refs with
            inv := domFrameFullState.base.refs.inv.releaseOne 3 } } }).base.refs.inv.owned.occurs 3 = 0 ∧
      Invocation.MultiSafe sampleSingletons
        ({ domFrameFullState with base := { domFrameFullState.base with
          refs := { domFrameFullState.base.refs with
            inv := domFrameFullState.base.refs.inv.releaseOne 3 } } }).base.refs.inv) ∧
    (FusedPushDenotes domNoAlloc dictEnv Mem.empty domFrameFullState none =
        .error .noMemory domFrameFullState Mem.empty ∧
      domFrameFullState.base.refs.inv.owned.occurs 3 = 1) := by
  have hst := domFrameFullInv
  have hne : domFrameFullState.base.frames ≠ [] := by
    simp [domFrameFullState, domInlineState]
  have heq : domFrameFullState.base.refs.stack.length =
      domFrameFullState.base.stackCap := by
    simp [domFrameFullState, domInlineState, domFullNoneStack, fusedInlineNodes]
  have herr : ∀ o, (some 3 : Option ObjId) = some o →
      o ∉ domFrameFullState.base.refs.inv.errRefs := by
    intro o ho; injection ho with h; subst o; exact dom_sample_not_err3
  have hslack : ∀ o, (some 3 : Option ObjId) = some o →
      domFrameFullState.trackedOccurs o + 1 ≤
        domFrameFullState.base.refs.inv.owned.occurs o := by
    intro o ho; injection ho with h; subst o
    have howned : domFrameFullState.base.refs.inv.owned.occurs 3 = 1 := by
      simpa [domFrameFullState, domInlineState] using dom_sample_owned_occurs3
    rw [domFrameFullTracked3, howned]
    decide
  obtain ⟨hmf, hnull, hsome⟩ :=
    push_equal_fail_out hst (some 3) herr hslack hne heq domFrameFullEnsureFail'
  obtain ⟨hpost, hden, hsafe, hinvErr, hoccEq, hoccNe⟩ := hsome 3 rfl
  have hocc0 : (domFrameFullState.base.refs.inv.releaseOne 3).owned.occurs 3 = 0 := by
    have h1 := hoccEq
    change (domFrameFullState.base.refs.inv.releaseOne 3).owned.occurs 3 =
      domFrameFullState.base.refs.inv.owned.occurs 3 - 1 at h1
    rw [h1]
    have howned : domFrameFullState.base.refs.inv.owned.occurs 3 = 1 := by
      simpa [domFrameFullState, domInlineState] using dom_sample_owned_occurs3
    omega
  have hdenNone : FusedPushDenotes domNoAlloc dictEnv Mem.empty
      domFrameFullState none =
      .error .noMemory domFrameFullState Mem.empty := by
    have hnotlt : ¬ domFrameFullState.base.refs.stack.length <
        domFrameFullState.base.stackCap := by omega
    unfold FusedPushDenotes
    rw [if_neg hne, if_neg hnotlt]
    dsimp only
    rw [domFrameFullEnsureFail']
  refine ⟨⟨?_, hocc0, hsafe⟩, ?_, ?_⟩
  · simpa [domFrameFullState] using hden
  · exact hdenNone
  · change sampleInvocation.owned.occurs 3 = 1
    exact dom_sample_owned_occurs3

theorem witness_Fused_pushCached_root :
    FusedPushCachedDenotes m1Alloc Mem.empty (domRootEmptyState none) 3 =
        .ok (retainRootState (domRootEmptyState none) 3) Mem.empty ∧
      (retainRootState (domRootEmptyState none) 3).base.refs.root = some 3 ∧
      (retainRootState (domRootEmptyState none) 3).base.refs.inv.owned.occurs 3 = 2 ∧
      (retainRootState (domRootEmptyState none) 3).base.refs.stack =
        (domRootEmptyState none).base.refs.stack := by
  have hst := domRootEmptyInv none
  have hlive : (domRootEmptyState none).base.refs.inv.heap.live 3 = true := by
    change sampleInvocation.heap.live 3 = true
    decide
  have h := (Fused_pushCached_contract (S := sampleSingletons) (A := m1Alloc)
    m1Alloc_admissible hst 3 hlive).1 rfl
  obtain ⟨hden, hinv, hmulti, hroot, hstack, hframes, hoccObj, hoccGen⟩ := h
  have hocc2 : (retainRootState (domRootEmptyState none) 3).base.refs.inv.owned.occurs 3 = 2 := by
    rw [hoccObj]
    have howned : (domRootEmptyState none).base.refs.inv.owned.occurs 3 = 1 := by
      simpa [domRootEmptyState, domInlineState] using dom_sample_owned_occurs3
    omega
  exact ⟨hden, hroot, hocc2, hstack⟩

theorem witness_Fused_pushCached_grow :
    FusedPushCachedDenotes m1Alloc Mem.empty domFrameCap0State 3 =
        .ok
          (retainPushStackState (ensureInlineState domFrameCap0State) 3)
          (writeStackSlotMem
            (retainPushStackState (ensureInlineState domFrameCap0State) 3)
            Mem.empty (ensureInlineState domFrameCap0State).base.refs.stack.length) ∧
      (retainPushStackState (ensureInlineState domFrameCap0State) 3).base.refs.stack =
        [some 3] ∧
      (retainPushStackState (ensureInlineState domFrameCap0State) 3).base.stackCap =
        fusedInlineNodes ∧
      (retainPushStackState (ensureInlineState domFrameCap0State) 3).base.refs.inv.owned.occurs 3 = 2 ∧
      FusedDomInv sampleSingletons
        (writeStackSlotMem
          (retainPushStackState (ensureInlineState domFrameCap0State) 3)
          Mem.empty (ensureInlineState domFrameCap0State).base.refs.stack.length)
        (retainPushStackState (ensureInlineState domFrameCap0State) 3) := by
  have hst := domFrameCap0Inv
  have hlive : domFrameCap0State.base.refs.inv.heap.live 3 = true := by
    change sampleInvocation.heap.live 3 = true; decide
  have hne : domFrameCap0State.base.frames ≠ [] := by
    simp [domFrameCap0State, domInlineState]
  have heq : domFrameCap0State.base.refs.stack.length =
      domFrameCap0State.base.stackCap := by
    simp [domFrameCap0State, domInlineState]
  have hEnsure : FusedEnsureDenotes m1Alloc Mem.empty domFrameCap0State 1 =
      .ok (ensureInlineState domFrameCap0State) Mem.empty := by
    unfold FusedEnsureDenotes
    simp [domFrameCap0State, domInlineState, ensureInlineState, fusedInlineNodes]
  have hok := (Fused_pushCached_contract (S := sampleSingletons) (A := m1Alloc)
    m1Alloc_admissible hst 3 hlive).2.2.1 hne heq |>.1
    (ensureInlineState domFrameCap0State) Mem.empty hEnsure
  obtain ⟨hden, hwf, hinv, hmulti, hstack, hinvEq, hframes, hoccObj,
    hoccGen, hcap, hon, hptr, hkey⟩ := hok
  have hOcc2 :
      (retainPushStackState (ensureInlineState domFrameCap0State) 3).base.refs.inv.owned.occurs 3 = 2 := by
    rw [hoccObj]
    have howned : domFrameCap0State.base.refs.inv.owned.occurs 3 = 1 := by
      simpa [domFrameCap0State, domInlineState] using dom_sample_owned_occurs3
    omega
  have hStack :
      (retainPushStackState (ensureInlineState domFrameCap0State) 3).base.refs.stack =
        [some 3] := by
    rw [hstack]
    simp [domFrameCap0State, domInlineState]
  have hCap :
      (retainPushStackState (ensureInlineState domFrameCap0State) 3).base.stackCap =
        fusedInlineNodes := by
    rw [hcap]
    simp [ensureInlineState, domFrameCap0State, domInlineState, fusedInlineNodes]
  exact ⟨hden, hStack, hCap, hOcc2, hinv⟩

theorem witness_Fused_pushCached_fail_no_retain :
    FusedPushCachedDenotes domNoAlloc Mem.empty domFrameFullState 3 =
        .error .noMemory domFrameFullState Mem.empty ∧
      FusedDomInv sampleSingletons Mem.empty domFrameFullState ∧
      domFrameFullState.base.refs.inv.owned.occurs 3 = 1 := by
  have hst := domFrameFullInv
  have hne : domFrameFullState.base.frames ≠ [] := by
    simp [domFrameFullState, domInlineState]
  have heq : domFrameFullState.base.refs.stack.length =
      domFrameFullState.base.stackCap := by
    simp [domFrameFullState, domInlineState, domFullNoneStack, fusedInlineNodes]
  obtain ⟨hmf, hden, hinv, hmulti, hocc⟩ :=
    retain_equal_fail_out (S := sampleSingletons) (A := domNoAlloc) hst 3 hne heq
      domFrameFullEnsureFail'
  have howned : domFrameFullState.base.refs.inv.owned.occurs 3 = 1 := by
    simpa [domFrameFullState, domInlineState] using dom_sample_owned_occurs3
  exact ⟨hden, hinv, howned⟩

theorem witness_Fused_pushBuilt_ok_root :
    FusedPushBuiltDenotes m1Alloc dictEnv Mem.empty
        (domRootEmptyState none) (.ok 3) =
        .ok ((domRootEmptyState none).setRoot (some 3)) Mem.empty ∧
      ((domRootEmptyState none).setRoot (some 3)).base.refs.root = some 3 ∧
      ((domRootEmptyState none).setRoot (some 3)).base.pending = none ∧
      ((domRootEmptyState none).setRoot (some 3)).base.refs.inv.owned.occurs 3 =
        (domRootEmptyState none).base.refs.inv.owned.occurs 3 := by
  have hst := domRootEmptyInv none
  have herr : ∀ o, (.ok 3 : Except Fail ObjId) = .ok o →
      o ∉ (domRootEmptyState none).base.refs.inv.errRefs := by
    intro o ho; injection ho with h; subst o; exact dom_sample_not_err3
  have hslack : ∀ o, (.ok 3 : Except Fail ObjId) = .ok o →
      (domRootEmptyState none).trackedOccurs o + 1 ≤
        (domRootEmptyState none).base.refs.inv.owned.occurs o := by
    intro o ho; injection ho with h; subst o
    rw [domRootEmptyTracked3]
    have howned : (domRootEmptyState none).base.refs.inv.owned.occurs 3 = 1 := by
      simpa [domRootEmptyState, domInlineState] using dom_sample_owned_occurs3
    omega
  have h := (Fused_pushBuilt_contract (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hst (.ok 3) herr hslack).1 3 rfl
  obtain ⟨hden, hokPush, herrPush⟩ := h
  have hpush : FusedPushDenotes m1Alloc dictEnv Mem.empty
      (domRootEmptyState none) (some 3) =
      .ok ((domRootEmptyState none).setRoot (some 3)) Mem.empty := by
    simp [FusedPushDenotes, domRootEmptyState, domInlineState]
  have hdenBuilt : FusedPushBuiltDenotes m1Alloc dictEnv Mem.empty
      (domRootEmptyState none) (.ok 3) =
      .ok ((domRootEmptyState none).setRoot (some 3)) Mem.empty := by
    rw [hden, hpush]
  have hroot : ((domRootEmptyState none).setRoot (some 3)).base.refs.root =
      some 3 := by simp [FusedDomState.setRoot]
  have hpend : ((domRootEmptyState none).setRoot (some 3)).base.pending = none := by
    simp [FusedDomState.setRoot, domRootEmptyState, domInlineState]
  have hown : ((domRootEmptyState none).setRoot (some 3)).base.refs.inv.owned.occurs 3 =
      (domRootEmptyState none).base.refs.inv.owned.occurs 3 := by
    simp [FusedDomState.setRoot]
  exact ⟨hdenBuilt, hroot, hpend, hown⟩

theorem witness_Fused_pushBuilt_error_records_pending :
    FusedPushBuiltDenotes m1Alloc dictEnv Mem.empty
        (domRootEmptyState none) (.error Fail.pyError) =
        .ok
          (({ domRootEmptyState none with
            base := FusedNoteState (domRootEmptyState none).base Fail.pyError }).setRoot none)
          Mem.empty ∧
      (({ domRootEmptyState none with
        base := FusedNoteState (domRootEmptyState none).base Fail.pyError }).setRoot none).base.pending =
        some Fail.pyError ∧
      (({ domRootEmptyState none with
        base := FusedNoteState (domRootEmptyState none).base Fail.pyError }).setRoot none).base.refs.root =
        none ∧
      (({ domRootEmptyState none with
        base := FusedNoteState (domRootEmptyState none).base Fail.pyError }).setRoot none).base.refs.inv.owned.occurs 3 =
        (domRootEmptyState none).base.refs.inv.owned.occurs 3 := by
  let stN : FusedDomState :=
    { domRootEmptyState none with
      base := FusedNoteState (domRootEmptyState none).base Fail.pyError }
  have hden : FusedPushBuiltDenotes m1Alloc dictEnv Mem.empty
      (domRootEmptyState none) (.error Fail.pyError) =
      .ok (stN.setRoot none) Mem.empty := by
    simp [FusedPushBuiltDenotes, FusedPushDenotes, stN, FusedNoteState,
      domRootEmptyState, domInlineState]
  refine ⟨hden, ?_, ?_, ?_⟩
  · simp [stN, FusedDomState.setRoot, FusedNoteState, domRootEmptyState, domInlineState]
  · simp [stN, FusedDomState.setRoot]
  · have hL : (stN.setRoot none).base.refs.inv = sampleInvocation := by
      simp [stN, FusedDomState.setRoot, FusedNoteState, domRootEmptyState,
        domInlineState]
    have hR : (domRootEmptyState none).base.refs.inv = sampleInvocation := by
      simp [domRootEmptyState, domInlineState]
    rw [hL, hR]

theorem witness_Fused_pushBuilt_first_pending_wins :
    FusedPushBuiltDenotes m1Alloc dictEnv Mem.empty
        domPendingRootState (.error Fail.pyError) =
        .ok (domPendingRootState.setRoot none) Mem.empty ∧
      (domPendingRootState.setRoot none).base.pending = some Fail.badTape ∧
      (domPendingRootState.setRoot none).base.refs.root = none ∧
      (domPendingRootState.setRoot none).base.refs.inv.owned.occurs 3 =
        domPendingRootState.base.refs.inv.owned.occurs 3 := by
  have hden : FusedPushBuiltDenotes m1Alloc dictEnv Mem.empty
      domPendingRootState (.error Fail.pyError) =
      .ok (domPendingRootState.setRoot none) Mem.empty := by
    simp [FusedPushBuiltDenotes, FusedPushDenotes, FusedNoteState,
      domPendingRootState, domRootEmptyState, domInlineState]
  refine ⟨hden, ?_, ?_, ?_⟩
  · simp [FusedDomState.setRoot, domPendingRootState, domRootEmptyState,
      domInlineState]
  · simp [FusedDomState.setRoot]
  · have hL : (domPendingRootState.setRoot none).base.refs.inv = sampleInvocation := by
      simp [domPendingRootState, domRootEmptyState, domInlineState,
        FusedDomState.setRoot]
    have hR : domPendingRootState.base.refs.inv = sampleInvocation := by
      simp [domPendingRootState, domRootEmptyState, domInlineState]
    rw [hL, hR]

/-! ## Axiom census -/

#print axioms fusedStackElemSize
#print axioms FusedDomState
#print axioms FusedDomState.trackedIds
#print axioms FusedDomState.trackedOccurs
#print axioms FusedDomStackCell
#print axioms FusedDomCacheCell
#print axioms FusedDomInv
#print axioms fusedGrowCap
#print axioms FusedEnsureDenotes
#print axioms FusedEnsureResult
#print axioms Fused_ensure_contract
#print axioms FusedReserveDenotes
#print axioms Fused_reserve_contract
#print axioms FusedPushResult
#print axioms FusedPushDenotes
#print axioms Fused_push_contract
#print axioms FusedPushCachedDenotes
#print axioms Fused_pushCached_contract
#print axioms FusedPushBuiltDenotes
#print axioms Fused_pushBuilt_contract
#print axioms domNoAlloc
#print axioms domNoAlloc_admissible
#print axioms witness_Fused_ensure_inline
#print axioms witness_Fused_ensure_grow
#print axioms witness_Fused_ensure_heap_grow_free
#print axioms witness_Fused_ensure_fail
#print axioms witness_Fused_reserve_inline
#print axioms witness_Fused_reserve_heap_grow
#print axioms witness_Fused_push_root
#print axioms witness_Fused_push_null_marks_frame
#print axioms witness_Fused_push_grow_fail_decRef
#print axioms witness_Fused_pushCached_root
#print axioms witness_Fused_pushCached_grow
#print axioms witness_Fused_pushCached_fail_no_retain
#print axioms witness_Fused_pushBuilt_ok_root
#print axioms witness_Fused_pushBuilt_error_records_pending
#print axioms witness_Fused_pushBuilt_first_pending_wins
#print axioms fusedDomSourceSliceTexts_length
#print axioms fusedDomHelperSourceSliceTexts_length
#print axioms markLastFailed_length
#print axioms markLastFailed_starts

end Zjson.MemoryBridge
