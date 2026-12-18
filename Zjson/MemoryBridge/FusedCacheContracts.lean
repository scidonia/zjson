/-
Source-level contracts for the fused builder's key-cache methods:

* `keyHash` (`python/src/zigolean_dom.zig` lines 1501-1509),
* `Fused.findKey` (lines 1573-1595),
* `Fused.rememberKey` (lines 1600-1609), and
* `Fused.keyCache` (lines 1611-1621).

The module pins the exact source slices at elaboration time and models the
open-addressed cache over `KeyCacheState`.  `Fused.findKey` returns the first
matching entry, resets the miss streak on a hit, and records a miss on an empty
slot when the table is at its load bound; `Fused.rememberKey` obtains a cache
through `Fused.keyCache`, writes the first empty slot, increments `used` and
retains the object; `Fused.keyCache` returns an existing cache or allocates one
empty cache through the local allocator contract.  The `KeyCache` aggregate
layout is closed by `KeyCacheSourceContracts` and `KeyCacheClosure`.
-/
import Zjson.MemoryBridge.FusedControlContracts
import Zjson.MemoryBridge.LocalAlloc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source slices -/

def keyCacheMaxKey : Nat := 512
def keyCacheDisableAfter : Nat := 256

def fusedCacheSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("key_cache_max_key", "python/src/zigolean_dom.zig", 1463, 1463,
      "pub const key_cache_max_key = 512;")
  , ("key_cache_disable_after", "python/src/zigolean_dom.zig", 1480, 1480,
      "const key_cache_disable_after: u32 = 256;")
  , ("keyHash", "python/src/zigolean_dom.zig", 1501, 1509,
      "inline fn keyHash(p: [*]const u8, len: usize) usize {\n    var h: usize = 0xcbf29ce484222325;\n    var i: usize = 0;\n    while (i < len) : (i += 1) {\n        h ^= p[i];\n        h *%= 0x100000001b3;\n    }\n    return h;\n}")
  , ("Fused.findKey", "python/src/zigolean_dom.zig", 1573, 1595,
      "    pub fn findKey(self: *Fused, p: [*]const u8, len: usize) ?*PyObject {\n        if (!self.cache_enabled or len > key_cache_max_key) return null;\n        const cache = self.key_cache orelse return null;\n        if (cache.disabled) return null;\n        const want: u32 = @intCast(len);\n        var slot = keyHash(p, len) & (key_cache_slots - 1);\n        var probes: usize = 0;\n        while (probes < key_cache_slots) : (probes += 1) {\n            const entry = cache.slots[slot] orelse {\n                if (cache.used >= key_cache_max_load) {\n                    cache.miss_streak += 1;\n                    if (cache.miss_streak >= key_cache_disable_after) cache.disabled = true;\n                }\n                return null;\n            };\n            if (entry.len == want and std.mem.eql(u8, entry.ptr[0..len], p[0..len])) {\n                cache.miss_streak = 0;\n                return entry.obj;\n            }\n            slot = (slot + 1) & (key_cache_slots - 1);\n        }\n        return null;\n    }")
  , ("Fused.rememberKey", "python/src/zigolean_dom.zig", 1600, 1609,
      "    pub fn rememberKey(self: *Fused, p: [*]const u8, len: usize, obj: *PyObject) void {\n        if (!self.cache_enabled or len > key_cache_max_key) return;\n        const cache = self.keyCache() orelse return;\n        if (cache.disabled or cache.used >= key_cache_max_load) return;\n        var slot = keyHash(p, len) & (key_cache_slots - 1);\n        while (cache.slots[slot] != null) slot = (slot + 1) & (key_cache_slots - 1);\n        cache.slots[slot] = .{ .ptr = p, .len = @intCast(len), .obj = obj };\n        cache.used += 1;\n        retainCached(obj);\n    }")
  , ("Fused.keyCache", "python/src/zigolean_dom.zig", 1611, 1621,
      "    fn keyCache(self: *Fused) ?*KeyCache {\n        if (self.key_cache) |cache| return cache;\n        const pieces = allocSlice(KeyCache, 1) catch return null;\n        const cache = &pieces[0];\n        @memset(cache.slots[0..], null);\n        cache.used = 0;\n        cache.miss_streak = 0;\n        cache.disabled = false;\n        self.key_cache = cache;\n        return cache;\n    }")
  ]

private def cacheJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ cacheJoinLines xs

private def cacheSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (cacheJoinLines seg) else none

#eval do
  for entry in fusedCacheSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match cacheSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Fused cache source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Fused cache source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Fused cache source slice texts: {fusedCacheSourceSliceTexts.length} rows, all exact inclusive line texts match"

/-! ## Key entry and hash model -/

/-- A key entry matches the requested byte span when its recorded length and
stored bytes equal the requested length and byte prefix. -/
def KeyEntry.matchesB (e : KeyEntry) (bytes : List UInt8) (len : Nat) : Bool :=
  decide (e.len = len) && decide (e.bytes.take len = bytes.take len)

/-- The source `keyHash` FNV-1a fold over the first `len` bytes, reducing to
the 64-bit `usize` at every multiply. -/
def keyHashBytes (bytes : List UInt8) (len : Nat) : Nat :=
  (bytes.take len).foldl
    (fun h b => ((h ^^^ b.toNat) * 0x100000001b3) % 2 ^ 64)
    0xcbf29ce484222325

/-- The masked cache slot selected by `keyHash(p, len) & (key_cache_slots - 1)`. -/
def keyHashSlot (bytes : List UInt8) (len : Nat) : Nat :=
  keyHashBytes bytes len &&& (keyCacheSlots - 1)

theorem keyHashSlot_eq_mod (bytes : List UInt8) (len : Nat) :
    keyHashSlot bytes len = keyHashBytes bytes len % keyCacheSlots := by
  unfold keyHashSlot
  have hpow : keyCacheSlots = 2 ^ 9 := by decide
  have hsub : keyCacheSlots - 1 = 2 ^ 9 - 1 := by decide
  rw [hsub, Nat.and_two_pow_sub_one_eq_mod, hpow]

theorem keyHashSlot_lt (bytes : List UInt8) (len : Nat) :
    keyHashSlot bytes len < keyCacheSlots := by
  rw [keyHashSlot_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- The empty cache state produced by `Fused.keyCache` after `@memset`. -/
def emptyKeyCacheState : KeyCacheState :=
  { slots := List.replicate keyCacheSlots none
    used := 0
    missStreak := 0
    disabled := false }

private theorem cacheReplicateLength {α : Type} (n : Nat) (a : α) :
    (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem cacheReplicateNoneFilterMap (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem cacheReplicateNoneObjFilterMap (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap
      (fun s => Option.map KeyEntry.obj s) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem emptyKeyCacheState_inv (inv : Invocation) :
    KeyCacheState.Inv inv emptyKeyCacheState := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact cacheReplicateLength keyCacheSlots none
  · show (0 : Nat) ≤ keyCacheMaxLoad
    decide
  · show (0 : Nat) ≤ (List.replicate keyCacheSlots
      (none : Option KeyEntry)).length
    rw [cacheReplicateLength]
    exact Nat.zero_le _
  · show (0 : Nat) = emptyKeyCacheState.occupied
    unfold KeyCacheState.occupied emptyKeyCacheState
    change 0 = ((List.replicate keyCacheSlots (none : Option KeyEntry)).filterMap id).length
    rw [cacheReplicateNoneFilterMap]
    rfl
  · unfold KeyCacheState.OwnedBound KeyCacheState.ids emptyKeyCacheState
    rw [cacheReplicateNoneObjFilterMap]
    intro o
    change ([] : List ObjId).occurs o ≤ inv.owned.occurs o
    change 0 ≤ inv.owned.occurs o
    omega

/-! ## `Fused.findKey` -/

/-- The source pointer-indexed optional slot read, total at out-of-range
indices as the empty slot. -/
def cacheSlot (slots : List (Option KeyEntry)) (slot : Nat) : Option KeyEntry :=
  match slots[slot]? with
  | none => none
  | some e => e

theorem cacheSlot_eq_getD (slots : List (Option KeyEntry)) (slot : Nat) :
    cacheSlot slots slot = slots.getD slot none := by
  unfold cacheSlot
  rw [List.getD_eq_getElem?_getD]
  cases slots[slot]? <;> rfl

/-- One occupied miss update: increment `miss_streak` at the load bound and
disable when the miss cutoff is reached. -/
def recordCacheMiss (kc : KeyCacheState) : KeyCacheState :=
  let kc1 := { kc with missStreak := kc.missStreak + 1 }
  if keyCacheDisableAfter ≤ kc1.missStreak then
    { kc1 with disabled := true }
  else kc1

/-- The bounded linear-probe loop of `Fused.findKey`.  `fuel` is the remaining
number of probes in the source `while (probes < key_cache_slots)` loop. -/
def keyCacheLookupAux (bytes : List UInt8) (len : Nat) (kc : KeyCacheState)
    (slot fuel : Nat) : Option ObjId × KeyCacheState :=
  match fuel with
  | 0 => (none, kc)
  | fuel + 1 =>
      match cacheSlot kc.slots slot with
      | none =>
          if keyCacheMaxLoad ≤ kc.used then
            (none, recordCacheMiss kc)
          else (none, kc)
      | some e =>
          if e.matchesB bytes len then
            (some e.obj, { kc with missStreak := 0 })
          else
            keyCacheLookupAux bytes len kc
              ((slot + 1) % keyCacheSlots) fuel

/-- Install a cache state in the receiver's `key_cache` field. -/
def FusedSetKeyCache (st : FusedBuilderState) (kc : KeyCacheState) : FusedBuilderState :=
  { st with keyCache := some kc }

/-- Source `Fused.findKey`: eligibility gates, an existing disabled-cache
gate, then the bounded probe loop from the masked FNV slot. -/
def FusedFindKeyDenotes (st : FusedBuilderState) (bytes : List UInt8) (len : Nat) :
    Option ObjId × FusedBuilderState :=
  if ¬ st.cacheEnabled ∨ keyCacheMaxKey < len then
    (none, st)
  else
    match st.keyCache with
    | none => (none, st)
    | some kc =>
        if kc.disabled then (none, st)
        else
          let out := keyCacheLookupAux bytes len kc (keyHashSlot bytes len)
            keyCacheSlots
          (out.1, FusedSetKeyCache st out.2)

private theorem keyCacheLookupAux_slots_used (bytes : List UInt8) (len : Nat)
    (kc : KeyCacheState) (slot fuel : Nat) :
    let out := keyCacheLookupAux bytes len kc slot fuel
    out.2.slots = kc.slots ∧ out.2.used = kc.used := by
  induction fuel generalizing slot with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      unfold keyCacheLookupAux
      generalize hget : cacheSlot kc.slots slot = c
      cases c with
      | none =>
          by_cases hload : keyCacheMaxLoad ≤ kc.used
          · by_cases hd : keyCacheDisableAfter ≤ kc.missStreak + 1
            · simp [recordCacheMiss, hload, hd]
            · simp [recordCacheMiss, hload, hd]
          · simp [hload]
      | some e =>
          by_cases hmatch : e.matchesB bytes len = true
          · simp [hmatch]
          · simp only [hmatch, ite_false]
            exact ih ((slot + 1) % keyCacheSlots)

private theorem keyEntry_mem_of_cacheSlot_some {slots : List (Option KeyEntry)}
    {slot : Nat} {e : KeyEntry} (h : cacheSlot slots slot = some e) :
    slot < slots.length ∧ some e ∈ slots := by
  cases hget : slots[slot]? with
  | none =>
      have hcs : cacheSlot slots slot = none := by simp [cacheSlot, hget]
      rw [hcs] at h
      simp at h
  | some o =>
      cases o with
      | none =>
          have hcs : cacheSlot slots slot = none := by simp [cacheSlot, hget]
          rw [hcs] at h
          simp at h
      | some e' =>
          have hcs : cacheSlot slots slot = some e' := by simp [cacheSlot, hget]
          rw [hcs] at h
          have heq : e' = e := by
            have hh : some e' = some e := h
            exact Option.some.inj hh
          subst e'
          have hlt : slot < slots.length := by
            by_cases hlt : slot < slots.length
            · exact hlt
            · have hge : slots.length ≤ slot := Nat.le_of_not_gt hlt
              rw [List.getElem?_eq_none hge] at hget
              cases hget
          refine ⟨hlt, ?_⟩
          have hentry : slots[slot]? = some (some e) := hget
          rw [List.getElem?_eq_getElem hlt] at hentry
          have hval : slots[slot] = some e := Option.some.inj hentry
          exact List.mem_iff_getElem.mpr ⟨slot, hlt, hval⟩

private theorem keyCacheLookupAux_some_mem (bytes : List UInt8) (len : Nat)
    (kc : KeyCacheState) (slot fuel : Nat) {o : ObjId}
    (h : (keyCacheLookupAux bytes len kc slot fuel).1 = some o) :
    ∃ e : KeyEntry, some e ∈ kc.slots ∧ e.matchesB bytes len = true ∧
      e.obj = o ∧
      (keyCacheLookupAux bytes len kc slot fuel).2.missStreak = 0 := by
  induction fuel generalizing slot with
  | zero => simp [keyCacheLookupAux] at h
  | succ fuel ih =>
      simp only [keyCacheLookupAux] at h
      generalize hget : cacheSlot kc.slots slot = c at h
      cases c with
      | none =>
          by_cases hload : keyCacheMaxLoad ≤ kc.used
          · simp [hload] at h
          · simp [hload] at h
      | some e =>
          by_cases hmatch : e.matchesB bytes len = true
          · simp only [hmatch, ite_true] at h
            have heo : e.obj = o := Option.some.inj h
            have hmem := (keyEntry_mem_of_cacheSlot_some hget).2
            refine ⟨e, hmem, hmatch, heo, ?_⟩
            simp only [keyCacheLookupAux, hget, hmatch, ite_true]
          · simp only [hmatch, ite_false] at h
            have ih' := ih ((slot + 1) % keyCacheSlots) h
            rcases ih' with ⟨e', hmem', hmatch', heo', hmiss'⟩
            refine ⟨e', hmem', hmatch', heo', ?_⟩
            simpa [keyCacheLookupAux, hget, hmatch] using hmiss'

private theorem keyCacheLookupAux_inv {inv : Invocation} {kc : KeyCacheState}
    (hInv : KeyCacheState.Inv inv kc) (bytes : List UInt8) (len : Nat)
    (slot fuel : Nat) :
    KeyCacheState.Inv inv (keyCacheLookupAux bytes len kc slot fuel).2 := by
  obtain ⟨hslots, hused⟩ :=
    keyCacheLookupAux_slots_used bytes len kc slot fuel
  rcases hInv with ⟨hlen, hle, hlelen, hocc, hbound⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hslots]; exact hlen
  · rw [hused]; exact hle
  · rw [hused, hslots]; exact hlelen
  · rw [hused]
    unfold KeyCacheState.occupied at *
    rw [hslots]
    exact hocc
  · unfold KeyCacheState.OwnedBound at *
    intro o
    have hids : (keyCacheLookupAux bytes len kc slot fuel).2.ids = kc.ids := by
      unfold KeyCacheState.ids
      rw [hslots]
    rw [hids]
    exact hbound o

theorem Fused_findKey_contract {S : Singletons} {m : Mem}
    {st : FusedBuilderState} (hst : FusedBuilderValid S m st)
    (bytes : List UInt8) (len : Nat) :
    let out := FusedFindKeyDenotes st bytes len
    let st' := out.2
    FusedBuilderValid S m st' ∧
    st'.refs = st.refs ∧ st'.stackCap = st.stackCap ∧
    st'.onHeap = st.onHeap ∧ st'.frames = st.frames ∧
    st'.pending = st.pending ∧ st'.scratch = st.scratch ∧
    st'.cacheEnabled = st.cacheEnabled ∧
    (¬ st.cacheEnabled ∨ keyCacheMaxKey < len → out = (none, st)) ∧
    (st.keyCache = none → out = (none, st)) ∧
    (∀ kc, st.keyCache = some kc → kc.disabled = true →
      out = (none, st)) ∧
    (∀ kc, st.keyCache = some kc → st.cacheEnabled = true →
      len ≤ keyCacheMaxKey → kc.disabled = false →
      let lk := keyCacheLookupAux bytes len kc (keyHashSlot bytes len)
        keyCacheSlots
      out.1 = lk.1 ∧
      out.2 = FusedSetKeyCache st lk.2 ∧
      (∀ o, lk.1 = some o →
        ∃ e : KeyEntry, some e ∈ kc.slots ∧
          e.matchesB bytes len = true ∧ e.obj = o) ∧
      (∀ o, lk.1 = some o → lk.2.missStreak = 0)) ∧
    (∀ kc, st.keyCache = some kc →
      KeyCacheState.Inv st.refs.inv kc →
        KeyCacheState.Inv st.refs.inv
          (keyCacheLookupAux bytes len kc (keyHashSlot bytes len)
            keyCacheSlots).2) := by
  let out := FusedFindKeyDenotes st bytes len
  let st' := out.2
  rcases hst with ⟨hrefs, hstack, hmax, hframe, hstart, hscratch, hkc⟩
  have hshape : st' = st ∨
      ∃ kc : KeyCacheState,
        st' = FusedSetKeyCache st kc ∧
          KeyCacheState.Inv st.refs.inv kc := by
    dsimp only [out, st']
    unfold FusedFindKeyDenotes
    by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
    · rw [if_pos hgate]
      exact Or.inl rfl
    · rw [if_neg hgate]
      cases hsome : st.keyCache with
      | none => exact Or.inl rfl
      | some kc =>
          by_cases hdis : kc.disabled = true
          · simp [hdis]
          · have hdisF : kc.disabled = false := by
              cases h : kc.disabled <;> simp_all
            simp only [hdisF, Bool.false_eq_true, ite_false]
            let lk := keyCacheLookupAux bytes len kc (keyHashSlot bytes len)
              keyCacheSlots
            refine Or.inr ⟨lk.2, ?_, ?_⟩
            · simp [FusedSetKeyCache, lk]
            · exact keyCacheLookupAux_inv (hkc kc hsome) bytes len
                (keyHashSlot bytes len) keyCacheSlots
  have hfields : st'.refs = st.refs ∧ st'.stackCap = st.stackCap ∧
      st'.onHeap = st.onHeap ∧ st'.frames = st.frames ∧
      st'.pending = st.pending ∧ st'.scratch = st.scratch ∧
      st'.cacheEnabled = st.cacheEnabled := by
    rcases hshape with h | ⟨kc, h, _⟩
    · rw [h]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [h]
      simp [FusedSetKeyCache]
  have hvalid : FusedBuilderValid S m st' := by
    rcases hshape with h | ⟨kc, h, hkcInv⟩
    · rw [h]
      exact ⟨hrefs, hstack, hmax, hframe, hstart, hscratch, hkc⟩
    · rw [h]
      refine ⟨hrefs, hstack, hmax, hframe, hstart, hscratch, ?_⟩
      intro kc' hsome
      change some kc = some kc' at hsome
      injection hsome with hkcEq
      subst hkcEq
      exact hkcInv
  refine ⟨hvalid, hfields.1, hfields.2.1, hfields.2.2.1,
    hfields.2.2.2.1, hfields.2.2.2.2.1, hfields.2.2.2.2.2.1,
    hfields.2.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro hgate
    unfold FusedFindKeyDenotes
    rw [if_pos hgate]
  · intro hnone
    unfold FusedFindKeyDenotes
    by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
    · rw [if_pos hgate]
    · rw [if_neg hgate]
      simp [hnone]
  · intro kc hsome hdis
    unfold FusedFindKeyDenotes
    by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
    · rw [if_pos hgate]
    · rw [if_neg hgate]
      simp only [hsome]
      rw [if_pos hdis]
  · intro kc hsome henabled hlen hdis
    have hgate : ¬ (¬ st.cacheEnabled ∨ keyCacheMaxKey < len) := by
      intro h
      rcases h with h | h
      · exact h henabled
      · omega
    have hdis' : ¬ (kc.disabled = true) := by simp [hdis]
    unfold FusedFindKeyDenotes
    rw [if_neg hgate]
    simp only [hsome]
    rw [if_neg hdis']
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro o ho
      obtain ⟨e, hmem, hmatch, heo, _⟩ :=
        keyCacheLookupAux_some_mem bytes len kc
          (keyHashSlot bytes len) keyCacheSlots ho
      exact ⟨e, hmem, hmatch, heo⟩
    · intro o ho
      obtain ⟨_, _, _, _, hmiss⟩ :=
        keyCacheLookupAux_some_mem bytes len kc
          (keyHashSlot bytes len) keyCacheSlots ho
      exact hmiss
  · intro kc hsome hInv
    exact keyCacheLookupAux_inv hInv bytes len (keyHashSlot bytes len)
      keyCacheSlots

/-! ## `Fused.keyCache` -/

/-- A successful `sliceAlloc` names the allocator call it made. -/
private theorem sliceAlloc_ok_some_alloc {A : AllocOp} {m m' : Mem}
    {elemSize len : Nat} {p : Ptr}
    (h : sliceAlloc A m elemSize len = .ok (some p) len m') :
    A.alloc m (len * elemSize) = some (p, m') := by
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
      | none =>
          simp only [ha] at h
          cases h
      | some pm =>
          cases pm with
          | mk q m1 =>
              simp only [ha] at h
              injection h with hptr hlen hm'
              have hq : p = q := (Option.some.inj hptr).symm
              have hm : m' = m1 := hm'.symm
              rw [hq, hm]

private theorem sliceAlloc_ok_len {A : AllocOp} {m m' : Mem}
    {elemSize len outLen : Nat} {ptr : Option Ptr}
    (h : sliceAlloc A m elemSize len = .ok ptr outLen m') :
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
      | none =>
          simp only [ha] at h
          cases h
      | some pm =>
          cases pm with
          | mk q m1 =>
              simp only [ha] at h
              injection h with _ hlen _
              exact hlen.symm

private theorem ScratchState.WF_alloc_other {s : ScratchState} {m m' : Mem}
    (hs : s.WF m) {p : Ptr} (hfresh : m.cells p.prov.id = none)
    (hother : ∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) :
    s.WF m' := by
  unfold ScratchState.WF at hs ⊢
  cases hp : s.ptr with
  | none =>
      simpa [hp] using hs
  | some q =>
      simp only [hp] at hs ⊢
      obtain ⟨hge, hmax, hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext,
        hrefs, hbors⟩ := hs
      have hne : q.prov.id ≠ p.prov.id := by
        intro hEq
        have hnone : m.cells q.prov.id = none := by rw [hEq]; exact hfresh
        rw [hc] at hnone
        cases hnone
      refine ⟨hge, hmax, hoff, hwid, hcon, hbor, c, ?_, hgen, hown, hext,
        hrefs, hbors⟩
      rw [hother q.prov.id hne]
      exact hc

/-- Source `Fused.keyCache`: an existing cache is returned; otherwise one
`KeyCache` element is allocated, its slots are zeroed to `none`, its counters
are initialized, and the receiver's `key_cache` is set.  The element size is
the supplied x86-64 `keyCacheSourceLayout` size closed with the `KeyCache`
aggregate row in `KeyCacheClosure`, so the contract holds for every positive
in-range element size. -/
def FusedKeyCacheDenotes (A : AllocOp) (m : Mem) (st : FusedBuilderState)
    (elemSize : Nat) : Option (KeyCacheState × FusedBuilderState × Mem) :=
  match st.keyCache with
  | some kc => some (kc, st, m)
  | none =>
      match sliceAlloc A m elemSize 1 with
      | .ok (some _) 1 m' =>
          some (emptyKeyCacheState, FusedSetKeyCache st emptyKeyCacheState, m')
      | _ => none

theorem Fused_keyCache_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedBuilderState} (hwf : m.WF)
    (hst : FusedBuilderValid S m st) (elemSize : Nat) :
    (∀ kc, st.keyCache = some kc →
      FusedKeyCacheDenotes A m st elemSize = some (kc, st, m)) ∧
    (st.keyCache = none →
      match sliceAlloc A m elemSize 1 with
      | .ok (some p) n m' =>
          n = 1 ∧
          FusedKeyCacheDenotes A m st elemSize =
            some (emptyKeyCacheState,
              FusedSetKeyCache st emptyKeyCacheState, m') ∧
          m'.WF ∧
          FusedBuilderValid S m' (FusedSetKeyCache st emptyKeyCacheState) ∧
          (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
          (∃ c : Cell, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
            c.owner = .zig ∧ c.extent = elemSize ∧ c.refs = 0 ∧
            c.borrows = 0)
      | .ok none _ _ =>
          FusedKeyCacheDenotes A m st elemSize = none
      | .fail m' =>
          m' = m ∧ FusedKeyCacheDenotes A m st elemSize = none) := by
  constructor
  · intro kc hsome
    simp only [FusedKeyCacheDenotes, hsome]
  · intro hnone
    simp only [FusedKeyCacheDenotes, hnone]
    cases hs : sliceAlloc A m elemSize 1 with
    | ok ptr len m' =>
        cases ptr with
        | none =>
            simp only [hs]
        | some p =>
            have hlenEq : len = 1 := sliceAlloc_ok_len hs
            subst len
            simp only [hs]
            obtain ⟨hwf', -, hspec⟩ :=
              sliceAlloc_ok_spec hA hwf
                (m := m) (m' := m') (elemSize := elemSize)
                (len := 1) (ptr := some p) hs
            obtain ⟨hoff, hwid, hcon, hbor, hcell, hother⟩ :=
              hspec p rfl
            obtain ⟨c, hm'c, hgen, hown, hext, hrefs, hbors⟩ := hcell
            have halloc := sliceAlloc_ok_some_alloc hs
            have hfresh :=
              (hA m (1 * elemSize) p m' hwf halloc).2.2.2.2.2.1
            have hscratch' : st.scratch.WF m' :=
              ScratchState.WF_alloc_other hst.2.2.2.2.2.1 hfresh hother
            rcases hst with ⟨hrefsV, hstack, hmax, hframe, hstart, _, _⟩
            have hvalid' :
                FusedBuilderValid S m'
                  (FusedSetKeyCache st emptyKeyCacheState) := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · show st.refs.Valid S
                exact hrefsV
              · show st.refs.stack.length ≤ st.stackCap
                exact hstack
              · exact hmax
              · exact hframe
              · intro f hf
                exact hstart f hf
              · show st.scratch.WF m'
                exact hscratch'
              · intro kc' hsome
                change some emptyKeyCacheState = some kc' at hsome
                injection hsome with hkc
                subst hkc
                exact emptyKeyCacheState_inv st.refs.inv
            refine ⟨trivial, trivial, hwf', hvalid', hother, ?_⟩
            refine ⟨c, hm'c, hgen, hown, ?_, hrefs, hbors⟩
            simpa using hext
    | fail m' =>
        simp only [hs]
        exact ⟨sliceAlloc_fail_unchanged hs, trivial⟩

/-! ## Key-cache insertion helpers -/

/-- The source pointer-index write into `cache.slots[slot]`, at a bounded
index; out-of-range updates leave the logical table unchanged. -/
def slotUpdate : List (Option KeyEntry) → Nat → Option KeyEntry →
    List (Option KeyEntry)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: slotUpdate xs n v

theorem slotUpdate_length (slots : List (Option KeyEntry)) (idx : Nat)
    (v : Option KeyEntry) :
    (slotUpdate slots idx v).length = slots.length := by
  induction slots generalizing idx with
  | nil => rfl
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ n => simp [slotUpdate, ih]

theorem slotUpdate_getD_self {slots : List (Option KeyEntry)} {idx : Nat}
    {v : Option KeyEntry} (h : idx < slots.length) :
    (slotUpdate slots idx v).getD idx none = v := by
  induction slots generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
      cases idx with
      | zero => simp [slotUpdate, List.getD]
      | succ n =>
          have hn : n < xs.length := by simpa using h
          simp only [slotUpdate, List.getD]
          simpa [List.getD_eq_getElem?_getD] using ih (idx := n) hn

theorem slotUpdate_getD_other {slots : List (Option KeyEntry)} {idx i : Nat}
    {v : Option KeyEntry} (hne : i ≠ idx) :
    (slotUpdate slots idx v).getD i none = slots.getD i none := by
  induction slots generalizing idx i with
  | nil => rfl
  | cons x xs ih =>
      cases idx with
      | zero =>
          cases i with
          | zero => exact absurd rfl hne
          | succ m => simp [slotUpdate, List.getD]
      | succ n =>
          cases i with
          | zero => simp [slotUpdate, List.getD]
          | succ m =>
              have hne' : m ≠ n := by
                intro hh
                exact hne (by simp [hh])
              simp only [slotUpdate, List.getD]
              simpa [List.getD_eq_getElem?_getD] using
                ih (idx := n) (i := m) hne'

private theorem slotUpdate_filterMap_length {slots : List (Option KeyEntry)}
    {idx : Nat} {e : KeyEntry} (hidx : idx < slots.length)
    (hnone : slots.getD idx none = none) :
    ((slotUpdate slots idx (some e)).filterMap id).length =
      (slots.filterMap id).length + 1 := by
  induction slots generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp [List.getD] at hnone
          subst x
          simp [slotUpdate, List.filterMap]
      | succ n =>
          have hn : n < xs.length := by simpa using hidx
          have hnget : xs.getD n none = none := by
            simpa [List.getD] using hnone
          cases x with
          | none => simp [slotUpdate, List.filterMap, ih hn hnget]
          | some e0 => simp [slotUpdate, List.filterMap, ih hn hnget]

private theorem slotUpdate_filterMap_occurs {slots : List (Option KeyEntry)}
    {idx : Nat} {e : KeyEntry} {o : ObjId} (hidx : idx < slots.length)
    (hnone : slots.getD idx none = none) :
    (((slotUpdate slots idx (some e)).filterMap id).map KeyEntry.obj).occurs o =
      ((slots.filterMap id).map KeyEntry.obj).occurs o +
        (if e.obj = o then 1 else 0) := by
  induction slots generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp [List.getD] at hnone
          subst x
          simp [slotUpdate, List.filterMap, List.occurs_cons, Nat.add_comm,
            Nat.add_left_comm, Nat.add_assoc]
      | succ n =>
          have hn : n < xs.length := by simpa using hidx
          have hnget : xs.getD n none = none := by
            simpa [List.getD] using hnone
          have ih' := ih hn hnget
          cases x with
          | none =>
              simp [slotUpdate, List.filterMap, ih']
          | some e0 =>
              simp [slotUpdate, List.filterMap, List.occurs_cons, ih',
                Nat.add_left_comm, Nat.add_assoc]

/-- The first empty slot in a slot list, or `none` when every slot is occupied. -/
def firstEmpty? : List (Option KeyEntry) → Option Nat
  | [] => none
  | none :: _ => some 0
  | some _ :: rest =>
      match firstEmpty? rest with
      | none => none
      | some i => some (i + 1)

private theorem firstEmpty?_some {slots : List (Option KeyEntry)} {i : Nat}
    (h : firstEmpty? slots = some i) :
    i < slots.length ∧ slots[i]? = some none := by
  induction slots generalizing i with
  | nil => simp [firstEmpty?] at h
  | cons x xs ih =>
      cases x with
      | none =>
          simp only [firstEmpty?] at h
          have hi : i = 0 := by
            have hh : (0 : Nat) = i := Option.some.inj h
            exact hh.symm
          subst i
          refine ⟨by simp, ?_⟩
          simp
      | some e =>
          simp only [firstEmpty?] at h
          cases hrest : firstEmpty? xs with
          | none =>
              rw [hrest] at h
              cases h
          | some j =>
              rw [hrest] at h
              have hij : i = j + 1 := by
                have hh : (j + 1 : Nat) = i := Option.some.inj h
                exact hh.symm
              subst i
              obtain ⟨hlt, hget⟩ := ih hrest
              refine ⟨by simp; omega, ?_⟩
              simp only [List.getElem?_cons_succ]
              exact hget

private theorem firstEmpty?_none_filterMap_length :
    ∀ (slots : List (Option KeyEntry)),
      firstEmpty? slots = none →
        (slots.filterMap id).length = slots.length := by
  intro slots
  induction slots with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      cases x with
      | none => simp [firstEmpty?] at h
      | some e =>
          simp only [firstEmpty?] at h
          cases hrest : firstEmpty? xs with
          | some j =>
              rw [hrest] at h
              cases h
          | none =>
              rw [hrest] at h
              have hxs := ih hrest
              simp [List.filterMap, hxs]

private theorem rotated_getElem? {α : Type} (slots : List α)
    {start i : Nat} (hstart : start < slots.length) (hi : i < slots.length) :
    (slots.drop start ++ slots.take start)[i]? =
      slots[(start + i) % slots.length]? := by
  by_cases hlt : i < (slots.drop start).length
  · rw [List.getElem?_append_left hlt, List.getElem?_drop]
    have hlt' : i < slots.length - start := by
      simpa [List.length_drop] using hlt
    have hmod : (start + i) % slots.length = start + i :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  · have hright := List.getElem?_append_right
        (l₁ := slots.drop start) (l₂ := slots.take start) (i := i)
        (Nat.le_of_not_gt hlt)
    have hleDrop : (slots.drop start).length ≤ i := Nat.le_of_not_gt hlt
    rw [List.length_drop] at hleDrop
    let j := i - (slots.length - start)
    have hji : (slots.length - start) + j = i := Nat.add_sub_of_le hleDrop
    have hj : j < start := by omega
    have hadd : start + i = j + 1 * slots.length := by omega
    have hmod : (start + i) % slots.length = j := by
      rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hidx : i - (slots.drop start).length = j := by
      rw [List.length_drop]
    rw [hright, hidx, List.getElem?_take_of_lt hj, hmod]

/-- The source linear probe for the first empty slot, starting at `start` and
wrapping once through the fixed table. -/
def findEmptySlot? (slots : List (Option KeyEntry)) (start : Nat) : Option Nat :=
  let rot := slots.drop start ++ slots.take start
  match firstEmpty? rot with
  | none => none
  | some i => some ((start + i) % keyCacheSlots)

private theorem findEmptySlot?_spec {slots : List (Option KeyEntry)} {start : Nat}
    (hstart : start < slots.length) (hslots : slots.length = keyCacheSlots)
    (hocc : (slots.filterMap id).length < slots.length) :
    ∃ s, findEmptySlot? slots start = some s ∧ s < keyCacheSlots ∧
      slots.getD s none = none := by
  let rot := slots.drop start ++ slots.take start
  have hrotLen : rot.length = slots.length := by
    simp only [rot, List.length_append, List.length_drop, List.length_take]
    have hle : start ≤ slots.length := Nat.le_of_lt hstart
    omega
  cases hfirst : firstEmpty? rot with
  | none =>
      have hlen := firstEmpty?_none_filterMap_length rot hfirst
      have hrotLen' : (rot.filterMap id).length = slots.length := by
        rw [hlen, hrotLen]
      have hrotFilterEq :
          (rot.filterMap id).length =
            ((slots.drop start).filterMap id).length +
              ((slots.take start).filterMap id).length := by
        simp [rot, List.filterMap_append]
      have hdropLe :
          ((slots.drop start).filterMap id).length ≤ (slots.drop start).length :=
        List.length_filterMap_le id (slots.drop start)
      have htakeLe :
          ((slots.take start).filterMap id).length ≤ (slots.take start).length :=
        List.length_filterMap_le id (slots.take start)
      have hdropLen : (slots.drop start).length = slots.length - start := by
        simp [List.length_drop]
      have htakeLen : (slots.take start).length = start := by
        have hle : start ≤ slots.length := Nat.le_of_lt hstart
        simp [List.length_take, Nat.min_eq_left hle]
      have hdropEq : ((slots.drop start).filterMap id).length =
          (slots.drop start).length := by omega
      have htakeEq : ((slots.take start).filterMap id).length =
          (slots.take start).length := by omega
      have hfilter : (slots.filterMap id).length =
          ((slots.take start).filterMap id).length +
            ((slots.drop start).filterMap id).length := by
        have h : ((slots.take start ++ slots.drop start).filterMap id).length =
            (slots.filterMap id).length := by
          rw [List.take_append_drop start slots]
        rw [List.filterMap_append, List.length_append] at h
        exact h.symm
      have hcontra : (slots.filterMap id).length = slots.length := by
        rw [hfilter]
        rw [htakeEq, hdropEq, htakeLen, hdropLen]
        exact Nat.add_sub_of_le (Nat.le_of_lt hstart)
      exfalso
      omega
  | some i =>
      obtain ⟨hilt, higet⟩ := firstEmpty?_some hfirst
      have hilt' : i < slots.length := by simpa [hrotLen] using hilt
      let s := (start + i) % keyCacheSlots
      refine ⟨s, ?_, ?_, ?_⟩
      · simp [findEmptySlot?, rot, hfirst, s]
      · exact Nat.mod_lt _ (by decide)
      · have hrotGet := rotated_getElem? slots hstart hilt'
        have hget1 : (slots.drop start ++ slots.take start)[i]? =
            slots[(start + i) % slots.length]? := hrotGet
        have hget2 : slots[(start + i) % slots.length]? = some none := by
          rw [← hget1]
          exact higet
        have hmodEq : (start + i) % slots.length = s := by
          simp [s, hslots]
        have hgetS : slots[s]? = some none := by
          rw [← hmodEq]
          exact hget2
        rw [List.getD_eq_getElem?_getD, hgetS]
        rfl

/-! ## `Fused.rememberKey` -/

/-- The logical key entry written by `Fused.rememberKey`. -/
def rememberKeyEntry (bytes : List UInt8) (len : Nat) (obj : ObjId) : KeyEntry :=
  { obj := obj, len := len, bytes := bytes.take len }

/-- The cache update written by `Fused.rememberKey`: one empty slot is filled
and the used counter is incremented. -/
def keyCacheInsert (kc : KeyCacheState) (slot : Nat) (entry : KeyEntry) :
    KeyCacheState :=
  { kc with
    slots := slotUpdate kc.slots slot (some entry)
    used := kc.used + 1 }

/-- The receiver update performed after the slot write: the object reference is
taken into `refs.inv` and the new cache state is installed. -/
def fusedRememberInsertState (st1 : FusedBuilderState) (kc1 : KeyCacheState)
    (obj : ObjId) : FusedBuilderState :=
  FusedSetKeyCache
    { st1 with refs :=
        { st1.refs with inv := st1.refs.inv.retainCachedModel obj } }
    kc1

/-- Source `Fused.rememberKey`: eligibility gates, cache acquisition through
`Fused.keyCache`, disabled/full early return, first empty slot insertion,
`used` increment and `retainCached(obj)`. -/
def FusedRememberKeyDenotes (A : AllocOp) (m : Mem) (st : FusedBuilderState)
    (elemSize : Nat) (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    FusedBuilderState × Mem :=
  if ¬ st.cacheEnabled ∨ keyCacheMaxKey < len then (st, m)
  else
    match FusedKeyCacheDenotes A m st elemSize with
    | none => (st, m)
    | some (kc, st1, m1) =>
        if kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used then (st1, m1)
        else
          match findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none => (st1, m1)
          | some slot =>
              let entry := rememberKeyEntry bytes len obj
              let kc1 := keyCacheInsert kc slot entry
              (fusedRememberInsertState st1 kc1 obj, m1)

private theorem emptyKeyCache_alloc_valid {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m m' : Mem} {st : FusedBuilderState}
    (hwf : m.WF) (hst : FusedBuilderValid S m st) (elemSize : Nat)
    {p : Ptr} (hs : sliceAlloc A m elemSize 1 = .ok (some p) 1 m') :
    m'.WF ∧
      FusedBuilderValid S m' (FusedSetKeyCache st emptyKeyCacheState) := by
  obtain ⟨hwf', -, hspec⟩ := sliceAlloc_ok_spec hA hwf
    (m := m) (m' := m') (elemSize := elemSize) (len := 1)
    (ptr := some p) hs
  obtain ⟨hoff, hwid, hcon, hbor, hcell, hother⟩ := hspec p rfl
  obtain ⟨c, hm'c, hgen, hown, hext, hrefs, hbors⟩ := hcell
  have halloc := sliceAlloc_ok_some_alloc hs
  have hfresh := (hA m (1 * elemSize) p m' hwf halloc).2.2.2.2.2.1
  have hscratch' : st.scratch.WF m' :=
    ScratchState.WF_alloc_other hst.2.2.2.2.2.1 hfresh hother
  rcases hst with ⟨hrefsV, hstack, hmax, hframe, hstart, _, _⟩
  refine ⟨hwf', ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st.refs.Valid S
    exact hrefsV
  · show st.refs.stack.length ≤ st.stackCap
    exact hstack
  · exact hmax
  · exact hframe
  · intro f hf
    exact hstart f hf
  · show st.scratch.WF m'
    exact hscratch'
  · intro kc' hsome
    change some emptyKeyCacheState = some kc' at hsome
    injection hsome with hkc
    subst hkc
    exact emptyKeyCacheState_inv st.refs.inv

private theorem keyCacheDenotes_some_valid {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedBuilderState} (hwf : m.WF)
    (hstValid : FusedBuilderValid S m st) {elemSize : Nat}
    {kc : KeyCacheState} {st1 : FusedBuilderState} {m1 : Mem}
    (hden : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    m1.WF ∧ FusedBuilderValid S m1 st1 ∧
      KeyCacheState.Inv st1.refs.inv kc := by
  unfold FusedKeyCacheDenotes at hden
  cases hsome : st.keyCache with
  | some kc0 =>
      simp only [hsome] at hden
      have hp := Option.some.inj hden
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨hkc, hstEq, hmEq⟩
      rw [← hkc, ← hstEq, ← hmEq]
      exact ⟨hwf, hstValid, hstValid.2.2.2.2.2.2 kc0 hsome⟩
  | none =>
      simp only [hsome] at hden
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr len m' =>
          cases ptr with
          | none =>
              simp only [FusedKeyCacheDenotes, hsome, hs] at hden
              cases hden
          | some p =>
              have hlenEq := sliceAlloc_ok_len hs
              subst len
              simp only [FusedKeyCacheDenotes, hsome, hs] at hden
              have hp := Option.some.inj hden
              simp only [Prod.mk.injEq] at hp
              rcases hp with ⟨hkc, hstEq, hmEq⟩
              have hvalid := emptyKeyCache_alloc_valid hA hwf hstValid
                elemSize hs
              rw [← hkc, ← hstEq, ← hmEq]
              exact ⟨hvalid.1, hvalid.2,
                emptyKeyCacheState_inv st.refs.inv⟩
      | fail m' =>
          simp only [FusedKeyCacheDenotes, hsome, hs] at hden
          cases hden

private theorem retainCachedModel_owned_occurs_local {s : Invocation} {k o : ObjId}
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

private theorem rememberKey_insert_valid {S : Singletons} {m1 : Mem}
    {st1 : FusedBuilderState} {kc : KeyCacheState} {slot : Nat}
    {entry : KeyEntry} {obj : ObjId}
    (hst1 : FusedBuilderValid S m1 st1)
    (hInv : KeyCacheState.Inv st1.refs.inv kc)
    (hlive : st1.refs.inv.heap.live obj = true)
    (hslotLen : slot < kc.slots.length)
    (hnone : kc.slots.getD slot none = none)
    (husedLt : kc.used < keyCacheMaxLoad)
    (hentryObj : entry.obj = obj) :
    let kc1 := keyCacheInsert kc slot entry
    let st2 := fusedRememberInsertState st1 kc1 obj
    FusedBuilderValid S m1 st2 ∧
      st2.keyCache = some kc1 ∧
      st2.refs.inv = st1.refs.inv.retainCachedModel obj ∧
      st2.refs.inv.owned.occurs obj =
        st1.refs.inv.owned.occurs obj + 1 ∧
      KeyCacheState.Inv st2.refs.inv kc1 := by
  let kc1 := keyCacheInsert kc slot entry
  let st2 := fusedRememberInsertState st1 kc1 obj
  have hmulti : Invocation.MultiSafe S st1.refs.inv := hst1.1.1
  have hboundRefs : st1.refs.OwnedBound := hst1.1.2
  have hret := retainCachedModel_multiSafe
    (S := S) (s := st1.refs.inv) (o := obj) hmulti hlive
  have hboundRefs' :
      ({ st1.refs with inv := st1.refs.inv.retainCachedModel obj } :
          FusedRefs).OwnedBound := by
    unfold FusedRefs.OwnedBound at hboundRefs ⊢
    intro o
    change st1.refs.cache.occurs o + st1.refs.stackIds.occurs o +
        rootOccurs st1.refs.root o ≤
      (st1.refs.inv.retainCachedModel obj).owned.occurs o
    have hocc := retainCachedModel_owned_occurs_local
      (s := st1.refs.inv) (k := obj) (o := o) hlive
    rw [hocc]
    have hb := hboundRefs o
    by_cases h : o = obj
    · subst o
      simp only [if_true]
      omega
    · have h' : ¬ (o = obj) := h
      simp only [h', if_false, Nat.add_zero]
      exact hb
  have hvalidRefs :
      ({ st1.refs with inv := st1.refs.inv.retainCachedModel obj } :
          FusedRefs).Valid S :=
    ⟨hret.1, hboundRefs'⟩
  rcases hInv with ⟨hslotsLen, husedLe, husedLeLen, hoccEq, hboundKc⟩
  have hslotLen' : slot < keyCacheSlots := by
    rw [← hslotsLen]; exact hslotLen
  have hkcSlotsLen : kc1.slots.length = keyCacheSlots := by
    show (slotUpdate kc.slots slot (some entry)).length = keyCacheSlots
    rw [slotUpdate_length]
    exact hslotsLen
  have hkcUsedLe : kc1.used ≤ keyCacheMaxLoad := by
    show kc.used + 1 ≤ keyCacheMaxLoad
    omega
  have hkcUsedLen : kc1.used ≤ kc1.slots.length := by
    show kc.used + 1 ≤ (slotUpdate kc.slots slot (some entry)).length
    rw [slotUpdate_length, hslotsLen]
    have hml : keyCacheMaxLoad < keyCacheSlots := by decide
    omega
  have hfilterLen := slotUpdate_filterMap_length
    (slots := kc.slots) (idx := slot) (e := entry) hslotLen hnone
  have hkcOcc : kc1.used = kc1.occupied := by
    show kc.used + 1 =
      ((slotUpdate kc.slots slot (some entry)).filterMap id).length
    rw [hfilterLen]
    unfold KeyCacheState.occupied at hoccEq
    omega
  have hboundKc' : KeyCacheState.OwnedBound kc1
      (st1.refs.inv.retainCachedModel obj) := by
    unfold KeyCacheState.OwnedBound at hboundKc ⊢
    intro o
    rw [KeyCacheState.ids_eq_map]
    change (((slotUpdate kc.slots slot (some entry)).filterMap id).map
        KeyEntry.obj).occurs o ≤
      (st1.refs.inv.retainCachedModel obj).owned.occurs o
    have hoccList := slotUpdate_filterMap_occurs
      (slots := kc.slots) (idx := slot) (e := entry) (o := o)
      hslotLen hnone
    rw [hoccList]
    have hbound := hboundKc o
    rw [KeyCacheState.ids_eq_map] at hbound
    have hretOcc := retainCachedModel_owned_occurs_local
      (s := st1.refs.inv) (k := obj) (o := o) hlive
    rw [hretOcc]
    by_cases h : obj = o
    · subst o
      rw [hentryObj]
      simp only [if_true]
      have hb := hbound
      omega
    · have hne1 : ¬ (entry.obj = o) := by
        rw [hentryObj]; exact h
      have hne2 : ¬ (o = obj) := fun hh => h hh.symm
      simp only [hne1, hne2, if_false, Nat.add_zero]
      exact hbound
  have hkcInv' : KeyCacheState.Inv
      (st1.refs.inv.retainCachedModel obj) kc1 :=
    ⟨hkcSlotsLen, hkcUsedLe, hkcUsedLen, hkcOcc, hboundKc'⟩
  have hvalidSt2 : FusedBuilderValid S m1 st2 := by
    rcases hst1 with ⟨_, hstack, hmax, hframe, hstart, hscratch, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ({ st1 with refs :=
          { st1.refs with inv := st1.refs.inv.retainCachedModel obj } } :
        FusedBuilderState).refs.Valid S
      exact hvalidRefs
    · show st1.refs.stack.length ≤ st1.stackCap
      exact hstack
    · exact hmax
    · exact hframe
    · intro f hf
      exact hstart f hf
    · show st1.scratch.WF m1
      exact hscratch
    · intro kc' hsome
      change some kc1 = some kc' at hsome
      injection hsome with hkc
      subst hkc
      exact hkcInv'
  refine ⟨hvalidSt2, ?_, ?_, hret.2, hkcInv'⟩
  · simp [st2, fusedRememberInsertState, FusedSetKeyCache]
  · simp [st2, fusedRememberInsertState, FusedSetKeyCache]

theorem Fused_rememberKey_contract {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {m : Mem} {st : FusedBuilderState}
    (hwf : m.WF) (hst : FusedBuilderValid S m st) (elemSize : Nat)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    let out := FusedRememberKeyDenotes A m st elemSize bytes len obj
    (¬ st.cacheEnabled ∨ keyCacheMaxKey < len → out = (st, m)) ∧
    (st.cacheEnabled = true → len ≤ keyCacheMaxKey →
      (FusedKeyCacheDenotes A m st elemSize = none → out = (st, m)) ∧
      (∀ kc st1 m1,
        FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1) →
        (kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used →
          out = (st1, m1)) ∧
        (kc.disabled = false → kc.used < keyCacheMaxLoad →
          st1.refs.inv.heap.live obj = true →
          let entry := rememberKeyEntry bytes len obj
          let start := keyHashSlot bytes len
          ∃ s, findEmptySlot? kc.slots start = some s ∧
            s < keyCacheSlots ∧ kc.slots.getD s none = none ∧
            let kc1 := keyCacheInsert kc s entry
            let st2 := fusedRememberInsertState st1 kc1 obj
            out = (st2, m1) ∧
              FusedBuilderValid S m1 st2 ∧
              st2.keyCache = some kc1 ∧
              st2.refs.inv = st1.refs.inv.retainCachedModel obj ∧
              st2.refs.inv.owned.occurs obj =
                st1.refs.inv.owned.occurs obj + 1 ∧
              KeyCacheState.Inv st2.refs.inv kc1))) := by
  let out := FusedRememberKeyDenotes A m st elemSize bytes len obj
  have hdenValid := fun {kc st1 m1}
      (hden : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) =>
    keyCacheDenotes_some_valid (S := S) hA hwf hst hden
  refine ⟨?_, ?_⟩
  · intro hgate
    unfold FusedRememberKeyDenotes
    rw [if_pos hgate]
  · intro henabled hlen
    have hgateNeg : ¬ (¬ st.cacheEnabled ∨ keyCacheMaxKey < len) := by
      intro h
      rcases h with h | h
      · exact h henabled
      · omega
    constructor
    · intro hnone
      unfold FusedRememberKeyDenotes
      rw [if_neg hgateNeg]
      simp only [hnone]
    · intro kc st1 m1 hden
      constructor
      · intro hblocked
        unfold FusedRememberKeyDenotes
        rw [if_neg hgateNeg]
        simp only [hden]
        rw [if_pos hblocked]
      · intro hdis hused hlive
        have hblockedNeg : ¬ (kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used) := by
          intro h
          rcases h with h | h
          · rw [hdis] at h
            cases h
          · omega
        obtain ⟨hm1wf, hst1valid, hInv1⟩ := hdenValid hden
        rcases hInv1 with ⟨hslotsLen, husedLe, husedLeLen, hoccEq, hboundKc⟩
        have hInv1' : KeyCacheState.Inv st1.refs.inv kc :=
          ⟨hslotsLen, husedLe, husedLeLen, hoccEq, hboundKc⟩
        have hstart : keyHashSlot bytes len < kc.slots.length := by
          rw [hslotsLen]
          exact keyHashSlot_lt bytes len
        have hocc : (kc.slots.filterMap id).length < kc.slots.length := by
          unfold KeyCacheState.occupied at hoccEq
          rw [hslotsLen]
          have hml : keyCacheMaxLoad < keyCacheSlots := by decide
          omega
        obtain ⟨s, hfind, hslt, hnoneSlot⟩ :=
          findEmptySlot?_spec hstart hslotsLen hocc
        let entry := rememberKeyEntry bytes len obj
        let kc1 := keyCacheInsert kc s entry
        let st2 := fusedRememberInsertState st1 kc1 obj
        have hinsert := rememberKey_insert_valid
          (S := S) (m1 := m1) (st1 := st1) (kc := kc)
          (slot := s) (entry := entry) (obj := obj)
          hst1valid hInv1' hlive (by simpa [hslotsLen] using hslt)
          hnoneSlot hused (by simp [entry, rememberKeyEntry])
        refine ⟨s, hfind, hslt, hnoneSlot, ?_⟩
        refine ⟨?_, hinsert.1, hinsert.2.1, hinsert.2.2.1,
          hinsert.2.2.2.1, hinsert.2.2.2.2⟩
        unfold FusedRememberKeyDenotes
        rw [if_neg hgateNeg]
        simp only [hden]
        rw [if_neg hblockedNeg]
        simp only [hfind]

/-! ## Axiom census -/

#print axioms keyHashSlot_eq_mod
#print axioms keyHashSlot_lt
#print axioms Fused_findKey_contract
#print axioms Fused_keyCache_contract
#print axioms slotUpdate_length
#print axioms slotUpdate_getD_self
#print axioms slotUpdate_getD_other
#print axioms Fused_rememberKey_contract

end Zjson.MemoryBridge
