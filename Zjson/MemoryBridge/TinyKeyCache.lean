/-
Composition of the exported global key cache with the bounded tiny builder.

The tiny object declares three hidden externs (`python/src/zigolean_tiny_ext.zig:26-28`)
that call the process-global key cache exported by the fused parser
(`zigolean_keycache_begin`, `zigolean_keycache_lookup`, `zigolean_keycache_store`).
The cache's source pins, logical state, hash, `begin`, `lookup`, `store` and
`clear` transitions are already modelled and closed in
`Zjson.ParserProof.FusedRefinement.KeyCacheSource`; this module pins the tiny
declarations and lifts that model onto a tiny builder state paired with the
cache, proving the ownership and error-frame facts the string method needs.

A cache entry owns one reference.  The invariant records both the ordinary
`KeyCacheValid` predicate and the available-ownership bound
`slots + cache.ids ≤ owned`, so releasing an evicted cache occurrence cannot
invalidate the slot ownership of an enclosing array/object frame.
-/
import Zjson.MemoryBridge.TinyBuilderCore
import Zjson.MemoryBridge.TinySourcePilot
import Zjson.ParserProof.FusedRefinement.KeyCacheSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## Exact source pins for the tiny key-cache externs -/

def tinyKeyCacheSourcePins :
    List (String × String × Nat × Nat × String) :=
  [ ("tiny key_cache_max_len", "python/src/zigolean_tiny_ext.zig", 23, 25,
      "/// The shared key cache's short-key bound and entry points, exported hidden by\n" ++
      "/// the fused parser object.\n" ++
      "const key_cache_max_len: usize = 64;")
  , ("tiny keycache externs", "python/src/zigolean_tiny_ext.zig", 26, 28,
      "extern fn zigolean_keycache_begin(doc_len: u64) void;\n" ++
      "extern fn zigolean_keycache_lookup(p: [*]const u8, len: usize) ?*PyObject;\n" ++
      "extern fn zigolean_keycache_store(p: [*]const u8, len: usize, obj: *PyObject) void;") ]

private def tinyKeyCacheJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyKeyCacheJoinLines xs

private def tinyKeyCacheSliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then
      some (tinyKeyCacheJoinLines seg)
    else none

#eval do
  for entry in tinyKeyCacheSourcePins do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match tinyKeyCacheSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"tiny key-cache source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"tiny key-cache source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"tiny key-cache source slices: {tinyKeyCacheSourcePins.length} rows, all exact inclusive line texts match"

/-- The tiny source's key-cache length gate. -/
def tinyKeyCacheMaxLen : Nat := 64

theorem tinyKeyCacheMaxLen_eq : tinyKeyCacheMaxLen = keyCacheMaxLen := by
  rfl

/-! ## Cache helper lemmas (copied from the closed global cache model) -/

private theorem tinyKeyCache_occurs_append (l₁ l₂ : List ObjId) (o : ObjId) :
    (l₁ ++ l₂).occurs o = l₁.occurs o + l₂.occurs o := by
  unfold List.occurs
  rw [List.filter_append, List.length_append]

private theorem tinyKeyCache_toList_some_occurs (a o : ObjId) :
    ((some a).toList).occurs o = if o = a then 1 else 0 := by
  change ([a] : List ObjId).occurs o = _
  rw [List.occurs_cons a [] o, List.occurs]
  by_cases h : o = a
  · subst h
    simp
  · have h' : ¬ a = o := fun hh => h hh.symm
    simp [if_neg h, if_neg h']

private theorem tinyKeyCacheTableCandidate_index_lt {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheSlotOfHash (keyCacheHash bytes len) < kc.table.length := by
  rw [htable]
  exact keyCacheSlotOfHash_lt _

private theorem tinyKeyCacheStoreOld_eq_table {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128)) :
    keyCacheStoreOld kc bytes len =
      (keyCacheTableCandidate kc bytes len).obj := by
  unfold keyCacheStoreOld
  cases len with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          cases bytes with
          | nil => rfl
          | cons b rest =>
              have hb : ¬ b.toNat < 128 := by
                intro hb
                exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
              simp [hb]
      | succ m => rfl

private theorem tinyKeyCacheSetSingle_ids_occurs {kc : GlobalKeyCache}
    {b : Nat} {obj o : ObjId}
    (hlen : kc.single.length = keyCacheSingleLen) (hb : b < keyCacheSingleLen) :
    (keyCacheSetSingle kc b obj).ids.occurs o =
      kc.ids.occurs o - (kc.single.getD b none).toList.occurs o
        + (if o = obj then 1 else 0) := by
  have hbi : b < kc.single.length := by rw [hlen]; exact hb
  have hset := occurs_filterMap_setAt (f := id) (d := (none : Option ObjId))
    (xs := kc.single) (i := b) (v := some obj) (o := o) hbi
  have hset' : ((keyCacheSetAt kc.single b (some obj)).filterMap id).occurs o =
      (kc.single.filterMap id).occurs o -
        (kc.single.getD b none).toList.occurs o +
        ((some obj).toList).occurs o := hset
  have hnew := tinyKeyCache_toList_some_occurs obj o
  simp only [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
    GlobalKeyCache.singleIds, keyCacheSetSingle] at hset' ⊢
  rw [tinyKeyCache_occurs_append, tinyKeyCache_occurs_append, hset', hnew]
  have hle := toList_occurs_filterMap_getD_le (f := id)
    (d := (none : Option ObjId)) (xs := kc.single) (i := b) (o := o) hbi
  have hle' : (kc.single.getD b none).toList.occurs o ≤
      (kc.single.filterMap id).occurs o := by simpa using hle
  omega

private theorem tinyKeyCacheStoreTableUpdate_ids_occurs {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj o : ObjId}
    (htable : kc.table.length = keyCacheSlots) :
    (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs o =
      kc.ids.occurs o -
          (keyCacheTableCandidate kc bytes len).obj.toList.occurs o
        + (if o = obj then 1 else 0) := by
  have hidx := tinyKeyCacheTableCandidate_index_lt
    (kc := kc) (bytes := bytes) (len := len) htable
  let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
  let slot := keyCacheTableSlot kc idx
  let newSlot : KeyCacheSlot :=
    { obj := some obj, len := len, hash := keyCacheHash bytes len,
      bytes := bytes.take len ++ slot.bytes.drop len }
  have hset := occurs_filterMap_setAt (f := KeyCacheSlot.objId)
    (d := emptyKeyCacheSlot) (xs := kc.table) (i := idx)
    (v := newSlot) (o := o) hidx
  have hnew : ((KeyCacheSlot.objId newSlot).toList).occurs o =
      if o = obj then 1 else 0 := by
    simpa [KeyCacheSlot.objId, newSlot] using tinyKeyCache_toList_some_occurs obj o
  have hold : ((KeyCacheSlot.objId
      (kc.table.getD idx emptyKeyCacheSlot)).toList).occurs o =
      (keyCacheTableCandidate kc bytes len).obj.toList.occurs o := rfl
  have hgoal : (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs o =
      ((keyCacheSetAt kc.table idx newSlot).filterMap KeyCacheSlot.objId ++
        kc.single.filterMap id).occurs o := rfl
  have hright : kc.ids.occurs o =
      (kc.table.filterMap KeyCacheSlot.objId ++
        kc.single.filterMap id).occurs o := rfl
  rw [hgoal, hright, tinyKeyCache_occurs_append, tinyKeyCache_occurs_append,
    hset, hnew, hold]
  have hle := toList_occurs_filterMap_getD_le (f := KeyCacheSlot.objId)
    (d := emptyKeyCacheSlot) (xs := kc.table) (i := idx) (o := o) hidx
  have hle' : ((KeyCacheSlot.objId
      (kc.table.getD idx emptyKeyCacheSlot)).toList).occurs o ≤
      (kc.table.filterMap KeyCacheSlot.objId).occurs o := hle
  omega

private theorem tinyKeyCache_retain_live (s : Invocation) (o x : ObjId) :
    (s.retainCachedModel o).heap.live x = s.heap.live x := by
  unfold Invocation.retainCachedModel
  cases hlook : s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp [himm, Invocation.acquire, Heap.live_incRef]

private theorem tinyKeyCache_retain_owned (s : Invocation) (o x : ObjId)
    (hlive : s.heap.live o = true) :
    (s.retainCachedModel o).owned.occurs x =
      s.owned.occurs x + (if x = o then 1 else 0) :=
  retainCachedModel_owned_occurs_all hlive x

private theorem tinyKeyCache_retain_err (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  cases s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true <;> simp [himm, Invocation.acquire]

private theorem tinyKeyCache_release_err (s : Invocation) (o : ObjId) :
    (s.releaseOne o).err = s.err := rfl

/-! ## Cache-paired tiny state -/

/-- The cache-paired tiny builder state: the ordinary builder state together
with the exported global key cache image. -/
structure TinyCacheState where
  base : TinyBuilderState
  cache : GlobalKeyCache

/-- The cache-paired builder invariant: the base builder invariant, global cache
validity, and the combined slot/cache ownership bound against the invocation's
owned occurrences. -/
structure TinyCacheInvariant (S : Singletons) (m0 : Mem)
    (st : TinyCacheState) : Prop where
  baseInv : TinyInvariant S m0 st.base
  cacheValid : KeyCacheValid S st.cache st.base.inv
  slotAvail : ∀ x, (slotIds st.base.items).occurs x +
    st.cache.ids.occurs x ≤ st.base.inv.owned.occurs x

/-- `zigolean_keycache_begin(n)` over the cache-paired state. -/
def tinyCacheBegin (st : TinyCacheState) (n : Nat) : TinyCacheState :=
  { st with cache := keyCacheBegin st.cache n }

/-- `zigolean_keycache_lookup(p, len)` over the cache-paired state. -/
def tinyCacheLookup (st : TinyCacheState) (bytes : List UInt8) (len : Nat) :
    Option ObjId × TinyCacheState :=
  let out := keyCacheLookup st.cache bytes len
  (out.1, { st with cache := out.2 })

/-- `dom.retainCached(key)` over the cache-paired state. -/
def tinyCacheRetain (st : TinyCacheState) (key : ObjId) : TinyCacheState :=
  { st with base := { st.base with inv := st.base.inv.retainCachedModel key } }

/-- The source lookup-plus-retain sequence of a keyed ASCII string. -/
def tinyCacheLookupRetain (st : TinyCacheState) (bytes : List UInt8)
    (len : Nat) : Option ObjId × TinyCacheState :=
  let out := keyCacheLookup st.cache bytes len
  match out.1 with
  | some key => (some key, tinyCacheRetain { st with cache := out.2 } key)
  | none => (none, { st with cache := out.2 })

/-- `zigolean_keycache_store(p, len, obj)` over the cache-paired state. -/
def tinyCacheStore (st : TinyCacheState) (bytes : List UInt8) (len : Nat)
    (obj : ObjId) : TinyCacheState :=
  let out := keyCacheStore st.cache st.base.inv bytes len obj
  { base := { st.base with inv := out.2 }, cache := out.1 }

/-! ## Source cache transitions preserve the paired invariant -/

theorem tinyCacheBegin_invariant {S : Singletons} {m0 : Mem}
    {st : TinyCacheState} (hv : TinyCacheInvariant S m0 st) (n : Nat) :
    TinyCacheInvariant S m0 (tinyCacheBegin st n) ∧
      (tinyCacheBegin st n).base = st.base ∧
      (tinyCacheBegin st n).cache.ids = st.cache.ids ∧
      (tinyCacheBegin st n).cache.tornDown = st.cache.tornDown := by
  have h := keyCacheBegin_contract hv.cacheValid n
  refine ⟨?_, rfl, h.2.2.2.1, h.2.2.2.2.1⟩
  refine ⟨hv.baseInv, h.1, ?_⟩
  intro x
  rw [show (tinyCacheBegin st n).base = st.base from rfl,
    show (tinyCacheBegin st n).cache = keyCacheBegin st.cache n from rfl,
    h.2.2.2.1]
  exact hv.slotAvail x

theorem tinyCacheLookup_invariant {S : Singletons} {m0 : Mem}
    {st : TinyCacheState} (hv : TinyCacheInvariant S m0 st)
    {bytes : List UInt8} {len : Nat} (hlen : len ≤ bytes.length) :
    TinyCacheInvariant S m0 (tinyCacheLookup st bytes len).2 ∧
      (tinyCacheLookup st bytes len).2.base = st.base ∧
      (tinyCacheLookup st bytes len).2.cache.ids = st.cache.ids := by
  have h := keyCacheLookup_contract hv.cacheValid hlen
  refine ⟨?_, rfl, h.2.2.2.2.1⟩
  refine ⟨hv.baseInv, h.1, ?_⟩
  intro x
  rw [show (tinyCacheLookup st bytes len).2.base = st.base from rfl,
    show (tinyCacheLookup st bytes len).2.cache = (keyCacheLookup st.cache bytes len).2 from rfl,
    h.2.2.2.2.1]
  exact hv.slotAvail x

theorem tinyCacheRetain_invariant {S : Singletons} {m0 : Mem}
    {st : TinyCacheState} (hv : TinyCacheInvariant S m0 st)
    {key : ObjId} (hlive : st.base.inv.heap.live key = true) :
    TinyCacheInvariant S m0 (tinyCacheRetain st key) ∧
      (tinyCacheRetain st key).cache = st.cache ∧
      (∀ x, (tinyCacheRetain st key).base.inv.owned.occurs x =
        st.base.inv.owned.occurs x + (if x = key then 1 else 0)) ∧
      (tinyCacheRetain st key).base.inv.err = st.base.inv.err := by
  have hbase : TinyInvariant S m0 (tinyCacheRetain st key).base :=
    hv.baseInv.retainSingleton hlive
  have hret := retainCachedModel_multiSafe hv.cacheValid.multi_safe hlive
  have hocc := tinyKeyCache_retain_owned st.base.inv key
  have herr : (st.base.inv.retainCachedModel key).err = st.base.inv.err :=
    tinyKeyCache_retain_err st.base.inv key
  have hocc' : ∀ x, (st.base.inv.retainCachedModel key).owned.occurs x =
      st.base.inv.owned.occurs x + (if x = key then 1 else 0) :=
    fun x => hocc x hlive
  have hvalid : KeyCacheValid S st.cache (st.base.inv.retainCachedModel key) := by
    rcases hv.cacheValid with ⟨hsingle, htable, hslot, hbytes, hhash, hmissb,
      hmissd, htd, hbound, herrd, hliveIds, hms⟩
    refine ⟨hsingle, htable, hslot, hbytes, hhash, hmissb, hmissd, htd,
      ?_, ?_, ?_, hret.1⟩
    · intro x
      rw [hocc' x]
      have hb := hbound x
      by_cases hxk : x = key
      · rw [if_pos hxk]
        omega
      · rw [if_neg hxk]
        omega
    · intro x hx
      intro hxerr
      have hxerr' : x ∈ st.base.inv.errRefs := by
        unfold Invocation.errRefs at hxerr ⊢
        rw [herr] at hxerr
        exact hxerr
      exact herrd x hx hxerr'
    · intro x hx
      rw [tinyKeyCache_retain_live]
      exact hliveIds x hx
  refine ⟨⟨hbase, hvalid, ?_⟩, rfl, fun x => hocc' x, ?_⟩
  · intro x
    unfold tinyCacheRetain
    dsimp only
    rw [hocc' x]
    have hb := hv.slotAvail x
    by_cases hxk : x = key
    · rw [if_pos hxk]
      omega
    · rw [if_neg hxk]
      omega
  · simpa [tinyCacheRetain] using herr

theorem tinyCacheLookupRetain_invariant {S : Singletons} {m0 : Mem}
    {st : TinyCacheState} (hv : TinyCacheInvariant S m0 st)
    {bytes : List UInt8} {len : Nat} (hlen : len ≤ bytes.length) :
    let out := tinyCacheLookupRetain st bytes len
    TinyCacheInvariant S m0 out.2 ∧
      (out.2.base.doc = st.base.doc ∧ out.2.base.mem = st.base.mem ∧
       out.2.base.cur = st.base.cur ∧ out.2.base.codes = st.base.codes ∧
       out.2.base.items = st.base.items) ∧
      (out.2.base.inv.err = st.base.inv.err) ∧
      (∀ key, out.1 = some key → key ∈ st.cache.ids) ∧
      (∀ key, out.1 = some key → ∀ x,
        out.2.base.inv.owned.occurs x =
          st.base.inv.owned.occurs x + (if x = key then 1 else 0)) ∧
      (out.1 = none → ∀ x,
        out.2.base.inv.owned.occurs x = st.base.inv.owned.occurs x) := by
  dsimp only [tinyCacheLookupRetain]
  let lk := keyCacheLookup st.cache bytes len
  have hlk := keyCacheLookup_contract hv.cacheValid hlen
  dsimp only at hlk
  rcases hlk with ⟨hvalid, hms, hsingle, htable, hids, htd, hgate, hhen⟩
  have hidsLk : lk.2.ids = st.cache.ids := by simpa [lk] using hids
  have hlookupInv : TinyCacheInvariant S m0 { st with cache := lk.2 } := by
    refine ⟨hv.baseInv, hvalid, ?_⟩
    intro x
    rw [show lk.2.ids = st.cache.ids from hids]
    exact hv.slotAvail x
  cases hkey : lk.1 with
  | none =>
      simp only [hkey]
      refine ⟨hlookupInv, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro key hk; simp at hk
      · intro key hk; simp at hk
      · intro h x; simp
  | some key =>
      simp only [hkey]
      have hgateFalse : ¬ (st.cache.enabled = false ∨
          keyCacheMaxLen < len) := by
        intro hg
        have hout := hgate hg
        have hout1 : lk.1 = none := by rw [show lk = keyCacheLookup st.cache bytes len from rfl, hout]
        rw [hout1] at hkey
        simp at hkey
      have hen : st.cache.enabled = true := by
        cases h : st.cache.enabled with
        | false => exact absurd (Or.inl h) hgateFalse
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hgateFalse (Or.inr hh)
        omega
      have hmem : key ∈ st.cache.ids := ((hhen hen hlenMax).1 key hkey).1
      have hlive : st.base.inv.heap.live key = true :=
        hv.cacheValid.live key hmem
      have hlookupBase : TinyInvariant S m0 { st with cache := lk.2 }.base :=
        hv.baseInv
      have hlookupCache : KeyCacheValid S lk.2 st.base.inv := by
        refine ⟨hvalid.single_len, hvalid.table_len, hvalid.slot_len,
          hvalid.bytes_len, hvalid.hash_bound, hvalid.misses_bound,
          hvalid.miss_disable, hvalid.torn_down_disabled, ?_, ?_, ?_,
          hvalid.multi_safe⟩
        · intro x
          exact hvalid.owned_bound x
        · intro x hx
          exact hvalid.err_disjoint x hx
        · intro x hx
          exact hvalid.live x hx
      have hvLookup : TinyCacheInvariant S m0 { st with cache := lk.2 } := by
        refine ⟨hlookupBase, hlookupCache, ?_⟩
        intro x
        show (slotIds st.base.items).occurs x + lk.2.ids.occurs x ≤
          st.base.inv.owned.occurs x
        rw [show lk.2.ids = st.cache.ids from hids]
        exact hv.slotAvail x
      have hret := tinyCacheRetain_invariant hvLookup hlive
      rcases hret with ⟨hretInv, hretCache, hretOwned, hretErr⟩
      refine ⟨hretInv, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simpa using hretErr
      · intro key' hk'
        simp at hk'
        subst hk'
        exact hmem
      · intro key' hk' x
        simp at hk'
        subst hk'
        simpa using hretOwned x
      · intro hnone
        simp at hnone

/-! ## Source `keycache_store` and its ownership frame -/

private theorem tinyKeyCacheStoreOld_single {kc : GlobalKeyCache}
    {b : UInt8} {rest : List UInt8} (hb : b.toNat < 128) :
    keyCacheStoreOld kc (b :: rest) 1 = kc.single.getD b.toNat none := by
  unfold keyCacheStoreOld
  simp [hb]

private theorem tinyKeyCacheStoreOld_table_le {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128)) :
    keyCacheStoreOld kc bytes len =
      (keyCacheTableCandidate kc bytes len).obj :=
  tinyKeyCacheStoreOld_eq_table hnotSingle

private theorem tinyKeyCache_avail_arith {O C O' C' d oldOcc : Nat}
    (hO : O' = O + d - oldOcc)
    (hC : C' = C - oldOcc + d)
    (hCO : C ≤ O) (hC'O' : C' ≤ O') (hpos : oldOcc ≤ C) :
    O' - C' = O - C := by
  omega

private theorem tinyKeyCacheOld_occurs_le {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {x : ObjId}
    (hsingleLen : kc.single.length = keyCacheSingleLen)
    (htableLen : kc.table.length = keyCacheSlots) :
    (keyCacheStoreOld kc bytes len).toList.occurs x ≤ kc.ids.occurs x := by
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hget := tinyKeyCacheStoreOld_single (kc := kc) (b := b)
      (rest := rest) hb
    rw [hget]
    have hbi : b.toNat < kc.single.length := by
      rw [hsingleLen]
      simpa [keyCacheSingleLen] using hb
    have hle := toList_occurs_filterMap_getD_le (f := id)
      (d := (none : Option ObjId)) (xs := kc.single)
      (i := b.toNat) (o := x) hbi
    have hle' : (kc.single.getD b.toNat none).toList.occurs x ≤
        (kc.single.filterMap id).occurs x := by simpa using hle
    have hids : kc.ids.occurs x =
        (kc.table.filterMap KeyCacheSlot.objId).occurs x +
          (kc.single.filterMap id).occurs x := by
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
      exact tinyKeyCache_occurs_append _ _ _
    rw [hids]
    omega
  · rw [tinyKeyCacheStoreOld_eq_table hsingle]
    have hidx := tinyKeyCacheTableCandidate_index_lt
      (kc := kc) (bytes := bytes) (len := len) htableLen
    let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
    have hle := toList_occurs_filterMap_getD_le
      (f := KeyCacheSlot.objId) (d := emptyKeyCacheSlot)
      (xs := kc.table) (i := idx) (o := x) hidx
    have hcand : keyCacheTableSlot kc idx =
        keyCacheTableCandidate kc bytes len := rfl
    have hle' : ((keyCacheTableCandidate kc bytes len).obj.toList).occurs x ≤
        (kc.table.filterMap KeyCacheSlot.objId).occurs x := by
      have hle2 := hle
      simp [keyCacheTableCandidate, keyCacheTableSlot, KeyCacheSlot.objId,
        idx] at hle2
      exact hle2
    have hids : kc.ids.occurs x =
        (kc.table.filterMap KeyCacheSlot.objId).occurs x +
          (kc.single.filterMap id).occurs x := by
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
      rw [tinyKeyCache_occurs_append]
    rw [hids]
    omega

private theorem tinyKeyCacheInv_release_err (s : Invocation) (o : ObjId) :
    (s.releaseOne o).err = s.err := rfl

theorem keyCacheStore_err_eq (kc : GlobalKeyCache) (inv : Invocation)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (keyCacheStore kc inv bytes len obj).2.err = inv.err := by
  unfold keyCacheStore keyCacheStoreTable
  repeat (first | split | rfl |
    simp [tinyKeyCache_retain_err, tinyKeyCacheInv_release_err])

theorem tinyCacheStore_invariant {S : Singletons} {m0 : Mem}
    {st : TinyCacheState} (hv : TinyCacheInvariant S m0 st)
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hlen : len ≤ bytes.length)
    (hlive : st.cache.enabled = true → len ≤ keyCacheMaxLen →
      st.base.inv.heap.live obj = true)
    (herrObj : st.cache.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ st.base.inv.errRefs) :
    TinyCacheInvariant S m0 (tinyCacheStore st bytes len obj) ∧
      (tinyCacheStore st bytes len obj).base.doc = st.base.doc ∧
      (tinyCacheStore st bytes len obj).base.mem = st.base.mem ∧
      (tinyCacheStore st bytes len obj).base.cur = st.base.cur ∧
      (tinyCacheStore st bytes len obj).base.items = st.base.items ∧
      (tinyCacheStore st bytes len obj).base.codes = st.base.codes ∧
      (tinyCacheStore st bytes len obj).base.inv.err = st.base.inv.err ∧
      (∀ x, (tinyCacheStore st bytes len obj).base.inv.owned.occurs x -
          (tinyCacheStore st bytes len obj).cache.ids.occurs x =
        st.base.inv.owned.occurs x - st.cache.ids.occurs x) := by
  let out := keyCacheStore st.cache st.base.inv bytes len obj
  have hpost := keyCacheStore_contract hv.cacheValid hlen hlive herrObj
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨hvalid, hms, hen, hmiss, htd, hslen, htlen, hgate, hsucc⟩
  have herr : out.2.err = st.base.inv.err :=
    keyCacheStore_err_eq st.cache st.base.inv bytes len obj
  have havl : ∀ x, out.2.owned.occurs x - out.1.ids.occurs x =
      st.base.inv.owned.occurs x - st.cache.ids.occurs x := by
    intro x
    by_cases hg : st.cache.enabled = false ∨ keyCacheMaxLen < len
    · have hout : out = (st.cache, st.base.inv) := hgate hg
      rw [hout]
    · have henT : st.cache.enabled = true := by
        cases h : st.cache.enabled with
        | false => exact absurd (Or.inl h) hg
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
        omega
      obtain ⟨_, _, hdedup, hother⟩ := hsucc henT hlenMax
      by_cases holdObj : keyCacheStoreOld st.cache bytes len = some obj
      · have hout : out = (st.cache, st.base.inv) := hdedup holdObj
        rw [hout]
      · obtain ⟨hocc, hshape, hcache⟩ := hother holdObj
        have hCO : st.cache.ids.occurs x ≤ st.base.inv.owned.occurs x :=
          hv.cacheValid.owned_bound x
        have hC'O' : out.1.ids.occurs x ≤ out.2.owned.occurs x :=
          hvalid.owned_bound x
        have hboundOld : out.2.owned.occurs x - out.1.ids.occurs x =
            st.base.inv.owned.occurs x - st.cache.ids.occurs x := by
          have hcDelta : out.1.ids.occurs x =
              st.cache.ids.occurs x -
                (keyCacheStoreOld st.cache bytes len).toList.occurs x +
                (if x = obj then 1 else 0) := by
            by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
                bytes = b :: rest ∧ b.toNat < 128
            · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
              have hc := hcache
              simp only [hb, if_pos] at hc
              rw [show out.1 = keyCacheSetSingle st.cache b.toNat obj from hc]
              have hget := tinyKeyCacheStoreOld_single (kc := st.cache)
                (b := b) (rest := rest) hb
              rw [hget]
              exact tinyKeyCacheSetSingle_ids_occurs hv.cacheValid.single_len
                (by simpa [keyCacheSingleLen] using hb)
            · have hc := hcache
              have hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
                  bytes = b :: rest ∧ b.toNat < 128) := hsingle
              have htableEq := tinyKeyCacheStoreOld_eq_table
                (kc := st.cache) (bytes := bytes) (len := len) hnotSingle
              have hout1 : out.1 =
                  keyCacheStoreTableUpdate st.cache bytes len obj := by
                cases len with
                | zero => simpa using hc
                | succ n =>
                    cases n with
                    | zero =>
                        cases bytes with
                        | nil => simpa using hc
                        | cons b rest =>
                            have hb : ¬ b.toNat < 128 := by
                              intro hb
                              exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
                            simpa [hb] using hc
                    | succ m => simpa using hc
              rw [hout1, htableEq]
              exact tinyKeyCacheStoreTableUpdate_ids_occurs
                hv.cacheValid.table_len
          have hoccx := hocc x
          cases hOld : keyCacheStoreOld st.cache bytes len with
          | none =>
              have hoccx' : out.2.owned.occurs x =
                  st.base.inv.owned.occurs x + (if x = obj then 1 else 0) := by
                simpa [hOld] using hoccx
              have hcDelta' : out.1.ids.occurs x =
                  st.cache.ids.occurs x + (if x = obj then 1 else 0) := by
                have h := hcDelta
                rw [hOld] at h
                simpa [List.occurs] using h
              have hEq : out.2.owned.occurs x - out.1.ids.occurs x =
                  st.base.inv.owned.occurs x - st.cache.ids.occurs x := by
                rw [hoccx', hcDelta']
                have hCO := hv.cacheValid.owned_bound x
                have hC'O := hvalid.owned_bound x
                omega
              exact hEq
          | some o =>
              have hoccx' : out.2.owned.occurs x =
                  st.base.inv.owned.occurs x + (if x = obj then 1 else 0) -
                    (if x = o then 1 else 0) := by
                simpa [hOld] using hoccx
              have hcDelta' : out.1.ids.occurs x =
                  st.cache.ids.occurs x - (if x = o then 1 else 0) +
                    (if x = obj then 1 else 0) := by
                have h := hcDelta
                rw [hOld] at h
                rw [tinyKeyCache_toList_some_occurs o x] at h
                simpa using h
              have hleOld := tinyKeyCacheOld_occurs_le (kc := st.cache)
                (bytes := bytes) (len := len) (x := x)
                hv.cacheValid.single_len hv.cacheValid.table_len
              have hpos : (if x = o then 1 else 0) ≤ st.cache.ids.occurs x := by
                have h := hleOld
                rw [hOld] at h
                rw [tinyKeyCache_toList_some_occurs o x] at h
                simpa using h
              have hEq : out.2.owned.occurs x - out.1.ids.occurs x =
                  st.base.inv.owned.occurs x - st.cache.ids.occurs x := by
                rw [hoccx', hcDelta']
                have hCO := hv.cacheValid.owned_bound x
                have hC'O := hvalid.owned_bound x
                omega
              exact hEq
        exact hboundOld
  -- Assemble the invariant.
  have hbaseInvNew : TinyInvariant S m0 { st.base with inv := out.2 } := by
    refine hv.baseInv.invFrame hms ?_ ?_
    · intro x
      have h1 := hv.slotAvail x
      have h2 : out.2.owned.occurs x - out.1.ids.occurs x =
          st.base.inv.owned.occurs x - st.cache.ids.occurs x := havl x
      have h3 := hvalid.owned_bound x
      have hslot : (slotIds st.base.items).occurs x ≤
          out.2.owned.occurs x - out.1.ids.occurs x := by
        rw [h2]
        omega
      omega
    · intro o ho
      have hEq : out.2.errRefs = st.base.inv.errRefs := by
        unfold Invocation.errRefs
        rw [herr]
      rw [hEq]
      exact hv.baseInv.slotErr o ho
  have hnewInv : TinyCacheInvariant S m0 (tinyCacheStore st bytes len obj) := by
    refine ⟨hbaseInvNew, hvalid, ?_⟩
    intro x
    have h1 := hv.slotAvail x
    have h2 : out.2.owned.occurs x - out.1.ids.occurs x =
        st.base.inv.owned.occurs x - st.cache.ids.occurs x := havl x
    have h3 := hvalid.owned_bound x
    have hslot : (slotIds st.base.items).occurs x ≤
        out.2.owned.occurs x - out.1.ids.occurs x := by
      rw [h2]
      omega
    show (slotIds st.base.items).occurs x + out.1.ids.occurs x ≤ out.2.owned.occurs x
    have h := Nat.add_le_add_right hslot (out.1.ids.occurs x)
    rw [Nat.sub_add_cancel h3] at h
    simpa [Nat.add_comm] using h
  refine ⟨hnewInv, rfl, rfl, rfl, rfl, rfl, herr, havl⟩

#print axioms tinyCacheBegin_invariant
#print axioms tinyCacheLookup_invariant
#print axioms tinyCacheRetain_invariant
#print axioms tinyCacheLookupRetain_invariant
#print axioms keyCacheStore_err_eq
#print axioms tinyCacheStore_invariant
#print axioms tinyKeyCacheMaxLen_eq

/-- Non-vacuity of the cache-paired invariant on the empty document arena and
the initial global key cache. -/
theorem witness_tinyCacheInvariant :
    TinyCacheInvariant tinySingletons (tinyDocArena []).2
      { base := tinyLiteralStart (tinyDocArena []).2 (tinyDocArena []).1 0
        cache := initialKeyCache } := by
  have hread : ∀ i, i < 0 → (tinyDocArena []).1.Readable (tinyDocArena []).2 i := by
    intro i hi; omega
  have hstart : TinyInvariant tinySingletons (tinyDocArena []).2
      (tinyLiteralStart (tinyDocArena []).2 (tinyDocArena []).1 0) :=
    tinyLiteralStart_invariant (tinyDocArena_wf []) hread
  refine ⟨hstart, initialKeyCache_valid tinySingletons hstart.multiSafe, ?_⟩
  intro x
  simp [tinyLiteralStart, tinyInitialInvocation, initialKeyCache,
    GlobalKeyCache.ids, GlobalKeyCache.singleIds, GlobalKeyCache.tableIds,
    KeyCacheSlot.objId, emptyKeyCacheSlot, slotIds, List.occurs]

#print axioms witness_tinyCacheInvariant

end Zjson.MemoryBridge
