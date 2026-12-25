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

/-! ## Key-cache content invariant (bytes to string code points) -/

/-- The structural content invariant for the shared key cache: every cached
object entry is a live CPython string cell whose code points are the cached
key bytes interpreted as ASCII/latin-1 scalar values.  Single-slot entries use
the one-byte index, and table slots use the stored length prefix. -/
def TinyKeyCacheContent (kc : GlobalKeyCache) (inv : Invocation) : Prop :=
  (∀ (b : Nat) (obj : ObjId), b < keyCacheSingleLen →
      kc.single.getD b none = some obj →
      ∃ ps : PyStr, CellIs inv obj (.str ps) ∧
        ps.codePoints = [b]) ∧
  (∀ slot ∈ kc.table, ∀ obj : ObjId, slot.obj = some obj →
      ∃ ps : PyStr, CellIs inv obj (.str ps) ∧
        ps.codePoints = (slot.bytes.take slot.len).map UInt8.toNat) ∧
  (∀ x : ObjId, kc.ids.occurs x ≤ 1)

/-- Content is invariant under changes that keep the cache tables intact. -/
theorem TinyKeyCacheContent.of_single_table_eq {kc kc' : GlobalKeyCache}
    {inv : Invocation} (hc : TinyKeyCacheContent kc inv)
    (hs : kc'.single = kc.single) (ht : kc'.table = kc.table) :
    TinyKeyCacheContent kc' inv := by
  refine ⟨?_, ?_, ?_⟩
  · intro b obj hb hget
    rw [hs] at hget
    exact hc.1 b obj hb hget
  · intro slot hm obj hobj
    rw [ht] at hm
    exact hc.2.1 slot hm obj hobj
  · intro x
    have hids : kc'.ids = kc.ids := by
      simp [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
        GlobalKeyCache.singleIds, hs, ht]
    rw [hids]
    exact hc.2.2 x

/-- Content is preserved whenever every existing heap cell keeps its payload
object (with a possibly modified reference count). -/
theorem TinyKeyCacheContent.heap_preserved {kc : GlobalKeyCache}
    {inv inv' : Invocation} (hc : TinyKeyCacheContent kc inv)
    (hpres : ∀ (x : ObjId) (c : HeapObject),
      inv.heap.lookup x = some c →
        ∃ c' : HeapObject, inv'.heap.lookup x = some c' ∧ c'.obj = c.obj) :
    TinyKeyCacheContent kc inv' := by
  refine ⟨?_, ?_, ?_⟩
  · intro b obj hb hget
    obtain ⟨ps, hcell, hcp⟩ := hc.1 b obj hb hget
    rcases hcell with ⟨c, hlook, hobj⟩
    rcases hpres obj c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨ps, ⟨c', hlook', by rw [hobj']; exact hobj⟩, hcp⟩
  · intro slot hm obj hobj
    obtain ⟨ps, hcell, hcp⟩ := hc.2.1 slot hm obj hobj
    rcases hcell with ⟨c, hlook, hobjc⟩
    rcases hpres obj c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨ps, ⟨c', hlook', by rw [hobj']; exact hobjc⟩, hcp⟩
  · exact hc.2.2

private theorem getD_replicate_none {α : Type} (n b : Nat)
    (d : Option α) (hb : b < n) :
    (List.replicate n (none : Option α)).getD b d = none := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
      cases b with
      | zero => simp [List.replicate]
      | succ b' =>
          rw [List.replicate_succ]
          simp only [List.getD]
          exact ih b' (by omega)

/-- The initial cache satisfies the content invariant vacuously. -/
theorem initialKeyCache_content (inv : Invocation) :
    TinyKeyCacheContent initialKeyCache inv := by
  refine ⟨?_, ?_, ?_⟩
  · intro b obj hb hget
    have hget' : initialKeyCache.single.getD b none = none := by
      unfold initialKeyCache
      exact getD_replicate_none keyCacheSingleLen b none hb
    rw [hget'] at hget
    cases hget
  · intro slot hm obj hobj
    unfold initialKeyCache at hm
    rw [List.mem_replicate] at hm
    obtain ⟨-, hEq⟩ := hm
    rw [hEq] at hobj
    simp [emptyKeyCacheSlot] at hobj
  · intro x
    have hrep0 : ∀ n, List.filterMap KeyCacheSlot.objId
        (List.replicate n emptyKeyCacheSlot) = [] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [List.replicate_succ]
          simp [KeyCacheSlot.objId, emptyKeyCacheSlot, ih]
    have hrep := hrep0 keyCacheSlots
    simp [initialKeyCache, GlobalKeyCache.ids, GlobalKeyCache.tableIds,
      GlobalKeyCache.singleIds, hrep, List.occurs]

private theorem keyCacheTableCandidate_mem_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheTableCandidate kc bytes len ∈ kc.table := by
  unfold keyCacheTableCandidate keyCacheTableSlot
  apply list_getD_mem
  rw [htable]
  exact keyCacheSlotOfHash_lt _

/-- A successful cache lookup returns a string object whose code points are
the requested prefix bytes. -/
theorem keyCacheLookup_content {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hc : TinyKeyCacheContent kc inv)
    (hlen : len ≤ bytes.length)
    (hlook : (keyCacheLookup kc bytes len).1 = some obj) :
    ∃ ps : PyStr, CellIs inv obj (.str ps) ∧
      ps.codePoints = (bytes.take len).map UInt8.toNat := by
  have htable := hv.table_len
  have hbytes := hv.bytes_len
  have hsingle := hv.single_len
  unfold keyCacheLookup at hlook
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · rw [if_pos hgate] at hlook
    simp at hlook
  · rw [if_neg hgate] at hlook
    have hen : kc.enabled = true := by
      cases h : kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun hh => hgate (Or.inr hh)
      omega
    by_cases hsingleCase : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128
    · rcases hsingleCase with ⟨rfl, b, rest, rfl, hb⟩
      simp only at hlook
      rw [if_pos hb] at hlook
      cases hslot : kc.single.getD b.toNat none with
      | none =>
          rw [hslot] at hlook
          simp at hlook
      | some found =>
          rw [hslot] at hlook
          simp at hlook
          have hfound : found = obj := by simpa using hlook
          subst obj
          obtain ⟨ps, hcell, hcp⟩ := hc.1 b.toNat found
            (by simpa [keyCacheSingleLen] using hb) hslot
          refine ⟨ps, hcell, ?_⟩
          rw [hcp]
          simp
    · have hlook' : (keyCacheLookupTable kc bytes len).1 = some obj := by
        cases len with
        | zero => simpa using hlook
        | succ n =>
            cases n with
            | zero =>
                cases bytes with
                | nil => simpa using hlook
                | cons b rest =>
                    have hb : ¬ b.toNat < 128 := by
                      intro hb
                      exact hsingleCase ⟨rfl, b, rest, rfl, hb⟩
                    simpa [hb] using hlook
            | succ m => simpa using hlook
      unfold keyCacheLookupTable at hlook'
      dsimp only at hlook'
      cases hobj : (keyCacheTableCandidate kc bytes len).obj with
      | none => rw [hobj] at hlook'; simp at hlook'
      | some found =>
          rw [hobj] at hlook'
          simp only at hlook'
          by_cases hcond : (keyCacheTableCandidate kc bytes len).hash =
              keyCacheHash bytes len ∧
              (keyCacheTableCandidate kc bytes len).len = len ∧
              keyCachePrefixMatches
                (keyCacheTableCandidate kc bytes len).bytes bytes len = true
          · rw [if_pos hcond] at hlook'
            simp at hlook'
            subst obj
            have hmem := keyCacheTableCandidate_mem_local
              (kc := kc) (bytes := bytes) (len := len) htable
            obtain ⟨ps, hcell, hcp⟩ := hc.2.1 _ hmem found hobj
            have hbytesLen : (keyCacheTableCandidate kc bytes len).bytes.length =
                keyCacheMaxLen := hbytes _ hmem
            have hlenStored : len ≤
                (keyCacheTableCandidate kc bytes len).bytes.length := by
              rw [hbytesLen]; exact hlenMax
            have hpref := (keyCachePrefixMatches_eq_true_iff _ bytes len
              hlenStored hlen).mp hcond.2.2
            refine ⟨ps, hcell, ?_⟩
            rw [hcp, hcond.2.1, hpref]
          · rw [if_neg hcond] at hlook'
            simp at hlook'

private theorem keyCacheSetAt_mem_self {α : Type} (xs : List α) (i : Nat)
    (v : α) (hi : i < xs.length) : v ∈ keyCacheSetAt xs i v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      cases i with
      | zero => simp [keyCacheSetAt]
      | succ n =>
          have hn : n < rest.length := by simpa using hi
          simp only [keyCacheSetAt, List.mem_cons]
          exact Or.inr (ih n hn)

private theorem keyCacheSetAt_getD_of_ne {α : Type} (xs : List α)
    (i j : Nat) (v d : α) (hij : j ≠ i) :
    (keyCacheSetAt xs i v).getD j d = xs.getD j d := by
  induction xs generalizing i j with
  | nil => cases i <;> cases j <;> rfl
  | cons a rest ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ n => simp [keyCacheSetAt, List.getD]
      | succ i' =>
          cases j with
          | zero => simp [keyCacheSetAt, List.getD]
          | succ j' =>
              have hij' : j' ≠ i' := by intro h; apply hij; rw [h]
              simp only [keyCacheSetAt, List.getD]
              exact ih i' j' hij'

private theorem Heap.lookup_modify_obj_surviving {h : Heap} {o x : ObjId}
    {f : HeapObject → HeapObject} {c' : HeapObject}
    (hf : ∀ c : HeapObject, (f c).obj = c.obj)
    (hx : (h.modify o f).lookup x = some c') :
    ∃ c : HeapObject, h.lookup x = some c ∧ c'.obj = c.obj := by
  cases hl : h.lookup x with
  | none =>
      rw [Heap.lookup_modify_map, hl] at hx
      simp at hx
  | some c =>
      rw [Heap.lookup_modify_map_some h o f hl] at hx
      have hEq : c' = (if x = o then f c else c) := (Option.some.inj hx).symm
      refine ⟨c, rfl, ?_⟩
      rw [hEq]
      by_cases hxo : x = o
      · subst x
        simpa using hf c
      · simp [hxo]

private theorem Heap.lookup_dropEdge_surviving {h : Heap} {o x : ObjId}
    {c' : HeapObject}
    (hx : (h.dropEdge o).lookup x = some c') :
    ∃ c : HeapObject, h.lookup x = some c ∧ c'.obj = c.obj := by
  by_cases hxo : x = o
  · subst x
    unfold Heap.dropEdge at hx
    cases hl : h.lookup o with
    | none =>
        rw [hl] at hx
        dsimp only at hx
        rw [hl] at hx
        cases hx
    | some e =>
        rw [hl] at hx
        dsimp only at hx
        by_cases himm : e.immortal = true
        · rw [if_pos himm] at hx
          have hce : c' = e := by
            rw [hl] at hx
            exact (Option.some.inj hx).symm
          subst c'
          exact ⟨e, rfl, rfl⟩
        · rw [if_neg himm] at hx
          by_cases hle : e.refcnt ≤ 1
          · rw [if_pos hle] at hx
            rw [Heap.lookup_eraseId_self] at hx
            cases hx
          · rw [if_neg hle] at hx
            unfold Heap.decRef at hx
            rw [Heap.lookup_modify_map_some h o
              (fun e => { e with refcnt := e.refcnt - 1 }) hl] at hx
            have hce : c' = { e with refcnt := e.refcnt - 1 } := by
              have hEq := (Option.some.inj hx).symm
              simpa using hEq
            subst c'
            exact ⟨e, rfl, rfl⟩
  · have heq : (h.dropEdge o).lookup x = h.lookup x :=
      Heap.lookup_dropEdge_of_ne h hxo
    rw [heq] at hx
    exact ⟨c', hx, rfl⟩

private theorem Invocation.retainCachedModel_lookup_surviving {s : Invocation}
    {o x : ObjId} {c' : HeapObject}
    (hx : (s.retainCachedModel o).heap.lookup x = some c') :
    ∃ c : HeapObject, s.heap.lookup x = some c ∧ c'.obj = c.obj := by
  unfold Invocation.retainCachedModel at hx
  cases hl : s.heap.lookup o with
  | none => rw [hl] at hx; exact ⟨c', hx, rfl⟩
  | some e =>
      rw [hl] at hx
      dsimp only at hx
      by_cases himm : e.immortal = true
      · rw [if_pos himm] at hx
        have hx' : s.heap.lookup x = some c' := by simpa using hx
        exact ⟨c', hx', rfl⟩
      · rw [if_neg himm] at hx
        unfold Invocation.acquire at hx
        exact Heap.lookup_modify_obj_surviving (h := s.heap) (o := o) (x := x)
          (f := fun c => { c with refcnt := c.refcnt + 1 }) (fun c => rfl)
          (by simpa [Heap.incRef] using hx)

private theorem Invocation.retainCachedModel_lookup_self {s : Invocation}
    {o : ObjId} {c : HeapObject} (hlook : s.heap.lookup o = some c) :
    ∃ c' : HeapObject,
      (s.retainCachedModel o).heap.lookup o = some c' ∧ c'.obj = c.obj := by
  unfold Invocation.retainCachedModel
  rw [hlook]
  dsimp only
  by_cases himm : c.immortal = true
  · rw [if_pos himm]
    exact ⟨c, hlook, rfl⟩
  · rw [if_neg himm]
    unfold Invocation.acquire
    rw [Heap.lookup_incRef_map_some s.heap o o hlook]
    refine ⟨{ c with refcnt := c.refcnt + 1 }, ?_, rfl⟩
    simp

private theorem keyCacheStoreTable_lookup_surviving {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj x : ObjId}
    {c' : HeapObject}
    (hx : (keyCacheStoreTable kc inv bytes len obj).2.heap.lookup x = some c') :
    ∃ c : HeapObject, inv.heap.lookup x = some c ∧ c'.obj = c.obj := by
  unfold keyCacheStoreTable at hx
  dsimp only at hx
  by_cases hsame : (keyCacheTableCandidate kc bytes len).obj = some obj
  · rw [if_pos hsame] at hx
    exact ⟨c', hx, rfl⟩
  · rw [if_neg hsame] at hx
    dsimp only at hx
    cases hold : (keyCacheTableCandidate kc bytes len).obj with
    | none =>
        simp only [hold] at hx
        exact Invocation.retainCachedModel_lookup_surviving hx
    | some o =>
        simp only [hold] at hx
        obtain ⟨c1, h1, hobj1⟩ := Heap.lookup_dropEdge_surviving
          (h := (inv.retainCachedModel obj).heap) (o := o) (x := x) (c' := c')
          (by simpa [Invocation.releaseOne] using hx)
        obtain ⟨c0, h0, hobj0⟩ :=
          Invocation.retainCachedModel_lookup_surviving (s := inv) (o := obj)
            (x := x) (c' := c1) h1
        exact ⟨c0, h0, hobj1.trans hobj0⟩

private theorem keyCacheStoreTable_lookup_self {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    {c : HeapObject} (hlook : inv.heap.lookup obj = some c) :
    ∃ c' : HeapObject,
      (keyCacheStoreTable kc inv bytes len obj).2.heap.lookup obj = some c' ∧
        c'.obj = c.obj := by
  unfold keyCacheStoreTable
  dsimp only
  by_cases hsame : (keyCacheTableCandidate kc bytes len).obj = some obj
  · rw [if_pos hsame]
    exact ⟨c, hlook, rfl⟩
  · rw [if_neg hsame]
    dsimp only
    cases hold : (keyCacheTableCandidate kc bytes len).obj with
    | none =>
        simp only [hold]
        exact Invocation.retainCachedModel_lookup_self hlook
    | some o =>
        simp only [hold]
        have hne : o ≠ obj := by
          intro hEq
          apply hsame
          rw [hold, hEq]
        have h1 := Invocation.retainCachedModel_lookup_self hlook
        rcases h1 with ⟨c1, hlook1, hobj1⟩
        have hdrop : ((inv.retainCachedModel obj).releaseOne o).heap.lookup obj =
            (inv.retainCachedModel obj).heap.lookup obj := by
          unfold Invocation.releaseOne
          exact Heap.lookup_dropEdge_of_ne _ (by intro h; exact hne h.symm)
        refine ⟨c1, ?_, hobj1⟩
        rw [hdrop]
        exact hlook1

/-- Any cell that survives a cache store keeps its payload object. -/
theorem keyCacheStore_lookup_surviving {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj x : ObjId}
    {c' : HeapObject}
    (hx : (keyCacheStore kc inv bytes len obj).2.heap.lookup x = some c') :
    ∃ c : HeapObject, inv.heap.lookup x = some c ∧ c'.obj = c.obj := by
  unfold keyCacheStore at hx
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · rw [if_pos hgate] at hx
    exact ⟨c', hx, rfl⟩
  · rw [if_neg hgate] at hx
    cases len with
    | zero =>
        dsimp only at hx
        exact keyCacheStoreTable_lookup_surviving hx
    | succ n =>
        cases n with
        | zero =>
            cases bytes with
            | nil =>
                dsimp only at hx
                exact keyCacheStoreTable_lookup_surviving hx
            | cons b rest =>
                simp only [Nat.zero_add] at hx
                by_cases hb : b.toNat < 128
                · rw [if_pos hb] at hx
                  by_cases holdEq : kc.single.getD b.toNat none = some obj
                  · rw [if_pos holdEq] at hx
                    exact ⟨c', hx, rfl⟩
                  · rw [if_neg holdEq] at hx
                    cases hold : kc.single.getD b.toNat none with
                    | none =>
                        simp only [hold] at hx
                        exact Invocation.retainCachedModel_lookup_surviving hx
                    | some o =>
                        simp only [hold] at hx
                        obtain ⟨c1, h1, hobj1⟩ := Heap.lookup_dropEdge_surviving
                          (h := (inv.retainCachedModel obj).heap) (o := o)
                          (x := x) (c' := c')
                          (by simpa [Invocation.releaseOne] using hx)
                        obtain ⟨c0, h0, hobj0⟩ :=
                          Invocation.retainCachedModel_lookup_surviving
                            (s := inv) (o := obj) (x := x) (c' := c1) h1
                        exact ⟨c0, h0, hobj1.trans hobj0⟩
                · simp only [hb] at hx
                  exact keyCacheStoreTable_lookup_surviving hx
        | succ m =>
            dsimp only at hx
            exact keyCacheStoreTable_lookup_surviving hx

/-- A store never changes the payload object of the stored key cell itself. -/
theorem keyCacheStore_lookup_self {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    {c : HeapObject} (hlook : inv.heap.lookup obj = some c) :
    ∃ c' : HeapObject,
      (keyCacheStore kc inv bytes len obj).2.heap.lookup obj = some c' ∧
        c'.obj = c.obj := by
  unfold keyCacheStore
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · rw [if_pos hgate]
    exact ⟨c, hlook, rfl⟩
  · rw [if_neg hgate]
    cases len with
    | zero =>
        dsimp only
        exact keyCacheStoreTable_lookup_self hlook
    | succ n =>
        cases n with
        | zero =>
            cases bytes with
            | nil =>
                dsimp only
                exact keyCacheStoreTable_lookup_self hlook
            | cons b rest =>
                simp only [Nat.zero_add]
                by_cases hb : b.toNat < 128
                · rw [if_pos hb]
                  by_cases holdEq : kc.single.getD b.toNat none = some obj
                  · rw [if_pos holdEq]
                    exact ⟨c, hlook, rfl⟩
                  · rw [if_neg holdEq]
                    cases hold : kc.single.getD b.toNat none with
                    | none =>
                        simp only [hold]
                        exact Invocation.retainCachedModel_lookup_self hlook
                    | some o =>
                        simp only [hold]
                        have hne : o ≠ obj := by
                          intro hEq
                          apply holdEq
                          rw [hold, hEq]
                        have h1 := Invocation.retainCachedModel_lookup_self hlook
                        rcases h1 with ⟨c1, hlook1, hobj1⟩
                        have hdrop :
                            ((inv.retainCachedModel obj).releaseOne o).heap.lookup obj =
                              (inv.retainCachedModel obj).heap.lookup obj := by
                          unfold Invocation.releaseOne
                          exact Heap.lookup_dropEdge_of_ne _ (by intro h; exact hne h.symm)
                        refine ⟨c1, ?_, hobj1⟩
                        rw [hdrop]
                        exact hlook1
                · simp only [hb]
                  exact keyCacheStoreTable_lookup_self hlook
        | succ m =>
            dsimp only
            exact keyCacheStoreTable_lookup_self hlook

/-- The stored key cell keeps its string payload across a store. -/
theorem keyCacheStore_cellIs {kc : GlobalKeyCache} {inv : Invocation}
    {bytes : List UInt8} {len : Nat} {obj : ObjId} {ps : PyStr}
    (hcell : CellIs inv obj (.str ps)) :
    CellIs (keyCacheStore kc inv bytes len obj).2 obj (.str ps) := by
  obtain ⟨c, hlook, hobj⟩ := hcell
  obtain ⟨c', hlook', hobj'⟩ := keyCacheStore_lookup_self hlook
  exact ⟨c', hlook', by rw [hobj']; exact hobj⟩

private theorem mem_ids_of_single_getD {kc : GlobalKeyCache} {j : Nat}
    {x : ObjId} (hlen : kc.single.length = keyCacheSingleLen)
    (hj : j < keyCacheSingleLen)
    (hget : kc.single.getD j none = some x) : x ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
  apply List.mem_append.mpr
  right
  have hm : kc.single.getD j none ∈ kc.single :=
    list_getD_mem (i := j) (d := none) (by rw [hlen]; exact hj)
  rw [hget] at hm
  exact List.mem_filterMap.mpr ⟨some x, hm, rfl⟩

private theorem mem_ids_of_table {kc : GlobalKeyCache} {slot : KeyCacheSlot}
    {x : ObjId} (hmem : slot ∈ kc.table) (hobj : slot.obj = some x) :
    x ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
  apply List.mem_append.mpr
  left
  exact List.mem_filterMap.mpr ⟨slot, hmem, by simpa [KeyCacheSlot.objId] using hobj⟩

/-- A cache store preserves the bytes-to-code-points content invariant when the
stored object is a fresh string cell whose code points match the stored prefix. -/
theorem keyCacheStore_content {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hc : TinyKeyCacheContent kc inv)
    (hlen : len ≤ bytes.length)
    (hfresh : obj ∉ kc.ids)
    (hlive : kc.enabled = true → len ≤ keyCacheMaxLen →
      inv.heap.live obj = true)
    (herrObj : kc.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ inv.errRefs)
    (hcell : ∃ ps : PyStr, CellIs inv obj (.str ps) ∧
      ps.codePoints = (bytes.take len).map UInt8.toNat) :
    TinyKeyCacheContent (keyCacheStore kc inv bytes len obj).1
      (keyCacheStore kc inv bytes len obj).2 := by
  let out := keyCacheStore kc inv bytes len obj
  obtain ⟨ps0, hcell0, hcp0⟩ := hcell
  have hpost := keyCacheStore_contract (S := S) (kc := kc) (inv := inv)
    (bytes := bytes) (len := len) (obj := obj) hv hlen hlive herrObj
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨hvalid, hms, henEq, hmiss, htd, hslen, htlen,
    hgatePost, henabledPost⟩
  have hcellOut : CellIs out.2 obj (.str ps0) :=
    keyCacheStore_cellIs (kc := kc) (inv := inv) (bytes := bytes)
      (len := len) (obj := obj) (ps := ps0) hcell0
  have cell_of_old_mem : ∀ (x : ObjId) (ps : PyStr),
      x ∈ out.1.ids → CellIs inv x (.str ps) →
      CellIs out.2 x (.str ps) := by
    intro x ps hmem hcOld
    rcases hcOld with ⟨c0, hlook0, hobj0⟩
    have hliveX := hvalid.live x hmem
    unfold Heap.live at hliveX
    cases hlookNew : out.2.heap.lookup x with
    | none => rw [hlookNew] at hliveX; cases hliveX
    | some c' =>
        obtain ⟨c1, hloc1, hobj1⟩ :=
          keyCacheStore_lookup_surviving (kc := kc) (inv := inv)
            (bytes := bytes) (len := len) (obj := obj) (x := x)
            (c' := c') hlookNew
        have hEq : c1 = c0 := by
          rw [hloc1] at hlook0
          exact Option.some.inj hlook0
        exact ⟨c', hlookNew, by rw [hobj1, hEq, hobj0]⟩
  change TinyKeyCacheContent out.1 out.2
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · have hout := hgatePost hgate
    rw [show out = (kc, inv) from hout]
    exact hc
  · have hen : kc.enabled = true := by
      cases h : kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun hh => hgate (Or.inr hh)
      omega
    rcases henabledPost hen hlenMax with ⟨-, -, hsamePost, hnotSamePost⟩
    by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128
    · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
      have hbi : b.toNat < kc.single.length := by
        rw [hv.single_len]
        simpa [keyCacheSingleLen] using hb
      have hOldNe : keyCacheStoreOld kc (b :: rest) 1 ≠ some obj := by
        rw [tinyKeyCacheStoreOld_single hb]
        intro hEq
        have hmem : obj ∈ kc.ids :=
          mem_ids_of_single_getD (kc := kc) (j := b.toNat) (x := obj)
            hv.single_len (by simpa [keyCacheSingleLen] using hb) hEq
        exact hfresh hmem
      have hstore := hnotSamePost hOldNe
      rcases hstore with ⟨_, _, hout1⟩
      have hout1' : out.1 = keyCacheSetSingle kc b.toNat obj := by
        have h := hout1
        simp only [hb, if_pos hb] at h
        exact h
      have hOldNot : kc.single.getD b.toNat none ≠ some obj := by
        intro hEq
        apply hOldNe
        rw [tinyKeyCacheStoreOld_single hb]
        exact hEq
      refine ⟨?_, ?_, ?_⟩
      · intro j x hj hget
        by_cases hjb : j = b.toNat
        · subst j
          have hself : (keyCacheSetAt kc.single b.toNat (some obj)).getD
              b.toNat none = some obj :=
            keyCacheSetAt_getD_self kc.single b.toNat (some obj) none hbi
          have hget' : (keyCacheSetAt kc.single b.toNat (some obj)).getD
              b.toNat none = some x := by
            have h := hget
            rw [hout1'] at h
            simpa [keyCacheSetSingle] using h
          rw [hself] at hget'
          have hx : x = obj := (Option.some.inj hget').symm
          subst x
          refine ⟨ps0, hcellOut, ?_⟩
          rw [hcp0]
          simp
        · have hget' : (keyCacheSetAt kc.single b.toNat (some obj)).getD
              j none = some x := by
            have h := hget
            rw [hout1'] at h
            simpa [keyCacheSetSingle] using h
          have hgetOld : kc.single.getD j none = some x := by
            rw [keyCacheSetAt_getD_of_ne kc.single b.toNat j (some obj) none hjb]
              at hget'
            exact hget'
          obtain ⟨ps, hcellOld, hcp⟩ := hc.1 j x hj hgetOld
          have hlenOut : (keyCacheSetSingle kc b.toNat obj).single.length =
              keyCacheSingleLen := by
            simp [keyCacheSetSingle, keyCacheSetAt_length, hv.single_len]
          have hgetOut : (keyCacheSetSingle kc b.toNat obj).single.getD
              j none = some x := by
            have h := hget
            rw [hout1'] at h
            exact h
          have hmemOut : x ∈ (keyCacheSetSingle kc b.toNat obj).ids :=
            mem_ids_of_single_getD hlenOut hj hgetOut
          have hxid : x ∈ out.1.ids := by
            rw [hout1']
            exact hmemOut
          exact ⟨ps, cell_of_old_mem x ps hxid hcellOld, hcp⟩
      · intro slot hm x hobj
        have hmOut : slot ∈ (keyCacheSetSingle kc b.toNat obj).table := by
          have h := hm
          rw [hout1'] at h
          simpa [keyCacheSetSingle] using h
        have hmOld : slot ∈ kc.table := by
          simpa [keyCacheSetSingle] using hmOut
        obtain ⟨ps, hcellOld, hcp⟩ := hc.2.1 slot hmOld x hobj
        have hmemOut : x ∈ (keyCacheSetSingle kc b.toNat obj).ids :=
          mem_ids_of_table (kc := keyCacheSetSingle kc b.toNat obj) hmOut hobj
        have hxid : x ∈ out.1.ids := by
          rw [hout1']
          exact hmemOut
        exact ⟨ps, cell_of_old_mem x ps hxid hcellOld, hcp⟩
      · intro x
        have hocc := keyCache_single_update_ids_occurs (kc := kc)
          (b := b.toNat) (obj := obj) (o := x) hv.single_len
          (by simpa [keyCacheSingleLen] using hb)
        have hxocc : out.1.ids.occurs x =
            kc.ids.occurs x -
              (kc.single.getD b.toNat none).toList.occurs x +
              (if x = obj then 1 else 0) := by
          rw [hout1']
          exact hocc
        rw [hxocc]
        by_cases hx : x = obj
        · subst x
          have hz : kc.ids.occurs obj = 0 :=
            List.occurs_eq_zero_of_not_mem hfresh
          have hOldOcc : (kc.single.getD b.toNat none).toList.occurs obj = 0 := by
            cases h : kc.single.getD b.toNat none with
            | none => rfl
            | some y =>
                have hy : y ≠ obj := by
                  intro hEq
                  apply hOldNot
                  rw [h, hEq]
                simp [List.occurs, hy]
          have hif : (if obj = obj then (1 : Nat) else 0) = 1 := by simp
          rw [hif, hz, hOldOcc]
          omega
        · have hif : (if x = obj then (1 : Nat) else 0) = 0 := if_neg hx
          rw [hif]
          have hle := hc.2.2 x
          omega
    · have hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128) := hsingle
      have hOldNe : keyCacheStoreOld kc bytes len ≠ some obj := by
        rw [tinyKeyCacheStoreOld_eq_table hnotSingle]
        intro hEq
        have hidx : keyCacheSlotOfHash (keyCacheHash bytes len) < kc.table.length := by
          rw [hv.table_len]
          exact keyCacheSlotOfHash_lt _
        have hm : keyCacheTableCandidate kc bytes len ∈ kc.table := by
          unfold keyCacheTableCandidate keyCacheTableSlot
          exact list_getD_mem hidx
        have hmem : obj ∈ kc.ids := by
          apply mem_ids_of_table (kc := kc) hm
          simpa [keyCacheTableCandidate, keyCacheTableSlot] using hEq
        exact hfresh hmem
      have hstore := hnotSamePost hOldNe
      rcases hstore with ⟨_, _, hout1⟩
      have hout1' : out.1 = keyCacheStoreTableUpdate kc bytes len obj := by
        have h := hout1
        -- reduce the `len, bytes` match on the non-single branches
        cases len with
        | zero => simpa using h
        | succ n =>
            cases n with
            | zero =>
                cases bytes with
                | nil => simpa using h
                | cons b rest =>
                    have hb : ¬ b.toNat < 128 := by
                      intro hb
                      exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
                    simpa [hb] using h
            | succ m => simpa using h
      have hOldNot : (keyCacheTableCandidate kc bytes len).obj ≠ some obj := by
        intro hEq
        apply hOldNe
        rw [tinyKeyCacheStoreOld_eq_table hnotSingle]
        exact hEq
      let idx := keyCacheSlotOfHash (keyCacheHash bytes len)
      let slotOld := keyCacheTableSlot kc idx
      let newSlot : KeyCacheSlot :=
        { obj := some obj, len := len, hash := keyCacheHash bytes len,
          bytes := bytes.take len ++ slotOld.bytes.drop len }
      have hidxLt : idx < kc.table.length := by
        rw [hv.table_len]
        exact keyCacheSlotOfHash_lt _
      have htableEq : (keyCacheStoreTableUpdate kc bytes len obj).table =
          keyCacheSetAt kc.table idx newSlot := by
        rw [keyCacheStoreTableUpdate]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · intro j x hj hget
        have hgetOld : kc.single.getD j none = some x := by
          have h := hget
          rw [hout1'] at h
          simpa [keyCacheStoreTableUpdate, keyCacheSetTableSlot] using h
        obtain ⟨ps, hcellOld, hcp⟩ := hc.1 j x hj hgetOld
        have hgetOut : kc.single.getD j none = some x := hgetOld
        have hmemOut : x ∈ (keyCacheStoreTableUpdate kc bytes len obj).ids := by
          apply mem_ids_of_single_getD
            (kc := keyCacheStoreTableUpdate kc bytes len obj)
          · simp [keyCacheStoreTableUpdate, keyCacheSetTableSlot, hv.single_len]
          · exact hj
          · exact hgetOut
        have hxid : x ∈ out.1.ids := by
          rw [hout1']
          exact hmemOut
        exact ⟨ps, cell_of_old_mem x ps hxid hcellOld, hcp⟩
      · intro slot hm x hobj
        have hmNew : slot ∈ (keyCacheStoreTableUpdate kc bytes len obj).table := by
          have h := hm
          rw [hout1'] at h
          exact h
        have hmSet : slot ∈ keyCacheSetAt kc.table idx newSlot := by
          rw [htableEq] at hmNew
          exact hmNew
        rcases keyCacheSetAt_mem hmSet with hslot | hslotOld
        · subst slot
          have hobjNew : (newSlot.obj) = some x := by
            simpa [newSlot] using hobj
          simp only [newSlot] at hobjNew
          have hx : x = obj := (Option.some.inj hobjNew).symm
          subst x
          refine ⟨ps0, hcellOut, ?_⟩
          rw [hcp0]
          have hlenList : (bytes.take len).length = len := by
            rw [List.length_take, Nat.min_eq_left hlen]
          have htake : ((bytes.take len ++ slotOld.bytes.drop len).take len) =
              bytes.take len := by
            rw [List.take_append_of_le_length (by omega)]
            rw [List.take_of_length_le (by omega)]
          simp [newSlot, htake]
        · obtain ⟨ps, hcellOld, hcp⟩ := hc.2.1 slot hslotOld x hobj
          have hmemOut : x ∈ (keyCacheStoreTableUpdate kc bytes len obj).ids := by
            apply mem_ids_of_table (kc := keyCacheStoreTableUpdate kc bytes len obj)
            · exact hmNew
            · exact hobj
          have hxid : x ∈ out.1.ids := by
            rw [hout1']
            exact hmemOut
          exact ⟨ps, cell_of_old_mem x ps hxid hcellOld, hcp⟩
      · intro x
        have hocc := keyCache_table_update_ids_occurs (kc := kc)
          (bytes := bytes) (len := len) (obj := obj) (o := x) hv.table_len
        have hxocc : out.1.ids.occurs x =
            kc.ids.occurs x -
              (keyCacheTableCandidate kc bytes len).obj.toList.occurs x +
              (if x = obj then 1 else 0) := by
          rw [hout1']
          exact hocc
        rw [hxocc]
        by_cases hx : x = obj
        · subst x
          have hz : kc.ids.occurs obj = 0 :=
            List.occurs_eq_zero_of_not_mem hfresh
          have hOldOcc :
              (keyCacheTableCandidate kc bytes len).obj.toList.occurs obj = 0 := by
            cases h : (keyCacheTableCandidate kc bytes len).obj with
            | none => rfl
            | some y =>
                have hy : y ≠ obj := by
                  intro hEq
                  apply hOldNot
                  rw [h, hEq]
                simp [List.occurs, hy]
          have hif : (if obj = obj then (1 : Nat) else 0) = 1 := by simp
          rw [hif, hz, hOldOcc]
          omega
        · have hif : (if x = obj then (1 : Nat) else 0) = 0 := if_neg hx
          rw [hif]
          have hle := hc.2.2 x
          omega

private theorem mem_filterMap_setAt_some {α β : Type} {f : α → Option β}
    {xs : List α} {i : Nat} {v : α} {y : β}
    (h : y ∈ (keyCacheSetAt xs i v).filterMap f) :
    y ∈ xs.filterMap f ∨ y ∈ (f v).toList := by
  induction xs generalizing i with
  | nil => cases i <;> simp [keyCacheSetAt] at h
  | cons a rest ih =>
      cases i with
      | zero =>
          simp only [keyCacheSetAt] at h
          obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp h
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact Or.inr (by rw [hfz]; simp)
          · exact Or.inl (List.mem_filterMap.mpr
              ⟨z, List.mem_cons_of_mem a hzr, hfz⟩)
      | succ n =>
          simp only [keyCacheSetAt] at h
          obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp h
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact Or.inl (List.mem_filterMap.mpr
              ⟨z, List.mem_cons.mpr (Or.inl rfl), hfz⟩)
          · have hrec : y ∈ (keyCacheSetAt rest n v).filterMap f :=
              List.mem_filterMap.mpr ⟨z, hzr, hfz⟩
            rcases ih (i := n) hrec with hmem | hv
            · obtain ⟨w, hw, hfw⟩ := List.mem_filterMap.mp hmem
              exact Or.inl (List.mem_filterMap.mpr
                ⟨w, List.mem_cons_of_mem a hw, hfw⟩)
            · exact Or.inr hv

private theorem tableCandidate_mem_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (htable : kc.table.length = keyCacheSlots) :
    keyCacheTableCandidate kc bytes len ∈ kc.table := by
  have hidx := tinyKeyCacheTableCandidate_index_lt (kc := kc)
    (bytes := bytes) (len := len) htable
  unfold keyCacheTableCandidate keyCacheTableSlot
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simp

private theorem tinyKeyCacheStore_eq_table_enabled {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128)) :
    keyCacheStore kc inv bytes len obj =
      keyCacheStoreTable kc inv bytes len obj := by
  unfold keyCacheStore
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < len) := by
    intro hg
    rcases hg with hg | hg
    · rw [hen] at hg
      cases hg
    · omega
  rw [if_neg hgate]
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

/-- On an enabled store within the entry bound, the resulting cache id
occurrences equal the old occurrences minus the replaced entry plus the stored
object. -/
theorem keyCacheStore_ids_occurs_enabled {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {bytes : List UInt8}
    {len : Nat} {obj x : ObjId}
    (hv : KeyCacheValid S kc inv) (hen : kc.enabled = true)
    (hlenMax : len ≤ keyCacheMaxLen) :
    (keyCacheStore kc inv bytes len obj).1.ids.occurs x =
      kc.ids.occurs x - (keyCacheStoreOld kc bytes len).toList.occurs x +
        (if x = obj then 1 else 0) := by
  have hgate : ¬ (kc.enabled = false ∨ keyCacheMaxLen < len) := by
    intro hg
    rcases hg with hg | hg
    · rw [hen] at hg
      cases hg
    · omega
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hbLen : b.toNat < keyCacheSingleLen := by
      simpa [keyCacheSingleLen] using hb
    have hOldEq : keyCacheStoreOld kc (b :: rest) 1 =
        kc.single.getD b.toNat none := by
      unfold keyCacheStoreOld
      simp [hb]
    rw [hOldEq]
    unfold keyCacheStore
    rw [if_neg hgate]
    simp only [hb, ↓reduceIte]
    by_cases holdEq : kc.single.getD b.toNat none = some obj
    · rw [if_pos holdEq]
      rw [holdEq]
      dsimp only
      change kc.ids.occurs x = kc.ids.occurs x -
          ((some obj).toList).occurs x + (if x = obj then 1 else 0)
      have hobjIn : obj ∈ kc.ids := by
        exact mem_ids_of_single_getD (kc := kc) (j := b.toNat)
          (x := obj) hv.single_len hbLen holdEq
      by_cases hx : x = obj
      · subst x
        rw [if_pos rfl]
        have hocc := List.occurs_pos_of_mem hobjIn
        have hone : ((some obj).toList).occurs obj = 1 := by
          change ([obj] : List ObjId).occurs obj = 1
          rw [List.occurs_cons, List.occurs]
          simp
        rw [hone]
        omega
      · rw [if_neg hx]
        have hz : ((some obj).toList).occurs x = 0 := by
          change ([obj] : List ObjId).occurs x = 0
          rw [List.occurs_cons, List.occurs]
          have hne : ¬ obj = x := fun h => hx h.symm
          simp [hne]
        rw [hz, Nat.sub_zero, Nat.add_zero]
    · rw [if_neg holdEq]
      exact tinyKeyCacheSetSingle_ids_occurs hv.single_len hbLen
  · rw [tinyKeyCacheStore_eq_table_enabled hen hlenMax hsingle]
    rw [tinyKeyCacheStoreOld_eq_table hsingle]
    unfold keyCacheStoreTable
    dsimp only
    by_cases holdObj : (keyCacheTableCandidate kc bytes len).obj = some obj
    · rw [if_pos holdObj]
      rw [holdObj]
      dsimp only
      change kc.ids.occurs x = kc.ids.occurs x -
          ((some obj).toList).occurs x + (if x = obj then 1 else 0)
      have hmem := tableCandidate_mem_local (kc := kc) (bytes := bytes)
        (len := len) hv.table_len
      have hobjIn : obj ∈ kc.ids := mem_ids_of_table hmem holdObj
      by_cases hx : x = obj
      · subst x
        rw [if_pos rfl]
        have hocc := List.occurs_pos_of_mem hobjIn
        have hone : ((some obj).toList).occurs obj = 1 := by
          change ([obj] : List ObjId).occurs obj = 1
          rw [List.occurs_cons, List.occurs]
          simp
        rw [hone]
        omega
      · rw [if_neg hx]
        have hz : ((some obj).toList).occurs x = 0 := by
          change ([obj] : List ObjId).occurs x = 0
          rw [List.occurs_cons, List.occurs]
          have hne : ¬ obj = x := fun h => hx h.symm
          simp [hne]
        rw [hz, Nat.sub_zero, Nat.add_zero]
    · rw [if_neg holdObj]
      dsimp only
      change (keyCacheStoreTableUpdate kc bytes len obj).ids.occurs x =
        kc.ids.occurs x -
          ((keyCacheTableCandidate kc bytes len).obj).toList.occurs x +
          (if x = obj then 1 else 0)
      exact tinyKeyCacheStoreTableUpdate_ids_occurs hv.table_len

/-- The entry replaced by a cache store is a current cache id. -/
theorem keyCacheStoreOld_mem_ids {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv)
    (h : keyCacheStoreOld kc bytes len = some obj) : obj ∈ kc.ids := by
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hget : kc.single.getD b.toNat none = some obj := by
      have hs := tinyKeyCacheStoreOld_single (kc := kc) (b := b)
        (rest := rest) hb
      rw [hs] at h
      exact h
    exact mem_ids_of_single_getD (kc := kc) (j := b.toNat) (x := obj)
      hv.single_len (by simpa [keyCacheSingleLen] using hb) hget
  · rw [tinyKeyCacheStoreOld_eq_table hsingle] at h
    exact mem_ids_of_table
      (tableCandidate_mem_local (kc := kc) (bytes := bytes) (len := len)
        hv.table_len) h

/-- The entry replaced by a cache store denotes a string cell. -/
theorem keyCacheStoreOld_cellIs_str {S : Singletons} {kc : GlobalKeyCache}
    {inv : Invocation} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hv : KeyCacheValid S kc inv) (hc : TinyKeyCacheContent kc inv)
    (h : keyCacheStoreOld kc bytes len = some obj) :
    ∃ ps : PyStr, CellIs inv obj (.str ps) := by
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hget : kc.single.getD b.toNat none = some obj := by
      have hs := tinyKeyCacheStoreOld_single (kc := kc) (b := b)
        (rest := rest) hb
      rw [hs] at h
      exact h
    obtain ⟨ps, hcell, -⟩ := hc.1 b.toNat obj
      (by simpa [keyCacheSingleLen] using hb) hget
    exact ⟨ps, hcell⟩
  · rw [tinyKeyCacheStoreOld_eq_table hsingle] at h
    obtain ⟨ps, hcell, -⟩ := hc.2.1
      (keyCacheTableCandidate kc bytes len)
      (tableCandidate_mem_local (kc := kc) (bytes := bytes) (len := len)
        hv.table_len) obj h
    exact ⟨ps, hcell⟩

/-- A cache store only ever introduces the stored object into the cache id
list; every other output id was already present. -/
theorem keyCacheStore_ids_mem_subset (kc : GlobalKeyCache) (inv : Invocation)
    (bytes : List UInt8) (len : Nat) (obj x : ObjId)
    (hx : x ∈ (keyCacheStore kc inv bytes len obj).1.ids) :
    x ∈ kc.ids ∨ x = obj := by
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · have hout : keyCacheStore kc inv bytes len obj = (kc, inv) := by
      unfold keyCacheStore
      rw [if_pos hgate]
    rw [hout] at hx
    exact Or.inl hx
  · have hen : kc.enabled = true := by
      cases h : kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun h => hgate (Or.inr h)
      omega
    by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
        bytes = b :: rest ∧ b.toNat < 128
    · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
      unfold keyCacheStore at hx
      rw [if_neg hgate] at hx
      simp only [hb, ↓reduceIte] at hx
      by_cases holdEq : kc.single.getD b.toNat none = some obj
      · rw [if_pos holdEq] at hx
        exact Or.inl hx
      · rw [if_neg holdEq] at hx
        dsimp only at hx
        have hx' : x ∈ (kc.table.filterMap KeyCacheSlot.objId ++
            (keyCacheSetAt kc.single b.toNat (some obj)).filterMap id) := by
          simpa only [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
            GlobalKeyCache.singleIds, keyCacheSetSingle] using hx
        rcases List.mem_append.mp hx' with hT | hS
        · exact Or.inl (List.mem_append.mpr (Or.inl hT))
        · have hmem := mem_filterMap_setAt_some (f := id)
            (xs := kc.single) (i := b.toNat) (v := some obj) (y := x) hS
          rcases hmem with hmem | hxEq
          · exact Or.inl (List.mem_append.mpr (Or.inr hmem))
          · have hxobj : x = obj := by
              change x ∈ ([obj] : List ObjId) at hxEq
              simpa using hxEq
            exact Or.inr hxobj
    · rw [tinyKeyCacheStore_eq_table_enabled hen hlenMax hsingle] at hx
      unfold keyCacheStoreTable at hx
      dsimp only at hx
      by_cases holdObj : (keyCacheTableCandidate kc bytes len).obj = some obj
      · rw [if_pos holdObj] at hx
        exact Or.inl hx
      · rw [if_neg holdObj] at hx
        dsimp only at hx
        have hx' : x ∈
            (keyCacheSetAt kc.table (keyCacheSlotOfHash (keyCacheHash bytes len))
              { obj := some obj, len := len, hash := keyCacheHash bytes len,
                bytes := bytes.take len ++
                  (keyCacheTableCandidate kc bytes len).bytes.drop len }).filterMap
                KeyCacheSlot.objId ++
              kc.single.filterMap id := by
          simpa only [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
            GlobalKeyCache.singleIds, keyCacheStoreTableUpdate,
            keyCacheSetTableSlot] using hx
        rcases List.mem_append.mp hx' with hT | hS
        · have hmem := mem_filterMap_setAt_some (f := KeyCacheSlot.objId)
            (xs := kc.table) (i := keyCacheSlotOfHash (keyCacheHash bytes len))
            (v := { obj := some obj, len := len, hash := keyCacheHash bytes len,
                    bytes := bytes.take len ++
                      (keyCacheTableCandidate kc bytes len).bytes.drop len })
            (y := x) hT
          rcases hmem with hmem | hxEq
          · exact Or.inl (List.mem_append.mpr (Or.inl hmem))
          · have hxobj : x = obj := by
              change x ∈ ([obj] : List ObjId) at hxEq
              simpa using hxEq
            exact Or.inr hxobj
        · exact Or.inl (List.mem_append.mpr (Or.inr hS))

#print axioms initialKeyCache_content
#print axioms keyCacheLookup_content
#print axioms keyCacheStore_lookup_surviving
#print axioms keyCacheStore_lookup_self
#print axioms keyCacheStore_content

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
