/-
Bounded client-side contracts for the tiny builder
(`python/src/zigolean_tiny_ext.zig`): trailing-junk release, error clearing,
the split key-cache lookup/retain/store/clear steps over `TinyBuilderState`,
and the paired error path.

Proved here:
* trailing-junk release (`tinyTrailingJunk_contract`) and `clearError`
  (`tinyClearError_contract`);
* pure key-cache lookup (`tinyKeyLookupStep`, no caller retain), the separate
  caller `retainCached` step (`tinyKeyRetainStep`), lookup-hit/miss and
  initial/begin/clear/clear-error contracts, the gate-aware store contract,
  an unconditional store invariant for an empty parent item frame
  (`tinyKeyStore_contract_empty`), and the non-empty-frame store invariant
  (`tinyKeyStore_invariant_nonempty`) bridged through `TinyCacheState` to
  `TinyKeyCache.tinyCacheStore_invariant`;
* the exported `materializeTiny` wider-offer guard and
  `zigolean_keycache_begin(n)` entry contract (`tinyMaterializeKeyBegin_contract`)
  over the cache-paired initial client state;
* the exact keyed ASCII string lookup/retain/store branch
  (`tinyStringKeyedAsciiStep_contract`) at
  `python/src/zigolean_tiny_ext.zig:236-247`, conditional on the explicit
  `TinyAsciiStringClientSound` constructor boundary for
  `dom.newAsciiString(body, len)`.

Not proved here (blockers for `zigolean_tiny_materialize`):
* concrete `dom.newAsciiString(body, len)` realization inside
  `TinyKeyClientState`: `TinyAsciiStringClientSound` is an explicit interface
  boundary whose non-vacuity witness (`witness_tinyAsciiStringClientSound`) is
  an error-preserving stub, not a shipping constructor;
* carrying `TinyKeyClientState` through the cache-free `TinyMethodOps`/
  `TinyRunCore` method interface and composing the standalone begin/store/branch
  contracts here into full `Tiny.run`/`Tiny.value` dispatch;
* source denotations and source-faithful composition for the non-literal tiny
  methods and the full builder; `TinyLiteralPilot` models `Tiny.literal` as a
  literal-only slice of `Tiny.run`/`Tiny.value` and proves acceptance of
  `true`, distinct from the still-open full builder. Standalone scalar helper
  denotations exist in `TinySourcePilot`, but their integration into full
  method semantics remains open;
* full wrapper result ownership/lifetime and recursive item-frame composition.
-/
import Zjson.MemoryBridge.TinySlots
import Zjson.MemoryBridge.TinyKeyCache
import Zjson.MemoryBridge.TinyLiteralPilot
import Zjson.ParserProof.FusedRefinement.KeyCacheSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## Trailing-junk release and error clearing -/

/-- The source `Tiny.run` trailing-junk path: release one owned result on a
builder with an empty item frame and return a source fallback. -/
def tinyTrailingJunkState (st : TinyBuilderState) (o : ObjId) :
    TinyBuilderState :=
  { st with inv := st.inv.releaseOne o }

theorem tinyTrailingJunk_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st)
    (hitems : st.items = []) {o : ObjId} {c : HeapObject} {w : RefcountWord}
    (hown : o ∈ st.inv.owned) (herr : o ∉ st.inv.errRefs)
    (hl : st.inv.heap.lookup o = some c) (hword : ReleaseWordMatches w c) :
    let st' := tinyTrailingJunkState st o
    Invocation.MultiSafe S st'.inv ∧
      st'.inv.owned.occurs o = st.inv.owned.occurs o - 1 ∧
      st'.inv.err = st.inv.err ∧
      st'.mem = st.mem ∧ st'.doc = st.doc ∧ st'.cur = st.cur ∧
      st'.items = [] ∧ st'.codes = st.codes ∧
      TinyInvariant S m0 st' ∧
      (c.immortal = true → st'.inv.heap.lookup o = some c) ∧
      (c.immortal = false ∧ 0 < c.refcnt →
        (c.refcnt = 1 → st'.inv.heap.lookup o = none) ∧
        (1 < c.refcnt →
          st'.inv.heap.lookup o = some { c with refcnt := c.refcnt - 1 })) := by
  let st' := tinyTrailingJunkState st o
  have hrel := trailingRelease_multiSafe (S := S) (s := st.inv) (o := o)
    (c := c) (w := w) hinv.multiSafe hown herr hl hword
  have hinv' : TinyInvariant S m0 st' :=
    hinv.releaseWithEmptyItems hitems hown herr
  exact ⟨hrel.1, hrel.2.1, rfl, rfl, rfl, rfl, hitems, rfl, hinv',
    hrel.2.2.1, hrel.2.2.2⟩

/-- The source `dom.clearError()` step over a builder state. -/
def tinyClearErrorState (st : TinyBuilderState) : TinyBuilderState :=
  { st with inv := st.inv.clearErr }

theorem tinyClearError_contract {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    let st' := tinyClearErrorState st
    TinyInvariant S m0 st' ∧ Invocation.MultiSafe S st'.inv ∧
      st'.inv.err = none ∧ st'.inv.errRefs = [] ∧
      st'.inv.owned = st.inv.owned ∧ st'.inv.heap = st.inv.heap ∧
      st'.mem = st.mem ∧ st'.doc = st.doc ∧ st'.cur = st.cur ∧
      st'.items = st.items ∧ st'.codes = st.codes := by
  let st' := tinyClearErrorState st
  have hinv' : TinyInvariant S m0 st' := hinv.clearErr
  exact ⟨hinv', Invocation.clearErr_multiSafe hinv.multiSafe, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Key-cache state and invariant -/

/-- The shared key cache paired with the builder state. -/
structure TinyKeyClientState where
  kc : GlobalKeyCache
  st : TinyBuilderState

/-- The joined invariant: the builder invariant, key-cache validity over the
active invocation, and the combined slot-plus-cache ownership bound. -/
structure TinyKeyInvariant (S : Singletons) (m0 : Mem)
    (ks : TinyKeyClientState) : Prop where
  tiny : TinyInvariant S m0 ks.st
  cache : KeyCacheValid S ks.kc ks.st.inv
  combined : ∀ x, (slotIds ks.st.items).occurs x + ks.kc.ids.occurs x ≤
    ks.st.inv.owned.occurs x

private theorem filterMap_none_replicate_local (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem filterMap_emptySlot_replicate_local (n : Nat) :
    (List.replicate n emptyKeyCacheSlot).filterMap KeyCacheSlot.objId = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, KeyCacheSlot.objId, emptyKeyCacheSlot, ih]

private theorem initialKeyCache_ids_empty :
    initialKeyCache.ids = [] := by
  simp [GlobalKeyCache.ids, GlobalKeyCache.tableIds,
    GlobalKeyCache.singleIds, initialKeyCache,
    filterMap_none_replicate_local, filterMap_emptySlot_replicate_local]

/-- The initial key-cache client state over a builder state. -/
def tinyKeyInitialState (st : TinyBuilderState) : TinyKeyClientState :=
  { kc := initialKeyCache, st := st }

theorem tinyKeyInitial_invariant {S : Singletons} {m0 : Mem}
    {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) :
    TinyKeyInvariant S m0 (tinyKeyInitialState st) := by
  refine ⟨hinv, initialKeyCache_valid S hinv.multiSafe, ?_⟩
  intro x
  dsimp only [tinyKeyInitialState]
  rw [initialKeyCache_ids_empty]
  simp only [List.occurs, List.length_nil, Nat.add_zero]
  exact hinv.slotBound x

/-! ## Invocation occurrence and live helpers -/

private theorem retainCachedModel_live {s : Invocation} {k x : ObjId}
    (hlive : s.heap.live x = true) :
    (s.retainCachedModel k).heap.live x = true := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup k with
  | none => exact hlive
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [himm, ↓reduceIte]
        exact hlive
      · simp only [himm, Bool.false_eq_true, ↓reduceIte]
        change (s.acquire k).heap.live x = true
        unfold Invocation.acquire
        rw [Heap.live_incRef]
        exact hlive

private theorem releaseOne_err (s : Invocation) (o : ObjId) :
    (s.releaseOne o).err = s.err := rfl

private theorem releaseOne_errRefs (s : Invocation) (o : ObjId) :
    (s.releaseOne o).errRefs = s.errRefs := by
  unfold Invocation.errRefs
  rw [releaseOne_err]

/-- Retaining a cached live key preserves key-cache validity over the active
invocation. -/
private theorem tinyKeyCacheValid_retainCachedModel_keep {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} (hv : KeyCacheValid S kc inv)
    {obj : ObjId} (hobj : obj ∈ kc.ids) :
    KeyCacheValid S kc (inv.retainCachedModel obj) := by
  have hlive : inv.heap.live obj = true := hv.live obj hobj
  have hret := retainCachedModel_multiSafe hv.multi_safe hlive
  have herrEq : (inv.retainCachedModel obj).errRefs = inv.errRefs := by
    unfold Invocation.errRefs
    rw [retainCachedModel_err]
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len,
    hv.hash_bound, hv.misses_bound, hv.miss_disable, hv.torn_down_disabled,
    ?_, ?_, ?_, hret.1⟩
  · intro o
    rw [retainCachedModel_owned_occurs_all hlive o]
    by_cases hxo : o = obj
    · subst o
      simp only [if_pos rfl, Nat.add_one]
      have hb := hv.owned_bound obj
      omega
    · simp only [if_neg hxo, Nat.add_zero]
      exact hv.owned_bound o
  · intro o ho
    rw [herrEq]
    exact hv.err_disjoint o ho
  · intro o ho
    exact retainCachedModel_live (hv.live o ho)

/-- Clearing the active exception preserves key-cache validity over the
same cache (with `errRefs` empty). -/
private theorem tinyKeyCacheValid_clearErr_keep {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} (hv : KeyCacheValid S kc inv) :
    KeyCacheValid S kc { inv with err := none } := by
  have hms := Invocation.clearErr_multiSafe hv.multi_safe
  refine ⟨hv.single_len, hv.table_len, hv.slot_len, hv.bytes_len,
    hv.hash_bound, hv.misses_bound, hv.miss_disable, hv.torn_down_disabled,
    hv.owned_bound, ?_, hv.live, hms⟩
  intro o ho
  simp [Invocation.errRefs]

/-! ## Cache begin -/

/-- `zigolean_keycache_begin(n)` over the paired state. -/
def tinyKeyBeginState (n : Nat) (ks : TinyKeyClientState) :
    TinyKeyClientState :=
  { ks with kc := keyCacheBegin ks.kc n }

theorem tinyKeyBegin_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) (n : Nat) :
    let ks' := tinyKeyBeginState n ks
    TinyKeyInvariant S m0 ks' ∧
      ks'.kc.single = ks.kc.single ∧ ks'.kc.table = ks.kc.table ∧
      ks'.kc.ids = ks.kc.ids ∧ ks'.kc.tornDown = ks.kc.tornDown ∧
      ks'.kc.misses = 0 ∧
      (ks.kc.tornDown = true → ks'.kc.enabled = false) ∧
      (ks.kc.tornDown = false →
        ks'.kc.enabled = decide (n ≤ keyCacheDocLimit)) ∧
      ks'.st = ks.st := by
  let ks' := tinyKeyBeginState n ks
  have h := keyCacheBegin_contract hinv.cache n
  dsimp only at h
  refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, rfl⟩
  refine ⟨hinv.tiny, h.1, ?_⟩
  intro x
  dsimp only [ks', tinyKeyBeginState]
  rw [h.2.2.2.1]
  exact hinv.combined x

/-! ## Cache lookup -/

/-- The pure `zigolean_keycache_lookup` step: a single/table hit returns the
borrowed cached pointer with the lookup-updated cache and leaves the builder
invocation untouched; a miss records the miss. The caller `Tiny.string`
performs `dom.retainCached(key)` separately through `tinyKeyRetainStep`. -/
def tinyKeyLookupStep (ks : TinyKeyClientState) (bytes : List UInt8)
    (len : Nat) : Option ObjId × TinyKeyClientState :=
  let out := keyCacheLookup ks.kc bytes len
  match out.1 with
  | some obj => (some obj, { ks with kc := out.2 })
  | none => (none, { ks with kc := out.2 })

/-- The caller-side `dom.retainCached` step performed by `Tiny.string` after a
successful lookup hit. -/
def tinyKeyRetainStep (ks : TinyKeyClientState) (obj : ObjId) :
    TinyKeyClientState :=
  { ks with st := { ks.st with
      inv := ks.st.inv.retainCachedModel obj } }

theorem tinyKeyRetain_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {obj : ObjId} (hobj : obj ∈ ks.kc.ids) :
    TinyKeyInvariant S m0
      { ks with st := { ks.st with
          inv := ks.st.inv.retainCachedModel obj } } ∧
      Invocation.MultiSafe S (ks.st.inv.retainCachedModel obj) ∧
      (ks.st.inv.retainCachedModel obj).owned.occurs obj =
        ks.st.inv.owned.occurs obj + 1 ∧
      (ks.st.inv.retainCachedModel obj).errRefs = ks.st.inv.errRefs := by
  have hlive : ks.st.inv.heap.live obj = true := hinv.cache.live obj hobj
  have hret := retainCachedModel_multiSafe hinv.tiny.multiSafe hlive
  have hocc := retainCachedModel_owned_occurs_all hlive
  have herrEq : (ks.st.inv.retainCachedModel obj).errRefs =
      ks.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [retainCachedModel_err]
  have hcursor : ∀ o, o ∉ ks.st.inv.errRefs →
      o ∉ (ks.st.inv.retainCachedModel obj).errRefs := by
    intro o ho h
    rw [herrEq] at h
    exact ho h
  have hinvSmall : TinyInvariant S m0
      { ks.st with inv := ks.st.inv.retainCachedModel obj } := by
    refine hinv.tiny.invFrame hret.1 ?_ ?_
    · intro x
      rw [hocc x]
      have hb := hinv.tiny.slotBound x
      have hc := hinv.combined x
      omega
    · intro o ho
      exact hcursor o (hinv.tiny.slotErr o ho)
  have hcache := tinyKeyCacheValid_retainCachedModel_keep hinv.cache hobj
  have hcomb : ∀ x, (slotIds ks.st.items).occurs x +
      ks.kc.ids.occurs x ≤ ks.st.inv.owned.occurs x + (if x = obj then 1 else 0) := by
    intro x
    have h := hinv.combined x
    omega
  have hoccObj : (ks.st.inv.retainCachedModel obj).owned.occurs obj =
      ks.st.inv.owned.occurs obj + 1 := by simpa using hocc obj
  refine ⟨⟨hinvSmall, hcache, ?_⟩, hret.1, hoccObj, herrEq⟩
  intro x
  rw [retainCachedModel_owned_occurs_all hlive x]
  exact hcomb x

theorem tinyKeyLookupStep_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {bytes : List UInt8} {len : Nat} (hlen : len ≤ bytes.length) :
    let out := tinyKeyLookupStep ks bytes len
    TinyKeyInvariant S m0 out.2 ∧
      Invocation.MultiSafe S out.2.st.inv ∧
      (∀ obj, out.1 = some obj →
        obj ∈ ks.kc.ids ∧ out.2.st = ks.st ∧
          out.2.kc.ids = ks.kc.ids ∧
          out.2.kc.misses = 0 ∧ out.2.kc.enabled = ks.kc.enabled) ∧
      (out.1 = none →
        (ks.kc.enabled = false ∨ keyCacheMaxLen < len) ∧
          out.2 = ks ∨
        (out.2.kc = recordKeyCacheMiss ks.kc ∧ out.2.st = ks.st ∧
          out.2.kc.misses = ks.kc.misses + 1 ∧
          out.2.kc.ids = ks.kc.ids ∧
          (keyCacheMissBudget ≤ out.2.kc.misses →
            out.2.kc.enabled = false))) := by
  dsimp only [tinyKeyLookupStep]
  by_cases hgate : ks.kc.enabled = false ∨ keyCacheMaxLen < len
  · have hlook : keyCacheLookup ks.kc bytes len = (none, ks.kc) := by
      unfold keyCacheLookup
      rw [if_pos hgate]
    simp only [hlook]
    refine ⟨hinv, hinv.tiny.multiSafe, ?_, ?_⟩
    · intro obj h; cases h
    · intro _
      exact Or.inl ⟨hgate, by simp⟩
  · have hcon := keyCacheLookup_contract hinv.cache hlen
    have henabled : ks.kc.enabled = true := by
      cases h : ks.kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun h => hgate (Or.inr h)
      omega
    have hpart := hcon.2.2.2.2.2.2.2 henabled hlenMax
    have hconH := hcon.1
    have hconIds := hcon.2.2.2.2.1
    have hpart2 := hpart
    cases hres : keyCacheLookup ks.kc bytes len with
    | mk hit kc' =>
      simp only [hres] at hpart hconH hconIds
      cases hit with
      | none =>
        have hmiss := hpart.2 rfl
        have hstable : TinyKeyInvariant S m0 { kc := kc', st := ks.st } := by
          refine ⟨hinv.tiny, hconH, ?_⟩
          intro x
          rw [hconIds]
          exact hinv.combined x
        simp only [hres]
        refine ⟨hstable, hstable.tiny.multiSafe, ?_, ?_⟩
        · intro obj h; cases h
        · intro _
          exact Or.inr ⟨hmiss.1, by simp, hmiss.2.1, hconIds, hmiss.2.2⟩
      | some obj =>
        have hhit := hpart.1 obj rfl
        have hstable : TinyKeyInvariant S m0 { kc := kc', st := ks.st } := by
          refine ⟨hinv.tiny, hconH, ?_⟩
          intro x
          rw [hconIds]
          exact hinv.combined x
        simp only [hres]
        refine ⟨hstable, hstable.tiny.multiSafe, ?_, ?_⟩
        · intro o hEq
          injection hEq with hEq'
          subst hEq'
          exact ⟨hhit.1, by simp, hconIds, hhit.2.1, hhit.2.2⟩
        · intro hnone; cases hnone

theorem tinyKeyRetainStep_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {obj : ObjId} (hobj : obj ∈ ks.kc.ids) :
    TinyKeyInvariant S m0 (tinyKeyRetainStep ks obj) ∧
      Invocation.MultiSafe S (tinyKeyRetainStep ks obj).st.inv ∧
      (tinyKeyRetainStep ks obj).st.inv.owned.occurs obj =
        ks.st.inv.owned.occurs obj + 1 ∧
      (tinyKeyRetainStep ks obj).st.inv.errRefs = ks.st.inv.errRefs := by
  simpa [tinyKeyRetainStep] using tinyKeyRetain_contract hinv hobj

/-! ## Cache store occurrence and error facts -/

/-- `zigolean_keycache_store` over the paired state. -/
def tinyKeyStoreState (ks : TinyKeyClientState) (bytes : List UInt8)
    (len : Nat) (obj : ObjId) : TinyKeyClientState :=
  let out := keyCacheStore ks.kc ks.st.inv bytes len obj
  { kc := out.1, st := { ks.st with inv := out.2 } }

theorem tinyKeyStore_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hlen : len ≤ bytes.length)
    (hlive : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      ks.st.inv.heap.live obj = true)
    (herrObj : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ ks.st.inv.errRefs) :
    let out := keyCacheStore ks.kc ks.st.inv bytes len obj
    let ks' : TinyKeyClientState :=
      { kc := out.1, st := { ks.st with inv := out.2 } }
    KeyCacheValid S ks'.kc ks'.st.inv ∧
      Invocation.MultiSafe S ks'.st.inv ∧
      ks'.kc.enabled = ks.kc.enabled ∧
      ks'.kc.misses = ks.kc.misses ∧
      ks'.kc.tornDown = ks.kc.tornDown ∧
      ks'.st.inv.err = ks.st.inv.err ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes := by
  let out := keyCacheStore ks.kc ks.st.inv bytes len obj
  let ks' : TinyKeyClientState :=
    { kc := out.1, st := { ks.st with inv := out.2 } }
  have hpost := keyCacheStore_contract (S := S) hinv.cache hlen hlive herrObj
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨hvalid, hmulti, hen, hmiss, htd, -, -, hgate, henabled⟩
  have herrOut : out.2.err = ks.st.inv.err := by
    change (keyCacheStore ks.kc ks.st.inv bytes len obj).2.err = ks.st.inv.err
    by_cases hg : ks.kc.enabled = false ∨ keyCacheMaxLen < len
    · have houtEq : keyCacheStore ks.kc ks.st.inv bytes len obj =
          (ks.kc, ks.st.inv) := hgate hg
      rw [houtEq]
    · have hen' : ks.kc.enabled = true := by
        cases h : ks.kc.enabled with
        | false => exact absurd (Or.inl h) hg
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun h => hg (Or.inr h)
        omega
      obtain ⟨-, -, hdedup, hnon⟩ := henabled hen' hlenMax
      cases hOld : keyCacheStoreOld ks.kc bytes len with
      | none =>
          have hnon' := hnon (by rw [hOld]; simp)
          obtain ⟨-, hshapeInv, -⟩ := hnon'
          simp only [hOld] at hshapeInv
          rw [hshapeInv]
          exact retainCachedModel_err _ _
      | some o =>
          by_cases ho : o = obj
          · have holdEq : keyCacheStoreOld ks.kc bytes len = some obj := by
              rw [hOld, ho]
            have houtEq := hdedup holdEq
            rw [houtEq]
          · have hnon' := hnon (by
              rw [hOld]
              intro hEq
              injection hEq with hEq'
              exact ho hEq')
            obtain ⟨-, hshapeInv, -⟩ := hnon'
            simp only [hOld] at hshapeInv
            rw [hshapeInv, releaseOne_err, retainCachedModel_err]
  refine ⟨hvalid, hmulti, hen, hmiss, htd, herrOut, rfl, rfl, rfl, rfl, rfl⟩

/-- Conditional key-cache store contract: preserving the full joined invariant
for a non-empty parent item frame requires the post-store combined
slot-plus-cache occurrence bound `hkeep` as an explicit premise. This is the
explicit-`hkeep` variant; the unconditional non-empty-frame store invariant is
`tinyKeyStore_invariant_nonempty`, bridged to `TinyKeyCache.tinyCacheStore_invariant`,
which discharges the non-empty-frame `hkeep` blocker. -/
theorem tinyKeyStore_invariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hlen : len ≤ bytes.length)
    (hlive : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      ks.st.inv.heap.live obj = true)
    (herrObj : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ ks.st.inv.errRefs)
    (hkeep : ∀ x, (slotIds ks.st.items).occurs x +
      (keyCacheStore ks.kc ks.st.inv bytes len obj).1.ids.occurs x ≤
      (keyCacheStore ks.kc ks.st.inv bytes len obj).2.owned.occurs x) :
    TinyKeyInvariant S m0 (tinyKeyStoreState ks bytes len obj) ∧
      Invocation.MultiSafe S (tinyKeyStoreState ks bytes len obj).st.inv := by
  let out := keyCacheStore ks.kc ks.st.inv bytes len obj
  let ks' : TinyKeyClientState := { kc := out.1, st := { ks.st with inv := out.2 } }
  have hf := tinyKeyStore_contract (S := S) (m0 := m0) (ks := ks) hinv
    hlen hlive herrObj
  dsimp only [tinyKeyStoreState, out, ks']
  dsimp only at hf
  obtain ⟨hvalid, hmulti, -, -, -, herrOut, -, -, -, -, -⟩ := hf
  have herrRefs : ks'.st.inv.errRefs = ks.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [herrOut]
  have htiny : TinyInvariant S m0 ks'.st := by
    refine hinv.tiny.invFrame hmulti ?_ ?_
    · intro x
      have hk := hkeep x
      change (slotIds ks.st.items).occurs x ≤
        (keyCacheStore ks.kc ks.st.inv bytes len obj).2.owned.occurs x
      omega
    · intro o ho
      rw [herrRefs]
      exact hinv.tiny.slotErr o ho
  have hcomb : ∀ x, (slotIds ks'.st.items).occurs x +
      ks'.kc.ids.occurs x ≤ ks'.st.inv.owned.occurs x := by
    intro x
    exact hkeep x
  refine ⟨⟨htiny, hvalid, hcomb⟩, hmulti⟩

/-- The top-level string/key store case: with an empty item frame the store
preserves the full joined invariant unconditionally (the cache's own ownership
bound supplies the combined bound). -/
theorem tinyKeyStore_contract_empty {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = [])
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hlen : len ≤ bytes.length)
    (hlive : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      ks.st.inv.heap.live obj = true)
    (herrObj : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ ks.st.inv.errRefs) :
    TinyKeyInvariant S m0 (tinyKeyStoreState ks bytes len obj) ∧
      Invocation.MultiSafe S (tinyKeyStoreState ks bytes len obj).st.inv := by
  have hf := tinyKeyStore_contract (S := S) (m0 := m0) (ks := ks) hinv
    hlen hlive herrObj
  dsimp only at hf
  obtain ⟨hvalid, hmulti, -, -, -, -, -, -, -, -, -⟩ := hf
  refine tinyKeyStore_invariant hinv hlen hlive herrObj ?_
  intro x
  have hz : (slotIds ks.st.items).occurs x = 0 := by
    rw [hitems]; rfl
  rw [hz]
  simpa using hvalid.owned_bound x

/-! ## Cache clear, key clear-error and combined error path -/

/-- `zigolean_keycache_clear` over the paired state. -/
def tinyKeyClearState (ks : TinyKeyClientState) : TinyKeyClientState :=
  let out := keyCacheClear ks.kc ks.st.inv
  { kc := out.1, st := { ks.st with inv := out.2 } }

theorem tinyKeyClear_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    let out := keyCacheClear ks.kc ks.st.inv
    let ks' : TinyKeyClientState :=
      { kc := out.1, st := { ks.st with inv := out.2 } }
    TinyKeyInvariant S m0 ks' ∧ Invocation.MultiSafe S ks'.st.inv ∧
      ks'.kc.ids = [] ∧ ks'.kc.enabled = false ∧
      ks'.kc.misses = 0 ∧ ks'.kc.tornDown = true ∧
      ks'.st.inv.err = ks.st.inv.err ∧
      (∀ o, ks'.st.inv.owned.occurs o =
        ks.st.inv.owned.occurs o - ks.kc.ids.occurs o) ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes := by
  let out := keyCacheClear ks.kc ks.st.inv
  let ks' : TinyKeyClientState := { kc := out.1, st := { ks.st with inv := out.2 } }
  have h := keyCacheClear_contract (S := S) hinv.cache
  obtain ⟨hvalid, hmulti, houtEq, hsingle, htable, hobjNone, hids,
    hen, hmiss, htd, howned, herrOut⟩ := h
  have hs : ks'.kc = out.1 ∧ ks'.st.inv = out.2 := ⟨rfl, rfl⟩
  have hs1 := hs.1
  have hids' : ks'.kc.ids = [] := by
    exact (show (keyCacheClear ks.kc ks.st.inv).1.ids = [] from hids)
  have hen' : ks'.kc.enabled = false := by
    exact (show (keyCacheClear ks.kc ks.st.inv).1.enabled = false from hen)
  have hmiss' : ks'.kc.misses = 0 := by
    exact (show (keyCacheClear ks.kc ks.st.inv).1.misses = 0 from hmiss)
  have htd' : ks'.kc.tornDown = true := by
    exact (show (keyCacheClear ks.kc ks.st.inv).1.tornDown = true from htd)
  have herrOut' : ks'.st.inv.err = ks.st.inv.err := by
    exact (show (keyCacheClear ks.kc ks.st.inv).2.err = ks.st.inv.err from herrOut)
  have howned' : ∀ o, ks'.st.inv.owned.occurs o =
      ks.st.inv.owned.occurs o - ks.kc.ids.occurs o := by
    intro o
    exact (show (keyCacheClear ks.kc ks.st.inv).2.owned.occurs o =
      ks.st.inv.owned.occurs o - ks.kc.ids.occurs o from howned o)
  have hcacheInv : KeyCacheValid S ks'.kc ks'.st.inv := by
    exact (show KeyCacheValid S (keyCacheClear ks.kc ks.st.inv).1
      (keyCacheClear ks.kc ks.st.inv).2 from hvalid)
  have hmulti' : Invocation.MultiSafe S ks'.st.inv := by
    exact (show Invocation.MultiSafe S (keyCacheClear ks.kc ks.st.inv).2 from hmulti)
  have herrRefs : ks'.st.inv.errRefs = ks.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [herrOut']
  have htiny : TinyInvariant S m0 ks'.st := by
    refine hinv.tiny.invFrame hmulti' ?_ ?_
    · intro x
      rw [howned' x]
      have hc := hinv.combined x
      omega
    · intro o ho
      rw [herrRefs]
      exact hinv.tiny.slotErr o ho
  have hcomb : ∀ x, (slotIds ks'.st.items).occurs x +
      ks'.kc.ids.occurs x ≤ ks'.st.inv.owned.occurs x := by
    intro x
    have hkcIds' : ks'.kc.ids = [] := by
      simpa [ks', out] using (show (keyCacheClear ks.kc ks.st.inv).1.ids = [] from hids)
    rw [hkcIds']
    have hz : ([] : List ObjId).occurs x = 0 := rfl
    rw [hz, Nat.add_zero]
    rw [howned' x]
    have hitemsEq : ks'.st.items = ks.st.items := rfl
    rw [hitemsEq]
    have hc := hinv.combined x
    omega
  refine ⟨⟨htiny, hcacheInv, hcomb⟩, hmulti', hids', hen', hmiss', htd',
    herrOut', howned', rfl, rfl, rfl, rfl, rfl⟩

/-- `dom.clearError()` over the key-cache client state. -/
def tinyKeyClearErrorState (ks : TinyKeyClientState) : TinyKeyClientState :=
  { ks with st := tinyClearErrorState ks.st }

theorem tinyKeyClearError_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    let ks' := tinyKeyClearErrorState ks
    TinyKeyInvariant S m0 ks' ∧ Invocation.MultiSafe S ks'.st.inv ∧
      ks'.st.inv.err = none ∧ ks'.st.inv.errRefs = [] ∧
      ks'.kc = ks.kc ∧ ks'.st.inv.owned = ks.st.inv.owned ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes := by
  let ks' := tinyKeyClearErrorState ks
  have hc := tinyClearError_contract hinv.tiny
  obtain ⟨htiny, hms, herrNone, herrNil, hown, hheap, hmem, hdoc, hcur,
    hitems, hcodes⟩ := hc
  have hcache := tinyKeyCacheValid_clearErr_keep (S := S) (kc := ks.kc) hinv.cache
  have htiny' : ks'.st = { ks.st with inv := ks.st.inv.clearErr } := rfl
  have hcomb : ∀ x, (slotIds ks'.st.items).occurs x +
      ks'.kc.ids.occurs x ≤ ks'.st.inv.owned.occurs x := by
    intro x
    have h := hinv.combined x
    simpa [ks', tinyKeyClearErrorState, tinyClearErrorState, Invocation.clearErr] using h
  refine ⟨⟨htiny, hcache, hcomb⟩, hms, herrNone, herrNil, rfl, hown,
    hmem, hdoc, hcur, hitems, hcodes⟩

/-- The combined error path: the item `errdefer` release followed by
`clearError` preserves the joined key-cache invariant with an empty item
frame and an empty exception. -/
theorem tinyKeyErrorPath_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    let st1 := tinyErrdeferState ks.st
    let st2 := tinyClearErrorState st1
    TinyKeyInvariant S m0 { ks with st := st2 } ∧
      Invocation.MultiSafe S st2.inv ∧
      st2.inv.err = none ∧ st2.inv.errRefs = [] ∧
      st2.items = [] ∧
      (∀ o, st2.inv.owned.occurs o =
        ks.st.inv.owned.occurs o - (slotIds ks.st.items).occurs o) := by
  let st1 := tinyErrdeferState ks.st
  let st2 := tinyClearErrorState st1
  obtain ⟨hms1, hocc1, herr1, hinv1, hitems1, hmem1, hdoc1, hcur1,
    hcodes1, hwf1, hids1⟩ := tinyErrdefer_contract hinv.tiny
  have herrRefs1 : st1.inv.errRefs = ks.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [herr1]
  have hcache1 : KeyCacheValid S ks.kc st1.inv := by
    have hownedBound : ∀ o, ks.kc.ids.occurs o ≤ st1.inv.owned.occurs o := by
      intro o
      rw [hocc1 o]
      have hc := hinv.combined o
      omega
    have herrDisj : ∀ o ∈ ks.kc.ids, o ∉ st1.inv.errRefs := by
      intro o ho
      rw [herrRefs1]
      exact hinv.cache.err_disjoint o ho
    have hlive1 : ∀ o ∈ ks.kc.ids, st1.inv.heap.live o = true := by
      intro o ho
      have hpos : 0 < ks.kc.ids.occurs o := List.occurs_pos_of_mem ho
      have hb := hownedBound o
      have hmemOwn : o ∈ st1.inv.owned := mem_of_occurs_pos_local (by omega)
      have hall : st1.inv.owned.all (fun x => st1.inv.heap.live x) = true :=
        hms1.2.2.1
      exact List.all_eq_true.mp hall o hmemOwn
    exact ⟨hinv.cache.single_len, hinv.cache.table_len, hinv.cache.slot_len,
      hinv.cache.bytes_len, hinv.cache.hash_bound, hinv.cache.misses_bound,
      hinv.cache.miss_disable, hinv.cache.torn_down_disabled, hownedBound,
      herrDisj, hlive1, hms1⟩
  have hcomb1 : ∀ x, (slotIds st1.items).occurs x +
      ks.kc.ids.occurs x ≤ st1.inv.owned.occurs x := by
    intro x
    rw [hitems1]
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    rw [hz, Nat.zero_add]
    exact hcache1.owned_bound x
  have hinvKey1 : TinyKeyInvariant S m0 { ks with st := st1 } :=
    ⟨hinv1, hcache1, hcomb1⟩
  have hclear := tinyKeyClearError_contract (S := S) (m0 := m0) hinvKey1
  dsimp only at hclear
  obtain ⟨hkey2, hms2, herrNone, herrNil, -, hown2, -, -, -, hitems2, -⟩ :=
    hclear
  have hst2eq : tinyKeyClearErrorState { ks with st := st1 } =
      { ks with st := st2 } := rfl
  refine ⟨?_, hms2, herrNone, herrNil, ?_, ?_⟩
  · rw [← hst2eq]
    exact hkey2
  · dsimp only [st2, tinyClearErrorState, st1, tinyErrdeferState]
  · intro o
    have h := hown2
    -- h : (tinyKeyClearErrorState st1).st.inv.owned = st1.inv.owned
    have h2 : st2.inv.owned.occurs o = st1.inv.owned.occurs o := by
      have hEq := congrArg (fun l : List ObjId => l.occurs o) hown2
      simpa [st2, tinyKeyClearErrorState, tinyClearErrorState, Invocation.clearErr]
        using hEq
    rw [h2, hocc1 o]

/-! ## Non-empty-frame store, exported entry guard, and keyed ASCII branch -/

/-- Bridge the client-paired state into the cache-paired state used by
`TinyKeyCache`; the two invariants have the same three fields. -/
def tinyKeyClientToCache (ks : TinyKeyClientState) : TinyCacheState :=
  { base := ks.st, cache := ks.kc }

private theorem tinyKeyClientToCache_invariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    TinyCacheInvariant S m0 (tinyKeyClientToCache ks) :=
  ⟨hinv.tiny, hinv.cache, hinv.combined⟩

/-- Concrete non-empty-frame builder state for the key-store witness:
`Mem.empty`, the initial heap, a non-empty owned list holding the `none`
singleton, and one occupied `items` slot. -/
def tinyNonEmptyClientStart : TinyBuilderState :=
  { tinyLiteralStart Mem.empty (tinyDocArena []).1 0 with
      inv := { heap := tinyInitialHeap, owned := [tinySingletons.none],
               borrowed := [], err := none },
      items := [some tinySingletons.none] }

/-- The exported `materializeTiny` entry: the wider-offer guard returns `none`
without calling `begin`; otherwise it invokes `zigolean_keycache_begin(n)` on
the initial client-paired state. -/
def tinyMaterializeKeyBegin (ks : TinyKeyClientState) (n : Nat) :
    Option TinyKeyClientState :=
  if tinyBoundBytes < n then none else some (tinyKeyBeginState n ks)

/-- The constructor boundary for `dom.newAsciiString(body, len)` inside the
keyed ASCII string branch: failure preserves the invariant and frame; success
returns one fresh live, error-free object with one extra owned occurrence and
leaves the cache unchanged. -/
def TinyAsciiStringClientSound (S : Singletons) (m0 : Mem)
    (newAscii : TinyKeyClientState → List UInt8 → Nat →
      Except Fail ObjId × TinyKeyClientState) : Prop :=
  ∀ ks, TinyKeyInvariant S m0 ks → ∀ bytes len,
    let out := newAscii ks bytes len;
    (∀ f st', out = (.error f, st') →
      TinyKeyInvariant S m0 st' ∧
        st'.st.mem = ks.st.mem ∧ st'.st.doc = ks.st.doc ∧
        st'.st.cur = ks.st.cur ∧ st'.st.items = ks.st.items ∧
        st'.st.codes = ks.st.codes ∧ st'.kc = ks.kc) ∧
    (∀ obj st', out = (.ok obj, st') →
      TinyKeyInvariant S m0 st' ∧
        st'.st.mem = ks.st.mem ∧ st'.st.doc = ks.st.doc ∧
        st'.st.cur = ks.st.cur ∧ st'.st.items = ks.st.items ∧
        st'.st.codes = ks.st.codes ∧ st'.kc = ks.kc ∧
        st'.st.inv.heap.live obj = true ∧ obj ∉ st'.st.inv.errRefs ∧
        (∀ x, st'.st.inv.owned.occurs x =
          ks.st.inv.owned.occurs x + (if x = obj then 1 else 0)))

/-- The exact keyed ASCII string branch of `Tiny.string(true)` at
`python/src/zigolean_tiny_ext.zig:236-247`. -/
def tinyStringKeyedAsciiStep
    (newAscii : TinyKeyClientState → List UInt8 → Nat →
      Except Fail ObjId × TinyKeyClientState)
    (isKey : Bool) (bytes : List UInt8) (len : Nat)
    (ks : TinyKeyClientState) : TinyResult ObjId × TinyKeyClientState :=
  let gated := isKey && decide (len ≤ keyCacheMaxLen)
  if gated then
    let lk := tinyKeyLookupStep ks bytes len
    match lk.1 with
    | some key => (.ok key, tinyKeyRetainStep lk.2 key)
    | none =>
        match newAscii lk.2 bytes len with
        | (.error f, ks') => (.error (.fail f), ks')
        | (.ok obj, ks') => (.ok obj, tinyKeyStoreState ks' bytes len obj)
  else
    match newAscii ks bytes len with
    | (.error f, ks') => (.error (.fail f), ks')
    | (.ok obj, ks') => (.ok obj, ks')

/-- Always-error constructor used for the branch model's non-vacuity witness. -/
def tinyWitnessAsciiError (ks : TinyKeyClientState) (_bytes : List UInt8)
    (_len : Nat) : Except Fail ObjId × TinyKeyClientState :=
  (.error .pyError, ks)

private theorem tinyKeyLookupStep_st (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) :
    (tinyKeyLookupStep ks bytes len).2.st = ks.st := by
  unfold tinyKeyLookupStep
  dsimp only
  split <;> rfl

private theorem tinyKeyRetainStep_st_mem (ks : TinyKeyClientState) (obj : ObjId) :
    (tinyKeyRetainStep ks obj).st.mem = ks.st.mem := rfl

private theorem tinyKeyRetainStep_st_doc (ks : TinyKeyClientState) (obj : ObjId) :
    (tinyKeyRetainStep ks obj).st.doc = ks.st.doc := rfl

private theorem tinyKeyRetainStep_st_cur (ks : TinyKeyClientState) (obj : ObjId) :
    (tinyKeyRetainStep ks obj).st.cur = ks.st.cur := rfl

private theorem tinyKeyRetainStep_st_items (ks : TinyKeyClientState) (obj : ObjId) :
    (tinyKeyRetainStep ks obj).st.items = ks.st.items := rfl

private theorem tinyKeyRetainStep_st_codes (ks : TinyKeyClientState) (obj : ObjId) :
    (tinyKeyRetainStep ks obj).st.codes = ks.st.codes := rfl

private theorem tinyKeyStoreState_st_mem (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (tinyKeyStoreState ks bytes len obj).st.mem = ks.st.mem := rfl

private theorem tinyKeyStoreState_st_doc (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (tinyKeyStoreState ks bytes len obj).st.doc = ks.st.doc := rfl

private theorem tinyKeyStoreState_st_cur (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (tinyKeyStoreState ks bytes len obj).st.cur = ks.st.cur := rfl

private theorem tinyKeyStoreState_st_items (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (tinyKeyStoreState ks bytes len obj).st.items = ks.st.items := rfl

private theorem tinyKeyStoreState_st_codes (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) :
    (tinyKeyStoreState ks bytes len obj).st.codes = ks.st.codes := rfl

theorem tinyKeyStore_invariant_nonempty {S : Singletons} {m0 : Mem} {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {bytes : List UInt8} {len : Nat} {obj : ObjId} (hlen : len ≤ bytes.length) (hlive : ks.kc.enabled = true → len ≤ keyCacheMaxLen → ks.st.inv.heap.live obj = true) (herrObj : ks.kc.enabled = true → len ≤ keyCacheMaxLen → obj ∉ ks.st.inv.errRefs) : TinyKeyInvariant S m0 (tinyKeyStoreState ks bytes len obj) ∧ Invocation.MultiSafe S (tinyKeyStoreState ks bytes len obj).st.inv ∧ ks.st.inv.owned.occurs obj ≤ (tinyKeyStoreState ks bytes len obj).st.inv.owned.occurs obj := by
  have hc : TinyCacheInvariant S m0 (tinyKeyClientToCache ks) :=
    tinyKeyClientToCache_invariant (S := S) (m0 := m0) hinv
  have hInvCache :
      TinyCacheInvariant S m0
        (tinyCacheStore (tinyKeyClientToCache ks) bytes len obj) :=
    (tinyCacheStore_invariant (S := S) (m0 := m0)
      (st := tinyKeyClientToCache ks) hc hlen hlive herrObj).1
  have hbridge : tinyKeyClientToCache (tinyKeyStoreState ks bytes len obj) =
      tinyCacheStore (tinyKeyClientToCache ks) bytes len obj := rfl
  have hCachePost :
      TinyCacheInvariant S m0
        (tinyKeyClientToCache (tinyKeyStoreState ks bytes len obj)) := by
    rw [hbridge]
    exact hInvCache
  have hInvKey : TinyKeyInvariant S m0 (tinyKeyStoreState ks bytes len obj) :=
    ⟨hCachePost.baseInv, hCachePost.cacheValid, hCachePost.slotAvail⟩
  have hpost := keyCacheStore_contract (S := S) (kc := ks.kc)
    (inv := ks.st.inv) (bytes := bytes) (len := len) (obj := obj)
    hinv.cache hlen hlive herrObj
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨-, -, -, -, -, -, -, hgate, henabled⟩
  have hmono : ks.st.inv.owned.occurs obj ≤
      (tinyKeyStoreState ks bytes len obj).st.inv.owned.occurs obj := by
    show ks.st.inv.owned.occurs obj ≤
      (keyCacheStore ks.kc ks.st.inv bytes len obj).2.owned.occurs obj
    by_cases hg : ks.kc.enabled = false ∨ keyCacheMaxLen < len
    · have hout := hgate hg
      rw [hout]
      exact Nat.le_refl _
    · have hen : ks.kc.enabled = true := by
        cases h : ks.kc.enabled with
        | false => exact absurd (Or.inl h) hg
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
        omega
      obtain ⟨-, -, hdedup, hnon⟩ := henabled hen hlenMax
      by_cases hold : keyCacheStoreOld ks.kc bytes len = some obj
      · have hout := hdedup hold
        rw [hout]
        exact Nat.le_refl _
      · obtain ⟨hoccEq, -⟩ := hnon hold
        have hpos : (keyCacheStore ks.kc ks.st.inv bytes len obj).2.owned.occurs obj =
            ks.st.inv.owned.occurs obj + 1 := by
          rw [hoccEq obj]
          simp only [if_pos rfl]
          cases hOld : keyCacheStoreOld ks.kc bytes len with
          | none => simp
          | some o =>
              have hne : ¬ obj = o := by
                intro hEq
                apply hold
                rw [hOld, hEq]
              simp [hOld, hne]
        rw [hpos]
        omega
  exact ⟨hInvKey, hInvKey.tiny.multiSafe, hmono⟩

theorem witness_tinyKeyStore_nonempty : let ks := tinyKeyInitialState tinyNonEmptyClientStart; TinyKeyInvariant tinySingletons Mem.empty ks ∧ Invocation.MultiSafe tinySingletons ks.st.inv ∧ ks.st.items ≠ [] ∧ ks.st.inv.owned ≠ [] ∧ TinyKeyInvariant tinySingletons Mem.empty (tinyKeyStoreState ks [0x61] 1 tinySingletons.none) ∧ Invocation.MultiSafe tinySingletons (tinyKeyStoreState ks [0x61] 1 tinySingletons.none).st.inv ∧ (tinyKeyStoreState ks [0x61] 1 tinySingletons.none).st.items ≠ [] ∧ (tinyKeyStoreState ks [0x61] 1 tinySingletons.none).st.inv.owned ≠ [] := by
  dsimp only
  let ks := tinyKeyInitialState tinyNonEmptyClientStart
  have hms : Invocation.MultiSafe tinySingletons tinyNonEmptyClientStart.inv := by
    decide
  have hread : ∀ k, k < tinyNonEmptyClientStart.cur.n →
      tinyNonEmptyClientStart.doc.Readable tinyNonEmptyClientStart.mem k := by
    intro k hk
    dsimp [tinyNonEmptyClientStart, tinyLiteralStart, tinyCursorOfMem] at hk
    exact absurd hk (Nat.not_lt_zero k)
  have hbytes : ∀ k, k < tinyNonEmptyClientStart.cur.n →
      tinyNonEmptyClientStart.cur.bytes k =
        utf8MemByte tinyNonEmptyClientStart.doc tinyNonEmptyClientStart.mem k := by
    intro k hk
    dsimp [tinyNonEmptyClientStart, tinyLiteralStart, tinyCursorOfMem] at hk
    exact absurd hk (Nat.not_lt_zero k)
  have hslotBound : ∀ x, (slotIds tinyNonEmptyClientStart.items).occurs x ≤
      tinyNonEmptyClientStart.inv.owned.occurs x := by
    intro x
    change (slotIds ([some tinySingletons.none] : List (Option ObjId))).occurs x ≤
      ([tinySingletons.none] : List ObjId).occurs x
    rw [slotIds_singleton]
    exact Nat.le_refl _
  have hslotErr : ∀ o ∈ slotIds tinyNonEmptyClientStart.items,
      o ∉ tinyNonEmptyClientStart.inv.errRefs := by
    intro o ho
    simp [tinyNonEmptyClientStart, Invocation.errRefs]
  have hstart : TinyInvariant tinySingletons Mem.empty tinyNonEmptyClientStart := by
    refine ⟨hms, Mem.empty_WF, rfl, hread, hbytes, ?_, ?_, ?_, hslotBound, hslotErr⟩
    · dsimp [tinyNonEmptyClientStart, tinyLiteralStart, tinyCursorOfMem]
      omega
    · change ([some tinySingletons.none] : List (Option ObjId)).length ≤
        tinyItemCapacity
      decide
    · change ([] : List Nat).length ≤ tinyCodeCapacity
      decide
  have hinit : TinyKeyInvariant tinySingletons Mem.empty ks :=
    tinyKeyInitial_invariant (S := tinySingletons) (m0 := Mem.empty) hstart
  have hitemsPre : ks.st.items ≠ [] := by
    simp [ks, tinyKeyInitialState, tinyNonEmptyClientStart]
  have hownedPre : ks.st.inv.owned ≠ [] := by
    simp [ks, tinyKeyInitialState, tinyNonEmptyClientStart]
  have hlive : ks.kc.enabled = true → 1 ≤ keyCacheMaxLen →
      ks.st.inv.heap.live tinySingletons.none = true := by
    intro _ _
    exact multiSafe_none_live (S := tinySingletons) hinit.tiny.multiSafe
  have herrObj : ks.kc.enabled = true → 1 ≤ keyCacheMaxLen →
      tinySingletons.none ∉ ks.st.inv.errRefs := by
    intro _ _
    simp [ks, tinyKeyInitialState, tinyNonEmptyClientStart, Invocation.errRefs]
  have hstore := tinyKeyStore_invariant_nonempty (S := tinySingletons)
    (m0 := Mem.empty) (ks := ks) (hinv := hinit)
    (bytes := [0x61]) (len := 1) (obj := tinySingletons.none)
    (hlen := by decide) (hlive := hlive) (herrObj := herrObj)
  obtain ⟨hInvPost, hMSPost, hmono⟩ := hstore
  have hitemsPost :
      (tinyKeyStoreState ks [0x61] 1 tinySingletons.none).st.items ≠ [] := by
    rw [tinyKeyStoreState_st_items]
    exact hitemsPre
  have hpreOcc : ks.st.inv.owned.occurs tinySingletons.none = 1 := by
    have hown : ks.st.inv.owned = [tinySingletons.none] := by
      simp [ks, tinyKeyInitialState, tinyNonEmptyClientStart]
    rw [hown, occurs_singleton_local]
    simp
  have hpostPos : 0 <
      (tinyKeyStoreState ks [0x61] 1 tinySingletons.none).st.inv.owned.occurs
        tinySingletons.none := by
    omega
  have hownedPost :
      (tinyKeyStoreState ks [0x61] 1 tinySingletons.none).st.inv.owned ≠ [] := by
    intro hnil
    have hm := mem_of_occurs_pos_local hpostPos
    rw [hnil] at hm
    cases hm
  exact ⟨hinit, hinit.tiny.multiSafe, hitemsPre, hownedPre,
    hInvPost, hMSPost, hitemsPost, hownedPost⟩

theorem tinyMaterializeKeyBegin_contract {S : Singletons} {m0 : Mem} {st : TinyBuilderState} (hinv : TinyInvariant S m0 st) (n : Nat) : let ks := tinyKeyInitialState st; (tinyBoundBytes < n → tinyMaterializeKeyBegin ks n = none) ∧ (¬ tinyBoundBytes < n → ∃ ks', tinyMaterializeKeyBegin ks n = some ks') ∧ (∀ ks', tinyMaterializeKeyBegin ks n = some ks' → TinyKeyInvariant S m0 ks' ∧ Invocation.MultiSafe S ks'.st.inv ∧ ks'.st = st ∧ ks'.kc.single = ks.kc.single ∧ ks'.kc.table = ks.kc.table ∧ ks'.kc.ids = ks.kc.ids ∧ ks'.kc.tornDown = ks.kc.tornDown ∧ ks'.kc.misses = 0 ∧ (ks.kc.tornDown = true → ks'.kc.enabled = false) ∧ (ks.kc.tornDown = false → ks'.kc.enabled = decide (n ≤ keyCacheDocLimit))) := by
  dsimp only
  constructor
  · intro hlt
    unfold tinyMaterializeKeyBegin
    rw [if_pos hlt]
  constructor
  · intro hge
    refine ⟨tinyKeyBeginState n (tinyKeyInitialState st), ?_⟩
    unfold tinyMaterializeKeyBegin
    rw [if_neg hge]
  · intro ks' hsome
    have hltFalse : ¬ tinyBoundBytes < n := by
      intro hlt
      have hnone : tinyMaterializeKeyBegin (tinyKeyInitialState st) n = none := by
        unfold tinyMaterializeKeyBegin
        rw [if_pos hlt]
      rw [hnone] at hsome
      cases hsome
    have hks' : tinyKeyBeginState n (tinyKeyInitialState st) = ks' := by
      unfold tinyMaterializeKeyBegin at hsome
      rw [if_neg hltFalse] at hsome
      exact Option.some.inj hsome
    subst ks'
    have hinit : TinyKeyInvariant S m0 (tinyKeyInitialState st) :=
      tinyKeyInitial_invariant (S := S) (m0 := m0) hinv
    have hb := tinyKeyBegin_contract (S := S) (m0 := m0) hinit n
    dsimp only at hb
    rcases hb with ⟨hInv, hsingle, htable, hids, htd, hmiss, htdT, htdF, hst⟩
    exact ⟨hInv, hInv.tiny.multiSafe, hst, hsingle, htable, hids, htd,
      hmiss, htdT, htdF⟩

theorem witness_tinyMaterializeKeyBegin : let m := (tinyDocArena []).2; let st := tinyLiteralStart m (tinyDocArena []).1 0; let ks := tinyKeyInitialState st; ∃ ks', tinyMaterializeKeyBegin ks 0 = some ks' ∧ TinyKeyInvariant tinySingletons m ks' ∧ ks'.kc.enabled = true := by
  dsimp only
  let m := (tinyDocArena []).2
  let st := tinyLiteralStart m (tinyDocArena []).1 0
  let ks := tinyKeyInitialState st
  have hwf : m.WF := tinyDocArena_wf []
  have hread : ∀ i, i < 0 → (tinyDocArena []).1.Readable m i := by
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  have hstart : TinyInvariant tinySingletons m st :=
    tinyLiteralStart_invariant (m := m) (doc := (tinyDocArena []).1) (n := 0)
      hwf hread
  have hinit : TinyKeyInvariant tinySingletons m ks :=
    tinyKeyInitial_invariant (S := tinySingletons) (m0 := m) hstart
  have hb := tinyKeyBegin_contract (S := tinySingletons) (m0 := m)
    (ks := ks) hinit 0
  dsimp only at hb
  refine ⟨tinyKeyBeginState 0 ks, ?_, hb.1, ?_⟩
  · unfold tinyMaterializeKeyBegin
    rw [if_neg (Nat.not_lt_zero tinyBoundBytes)]
  · rcases hb with ⟨-, -, -, -, -, -, -, htdF, -⟩
    have htd0 : ks.kc.tornDown = false := rfl
    have hen := htdF htd0
    have hdec : decide (0 ≤ keyCacheDocLimit) = true := by decide
    rw [hen, hdec]

theorem witness_tinyAsciiStringClientSound (S : Singletons) (m0 : Mem) : TinyAsciiStringClientSound S m0 tinyWitnessAsciiError := by
  unfold TinyAsciiStringClientSound
  intro ks hinv bytes len
  dsimp only [tinyWitnessAsciiError]
  constructor
  · intro f st' h
    injection h with _ hst
    have hst' : st' = ks := hst.symm
    subst st'
    exact ⟨hinv, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro obj st' h
    injection h with hf hst
    cases hf

theorem tinyStringKeyedAsciiStep_contract {S : Singletons} {m0 : Mem} {newAscii : TinyKeyClientState → List UInt8 → Nat → Except Fail ObjId × TinyKeyClientState} (hnew : TinyAsciiStringClientSound S m0 newAscii) {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {bytes : List UInt8} {len : Nat} (hlen : len ≤ bytes.length) (isKey : Bool) : let out := tinyStringKeyedAsciiStep newAscii isKey bytes len ks; TinyKeyInvariant S m0 out.2 ∧ Invocation.MultiSafe S out.2.st.inv ∧ out.2.st.mem = ks.st.mem ∧ out.2.st.doc = ks.st.doc ∧ out.2.st.cur = ks.st.cur ∧ out.2.st.items = ks.st.items ∧ out.2.st.codes = ks.st.codes ∧ ((∃ e : TinySourceError, out.1 = .error e) ∨ ∃ o : ObjId, out.1 = .ok o) ∧ (∀ o : ObjId, out.1 = .ok o → o ∈ out.2.st.inv.owned ∧ o ∉ out.2.st.inv.errRefs) := by
  unfold tinyStringKeyedAsciiStep
  dsimp only
  by_cases hg : (isKey && decide (len ≤ keyCacheMaxLen)) = true
  · rw [if_pos hg]
    have hlk := tinyKeyLookupStep_contract (S := S) (m0 := m0)
      (ks := ks) hinv hlen
    dsimp only at hlk
    cases hlookup : tinyKeyLookupStep ks bytes len with
    | mk hit lk2 =>
      have hlk2st : lk2.st = ks.st := by
        simpa [hlookup] using tinyKeyLookupStep_st ks bytes len
      simp only [hlookup] at hlk
      rcases hlk with ⟨hInvLk, hMSLk, hHit, hMiss⟩
      simp only [hlookup]
      cases hit with
      | some key =>
        dsimp only
        obtain ⟨hkeyIds, -, hidsLk, -, -⟩ := hHit key rfl
        have hkeyIdsLk : key ∈ lk2.kc.ids := by
          rw [hidsLk]
          exact hkeyIds
        have hret := tinyKeyRetainStep_contract (S := S) (m0 := m0)
          (ks := lk2) hInvLk hkeyIdsLk
        obtain ⟨hInvRet, hMSRet, hoccRet, herrRet⟩ := hret
        refine ⟨hInvRet, hMSRet, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨key, rfl⟩, ?_⟩
        · rw [tinyKeyRetainStep_st_mem, hlk2st]
        · rw [tinyKeyRetainStep_st_doc, hlk2st]
        · rw [tinyKeyRetainStep_st_cur, hlk2st]
        · rw [tinyKeyRetainStep_st_items, hlk2st]
        · rw [tinyKeyRetainStep_st_codes, hlk2st]
        · intro o ho
          injection ho with hko
          have hko' : o = key := hko.symm
          subst o
          constructor
          · apply mem_of_occurs_pos_local
            rw [hoccRet]
            omega
          · intro herr
            rw [herrRet, hlk2st] at herr
            exact hinv.cache.err_disjoint key hkeyIds herr
      | none =>
        dsimp only
        have hnewLk := hnew lk2 hInvLk bytes len
        dsimp only at hnewLk
        cases hr : newAscii lk2 bytes len with
        | mk res st' =>
          cases res with
          | error f =>
            dsimp only
            obtain ⟨hInv', hmem', hdoc', hcur', hitems', hcodes', hkc'⟩ :=
              hnewLk.1 f st' hr
            refine ⟨hInv', hInv'.tiny.multiSafe, ?_, ?_, ?_, ?_, ?_,
              Or.inl ⟨.fail f, rfl⟩, ?_⟩
            · rw [hmem', hlk2st]
            · rw [hdoc', hlk2st]
            · rw [hcur', hlk2st]
            · rw [hitems', hlk2st]
            · rw [hcodes', hlk2st]
            · intro o ho
              cases ho
          | ok obj =>
            dsimp only
            obtain ⟨hInvS, hmemS, hdocS, hcurS, hitemsS, hcodesS, hkcS,
              hliveS, herrS, hoccS⟩ := hnewLk.2 obj st' hr
            have hstore := tinyKeyStore_invariant_nonempty (S := S) (m0 := m0)
              (ks := st') (bytes := bytes) (len := len) (obj := obj)
              hInvS hlen (fun _ _ => hliveS) (fun _ _ => herrS)
            obtain ⟨hInvPost, hMSPost, hMono⟩ := hstore
            refine ⟨hInvPost, hMSPost, ?_, ?_, ?_, ?_, ?_,
              Or.inr ⟨obj, rfl⟩, ?_⟩
            · rw [tinyKeyStoreState_st_mem, hmemS, hlk2st]
            · rw [tinyKeyStoreState_st_doc, hdocS, hlk2st]
            · rw [tinyKeyStoreState_st_cur, hcurS, hlk2st]
            · rw [tinyKeyStoreState_st_items, hitemsS, hlk2st]
            · rw [tinyKeyStoreState_st_codes, hcodesS, hlk2st]
            · intro o ho
              injection ho with hko
              have hko' : o = obj := hko.symm
              subst o
              constructor
              · apply mem_of_occurs_pos_local
                have hoccPos : 0 < st'.st.inv.owned.occurs obj := by
                  rw [hoccS obj]
                  have hif : (if obj = obj then (1 : Nat) else 0) = 1 := by
                    simp
                  rw [hif]
                  omega
                omega
              · intro herr
                have herrEq : (tinyKeyStoreState st' bytes len obj).st.inv.err =
                    st'.st.inv.err := by
                  unfold tinyKeyStoreState
                  dsimp only
                  exact keyCacheStore_err_eq st'.kc st'.st.inv bytes len obj
                have herrRefs :
                    (tinyKeyStoreState st' bytes len obj).st.inv.errRefs =
                      st'.st.inv.errRefs := by
                  unfold Invocation.errRefs
                  rw [herrEq]
                rw [herrRefs] at herr
                exact herrS herr
  · rw [if_neg hg]
    have hnewKs := hnew ks hinv bytes len
    dsimp only at hnewKs
    cases hr : newAscii ks bytes len with
    | mk res st' =>
      cases res with
      | error f =>
        dsimp only
        obtain ⟨hInv', hmem', hdoc', hcur', hitems', hcodes', hkc'⟩ :=
          hnewKs.1 f st' hr
        refine ⟨hInv', hInv'.tiny.multiSafe, hmem', hdoc', hcur', hitems',
          hcodes', Or.inl ⟨.fail f, rfl⟩, ?_⟩
        intro o ho
        cases ho
      | ok obj =>
        dsimp only
        obtain ⟨hInvS, hmemS, hdocS, hcurS, hitemsS, hcodesS, hkcS,
          hliveS, herrS, hoccS⟩ := hnewKs.2 obj st' hr
        refine ⟨hInvS, hInvS.tiny.multiSafe, hmemS, hdocS, hcurS, hitemsS,
          hcodesS, Or.inr ⟨obj, rfl⟩, ?_⟩
        intro o ho
        injection ho with hko
        have hko' : o = obj := hko.symm
        subst o
        constructor
        · apply mem_of_occurs_pos_local
          rw [hoccS obj]
          have hif : (if obj = obj then (1 : Nat) else 0) = 1 := by simp
          rw [hif]
          omega
        · exact herrS

theorem witness_tinyStringKeyedAsciiStep : let m := (tinyDocArena []).2; let ks := tinyKeyInitialState (tinyLiteralStart m (tinyDocArena []).1 0); let out := tinyStringKeyedAsciiStep tinyWitnessAsciiError false [] 0 ks; (∃ e : TinySourceError, out.1 = .error e) ∧ TinyKeyInvariant tinySingletons m out.2 := by
  dsimp only
  let m := (tinyDocArena []).2
  let st := tinyLiteralStart m (tinyDocArena []).1 0
  let ks := tinyKeyInitialState st
  have hwf : m.WF := tinyDocArena_wf []
  have hread : ∀ i, i < 0 → (tinyDocArena []).1.Readable m i := by
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  have hstart : TinyInvariant tinySingletons m st :=
    tinyLiteralStart_invariant (m := m) (doc := (tinyDocArena []).1) (n := 0)
      hwf hread
  have hinit : TinyKeyInvariant tinySingletons m ks :=
    tinyKeyInitial_invariant (S := tinySingletons) (m0 := m) hstart
  refine ⟨⟨.fail .pyError, ?_⟩, ?_⟩
  · rfl
  · exact hinit

/-! ## Exact source call-site pins -/

def tinyKeyCacheCallSiteSourceText : String :=
  "                if (!high) {\n" ++
  "                    if (is_key and len <= key_cache_max_len) {\n" ++
  "                        if (zigolean_keycache_lookup(body, len)) |key| {\n" ++
  "                            dom.retainCached(key);\n" ++
  "                            return key;\n" ++
  "                        }\n" ++
  "                    }\n" ++
  "                    const obj = try dom.newAsciiString(body, len);\n" ++
  "                    if (is_key and len <= key_cache_max_len)\n" ++
  "                        zigolean_keycache_store(body, len, obj);\n" ++
  "                    return obj;\n" ++
  "                }"

def tinyKeyCacheCallSitePin : TinySourcePin :=
  { symbol := "Tiny.string.key-cache call site"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 236
    endLine := 247
    text := tinyKeyCacheCallSiteSourceText }

def tinyCoreMaterializeSourceText : String :=
  "fn materializeTiny(doc: [*]const u8, n: u64) callconv(.c) ?*PyObject {\n" ++
  "    // The exported entry owns its precondition: a wider offer from a future\n" ++
  "    // caller must not index past the fixed slot arrays.\n" ++
  "    if (n > tiny_bound) return null;\n" ++
  "    zigolean_keycache_begin(n);\n" ++
  "    var t = Tiny{ .doc = doc, .n = n };\n" ++
  "    return t.run() catch {\n" ++
  "        dom.clearError();\n" ++
  "        return null;\n" ++
  "    };\n" ++
  "}"

def tinyMaterializeTinyPin : TinySourcePin :=
  { symbol := "materializeTiny"
    path := "python/src/zigolean_tiny_ext.zig"
    startLine := 527
    endLine := 537
    text := tinyCoreMaterializeSourceText }

def tinyCoreClientSourcePins : List TinySourcePin :=
  [tinyKeyCacheCallSitePin, tinyMaterializeTinyPin]

private def tinyCoreJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ tinyCoreJoinLines xs

private def tinyCoreSliceText? (src : String) (startLine endLine : Nat) :
    Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (tinyCoreJoinLines seg) else none

#eval do
  for pin in tinyCoreClientSourcePins do
    let src ← IO.FS.readFile pin.path
    match tinyCoreSliceText? src pin.startLine pin.endLine with
    | none =>
        throw (IO.userError
          s!"tiny core client source pin range missing: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})")
    | some actual =>
        if actual != pin.text then
          throw (IO.userError
            s!"tiny core client source pin text mismatch: {pin.path}:{pin.startLine}-{pin.endLine} ({pin.symbol})")
  IO.println s!"tiny core client source pins: {tinyCoreClientSourcePins.length} rows match exactly"

#print axioms tinyTrailingJunk_contract
#print axioms tinyClearError_contract
#print axioms tinyKeyInitial_invariant
#print axioms tinyKeyRetain_contract
#print axioms tinyKeyRetainStep_contract
#print axioms tinyKeyBegin_contract
#print axioms tinyKeyLookupStep_contract
#print axioms tinyKeyStore_contract
#print axioms tinyKeyStore_invariant
#print axioms tinyKeyStore_contract_empty
#print axioms tinyKeyClear_contract
#print axioms tinyKeyClearError_contract
#print axioms tinyKeyErrorPath_contract
#print axioms tinyKeyStore_invariant_nonempty
#print axioms witness_tinyKeyStore_nonempty
#print axioms tinyMaterializeKeyBegin_contract
#print axioms witness_tinyMaterializeKeyBegin
#print axioms witness_tinyAsciiStringClientSound
#print axioms tinyStringKeyedAsciiStep_contract
#print axioms witness_tinyStringKeyedAsciiStep

end Zjson.MemoryBridge
