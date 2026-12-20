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
  and an unconditional store invariant only for an empty parent item frame
  (`tinyKeyStore_contract_empty`);
* a conditional store invariant for a non-empty parent item frame, requiring
  the post-store combined slot-plus-cache bound `hkeep` explicitly.

Not proved here (blockers for `zigolean_tiny_materialize`):
* deriving `hkeep` from `KeyCacheStorePost` for the shipped
  `Tiny.object`/`Tiny.string(true)` call site (`zigolean_tiny_ext.zig:191,
  238-245`), where the parent item frame is non-empty;
* carrying `TinyKeyClientState` through the method interface and invoking the
  standalone `zigolean_keycache_begin(n)` contract inside the materialize
  wrapper (`zigolean_tiny_ext.zig:531`);
* source denotations and source-faithful composition for the non-literal tiny
  methods and the full builder; `TinyLiteralPilot` models `Tiny.literal` as a
  literal-only slice of `Tiny.run`/`Tiny.value` and proves acceptance of
  `true`, distinct from the still-open full builder. Standalone scalar helper
  denotations exist in `TinySourcePilot`, but their integration into full
  method semantics remains open.
-/
import Zjson.MemoryBridge.TinySlots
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
slot-plus-cache occurrence bound `hkeep` as an explicit premise. The only
unconditional store-composition theorem is `tinyKeyStore_contract_empty`
(empty parent item frame). Deriving `hkeep` from `KeyCacheStorePost` for the
non-empty `Tiny.object`/`Tiny.string(true)` call-site is a recorded blocker. -/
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

end Zjson.MemoryBridge
