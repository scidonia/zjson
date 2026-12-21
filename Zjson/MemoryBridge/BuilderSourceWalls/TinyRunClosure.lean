/-
Source-level run closure for the bounded tiny builder
(`python/src/zigolean_tiny_ext.zig:115-137,527-537`).

The module defines the fuel-indexed `Tiny.value` dispatch, the full `Tiny.run`
step with trailing-whitespace and trailing-junk handling, the key-paired
`materializeTiny` wrapper model, and the source postcondition relating the
wrapper to the full run.  The theorem statements cover the fuel adequacy of
`Tiny.value`, the key-paired trailing-junk release, the full `Tiny.run`
composition, the combined errdefer/`clearError` path, the start-state invariant
including `zigolean_keycache_begin`, key-paired wrapper admissibility, the
complete `materializeTiny` source contract, concrete accepting witnesses, and
the final manifest-closure statement.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinySourceBoundary
import Zjson.MemoryBridge.BuilderSourceWalls.TinyHelperDenotations
import Zjson.MemoryBridge.BuilderSourceWalls.TinyContainerMethods
import Zjson.MemoryBridge.BuilderSourceWalls.TinyStringMethods
import Zjson.MemoryBridge.BuilderSourceWalls.TinyScalarMethods
import Zjson.MemoryBridge.TinyRunCore
import Zjson.MemoryBridge.TinyCoreClient
import Zjson.MemoryBridge.TinyKeyCache
import Zjson.MemoryBridge.FusedExtSourceContracts
import Zjson.MemoryBridge.TinyBuilderCore
import Zjson.MemoryBridge.TinyLiteralPilot
import Zjson.MemoryBridge.TinySourcePilot
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.BuilderSourceWalls
import Zjson.MemoryBridge.DictOwnership

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## Closure vocabulary -/

/-- `Tiny.skipWs` lifted to the paired key-cache client state. -/
def tinyKeySkipWsStep (ks : TinyKeyClientState) : TinyKeyClientState :=
  { ks with st := tinySkipWsStep ks.st }

/-- Fuel-indexed source recursion for `Tiny.value`: at `fuel + 1` each
container branch receives the fuel-decremented child `Tiny.value` callback and
the object branch uses `Tiny.string(true)` for its quoted keys. -/
def tinyValueFuel (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) :
    Nat → TinyKeyClientState → TinyResult ObjId × TinyKeyClientState
  | 0, ks => (.error .fallback, ks)
  | fuel + 1, ks =>
      if ks.st.cur.i ≥ ks.st.cur.n then (.error .fallback, ks)
      else if ks.st.cur.bytes ks.st.cur.i = 0x7B then
        tinyObjectStep S E ops (tinyValueFuel S E ops fuel)
          (tinyStringStep S E ops true) ks
      else if ks.st.cur.bytes ks.st.cur.i = 0x5B then
        tinyArrayStep S E ops (tinyValueFuel S E ops fuel) ks
      else if ks.st.cur.bytes ks.st.cur.i = 0x22 then
        tinyStringStep S E ops false ks
      else if ks.st.cur.bytes ks.st.cur.i = 0x2D ∨
          (0x30 ≤ ks.st.cur.bytes ks.st.cur.i ∧
            ks.st.cur.bytes ks.st.cur.i ≤ 0x39) then
        tinyNumberStep S E ops ks
      else if ks.st.cur.bytes ks.st.cur.i = 0x74 ∨
          ks.st.cur.bytes ks.st.cur.i = 0x66 ∨
          ks.st.cur.bytes ks.st.cur.i = 0x6E then
        tinyLiteralStepKey S E ops ks
      else (.error .fallback, ks)

/-- `Tiny.value` at the remaining document length as fuel, with the
end-of-input guard. -/
def tinyFullValueStep (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) : TinyResult ObjId × TinyKeyClientState :=
  if ks.st.cur.i ≥ ks.st.cur.n then (.error .fallback, ks)
  else tinyValueFuel S E ops (ks.st.cur.n - ks.st.cur.i + 1) ks

/-- The source `Tiny.run` trailing-junk path lifted to the paired key-cache
client state: release one owned result and return a source fallback. -/
def tinyKeyTrailingJunkState (ks : TinyKeyClientState) (o : ObjId) :
    TinyKeyClientState :=
  { ks with st := tinyTrailingJunkState ks.st o }

/-- The full `Tiny.run` source step (`zigolean_tiny_ext.zig:115-124`). -/
def tinyFullRunStep (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) : TinyResult ObjId × TinyKeyClientState :=
  let ks0 := tinyKeySkipWsStep ks
  let r := tinyFullValueStep S E ops ks0
  match r.1 with
  | .error e => (.error e, r.2)
  | .ok o =>
      let ks1 := tinyKeySkipWsStep r.2
      if ks1.st.cur.i = ks1.st.cur.n then (.ok o, ks1)
      else (.error .fallback, tinyKeyTrailingJunkState ks1 o)

/-- The paired start state at the entry of `materializeTiny`: the core start
state paired with the initial key cache and `zigolean_keycache_begin(n)`. -/
def tinyFullStart (S : Singletons) (inv0 : Invocation)
    (m : Mem) (doc : Ptr) (n : Nat) : TinyKeyClientState :=
  tinyKeyBeginState n (tinyKeyInitialState (tinyCoreStart S inv0 m doc n))

/-- The `materializeTiny` wrapper over a key-paired source run: the
wider-offer guard returns null untouched; a successful run allocates a handle
for the returned object, and a source error calls `clearError` and returns the
framed memory. -/
def tinyMaterializeOpsOfKeyRun (S : Singletons)
    (clearError : TinyKeyClientState → TinyKeyClientState)
    (start : Mem → Ptr → Nat → TinyKeyClientState)
    (run : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState) :
    TinyMaterializeOps :=
  { call := fun m doc n =>
      if tinyBoundBytes < n then (none, m)
      else
        let ks := start m doc n
        let out := run ks
        match out.1 with
        | .ok o =>
            let h := tinyAllocHandle out.2.st.mem o
            (some h.1, h.2)
        | .error _ =>
            let ks' := clearError out.2
            (none, ks'.st.mem) }

/-- The complete tiny-builder `materializeTiny` wrapper over the full source
run. -/
def tinyMaterializeFullOps (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) (inv0 : Invocation) : TinyMaterializeOps :=
  tinyMaterializeOpsOfKeyRun S tinyKeyClearErrorState
    (tinyFullStart S inv0)
    (tinyFullRunStep S E ops)

/-- The source-level postcondition of `materializeTiny`: outside the bound the
wrapper returns null untouched; within the bound it agrees with the full run,
returns a fresh handle with one added residual ownership occurrence on success,
and clears the error with restored residual ownership on every source error. -/
def TinyMaterializeSourcePost (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) (inv0 : Invocation)
    (op : TinyMaterializeOps) : Prop :=
  ∀ (m : Mem) (doc : Ptr) (n : Nat),
    m.WF → (∀ i, i < n → doc.Readable m i) →
      (64 < n → op.call m doc n = (none, m)) ∧
      (0 < n → n ≤ 64 →
        let ks := tinyFullStart S inv0 m doc n
        let out := tinyFullRunStep S E ops ks
        TinyFullRunContract S m ks out.2 out.1 ∧
        (∀ o : ObjId, out.1 = .ok o →
          let h := tinyAllocHandle out.2.st.mem o
          op.call m doc n = (some h.1, h.2) ∧
          h.1.prov.id ≠ doc.prov.id ∧
          tinyResidualOwned out.2 o = tinyResidualOwned ks o + 1 ∧
          out.2.st.inv.err = none ∧ o ∉ out.2.st.inv.errRefs) ∧
        (∀ e : TinySourceError, out.1 = .error e →
          op.call m doc n =
            (none, (tinyKeyClearErrorState out.2).st.mem) ∧
          (tinyKeyClearErrorState out.2).st.inv.err = none ∧
          (tinyKeyClearErrorState out.2).st.inv.errRefs = [] ∧
          ∀ x : ObjId,
            tinyResidualOwned (tinyKeyClearErrorState out.2) x =
              tinyResidualOwned ks x))

/-! ## Run and wrapper contracts -/

private theorem tinyKeyInvariant_fallback_err {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = [])
    (herr : ks.st.inv.err = none) :
    TinyMethodErrPost S m0 ks .fallback ks := by
  have herrRefs : ks.st.inv.errRefs = [] := by
    unfold Invocation.errRefs
    rw [herr]
  refine ⟨hinv, rfl, rfl, rfl, rfl, hitems, rfl, ?_, herrRefs, Or.inl rfl⟩
  intro x
  rfl

private theorem tinyKeySkipWsStep_invariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    TinyKeyInvariant S m0 (tinyKeySkipWsStep ks) := by
  refine ⟨tinySkipWsStep_invariant hinv.tiny, ?_, ?_⟩
  · simpa [tinyKeySkipWsStep, tinySkipWsStep] using hinv.cache
  · intro x
    simpa [tinyKeySkipWsStep, tinySkipWsStep] using hinv.combined x

private theorem tinyKeyRelease_emptyFrame {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = []) {o : ObjId}
    (hown : o ∈ ks.st.inv.owned)
    (herr : o ∉ ks.st.inv.errRefs)
    (hstrict : ks.kc.ids.occurs o < ks.st.inv.owned.occurs o) :
    let ks' := tinyKeyTrailingJunkState ks o
    TinyKeyInvariant S m0 ks' ∧
      Invocation.MultiSafe S ks'.st.inv ∧
      ks'.st.inv.owned.occurs o = ks.st.inv.owned.occurs o - 1 ∧
      ks'.st.inv.err = ks.st.inv.err ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = [] ∧
      ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
      (∀ x, x ≠ o →
        ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x) := by
  dsimp only
  let ks' := tinyKeyTrailingJunkState ks o
  change TinyKeyInvariant S m0 ks' ∧
    Invocation.MultiSafe S ks'.st.inv ∧
    ks'.st.inv.owned.occurs o = ks.st.inv.owned.occurs o - 1 ∧
    ks'.st.inv.err = ks.st.inv.err ∧
    ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
    ks'.st.cur = ks.st.cur ∧ ks'.st.items = [] ∧
    ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
    (∀ x, x ≠ o →
      ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x)
  have htiny' : TinyInvariant S m0 ks'.st :=
    hinv.tiny.releaseWithEmptyItems hitems hown herr
  have hms' : Invocation.MultiSafe S ks'.st.inv := htiny'.multiSafe
  have hocc : ks'.st.inv.owned.occurs o = ks.st.inv.owned.occurs o - 1 := by
    change (ks.st.inv.owned.removeFirstOwned o).occurs o =
      ks.st.inv.owned.occurs o - 1
    exact List.occurs_removeFirstOwned hown
  have hoccNe : ∀ x, x ≠ o →
      ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x := by
    intro x hx
    change (ks.st.inv.owned.removeFirstOwned o).occurs x =
      ks.st.inv.owned.occurs x
    exact List.occurs_removeFirstOwned_of_ne
      (l := ks.st.inv.owned) (o := o) (x := x) hx
  have herrEq : ks'.st.inv.err = ks.st.inv.err := rfl
  have hrefs : ks'.st.inv.errRefs = ks.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [herrEq]
  have hcache : KeyCacheValid S ks'.kc ks'.st.inv := by
    refine ⟨hinv.cache.single_len, hinv.cache.table_len,
      hinv.cache.slot_len, hinv.cache.bytes_len, hinv.cache.hash_bound,
      hinv.cache.misses_bound, hinv.cache.miss_disable,
      hinv.cache.torn_down_disabled, ?_, ?_, ?_, hms'⟩
    · intro x
      by_cases hxo : x = o
      · subst x
        rw [hocc]
        change ks.kc.ids.occurs o ≤ ks.st.inv.owned.occurs o - 1
        omega
      · rw [hoccNe x hxo]
        exact hinv.cache.owned_bound x
    · intro x hx hmem
      rw [hrefs] at hmem
      exact hinv.cache.err_disjoint x hx hmem
    · intro x hx
      by_cases hxo : x = o
      · subst x
        have hliveOld := hinv.cache.live o hx
        cases hl : ks.st.inv.heap.lookup o with
        | none =>
            simp [Heap.live, hl] at hliveOld
        | some c =>
            have hmem : (o, c) ∈ ks.st.inv.heap :=
              Heap.mem_of_lookup hl
            have hb := List.all_eq_true.mp
              (show ks.st.inv.heap.all
                  (fun e => decide (ks.st.inv.referenceCountMulti e.1 ≤
                    e.2.refcnt ∨ e.2.immortal = true)) = true from
                hinv.tiny.multiSafe.2.2.2.2)
              (o, c) hmem
            rw [decide_eq_true_eq] at hb
            have hposIds : 0 < ks.kc.ids.occurs o :=
              List.occurs_pos_of_mem hx
            have hmulti : 2 ≤ ks.st.inv.owned.occurs o := by omega
            have hbig : 2 ≤ c.refcnt ∨ c.immortal = true := by
              rcases hb with hle | himm
              · left
                dsimp only at hle
                unfold Invocation.referenceCountMulti at hle
                rw [Invocation.multiplicity_eq_occurs] at hle
                omega
              · right
                exact himm
            change (ks.st.inv.heap.dropEdge o).live o = true
            exact Heap.live_dropEdge_self hl hbig
      · change (ks.st.inv.heap.dropEdge o).live x = true
        rw [Heap.live_dropEdge_of_ne ks.st.inv.heap (o := o) (x := x) hxo]
        exact hinv.cache.live x hx
  have hcombined : ∀ x, (slotIds ks'.st.items).occurs x +
      ks'.kc.ids.occurs x ≤ ks'.st.inv.owned.occurs x := by
    intro x
    have hitems' : ks'.st.items = [] := by
      change ks.st.items = []
      exact hitems
    rw [hitems']
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    rw [hz, Nat.zero_add]
    exact hcache.owned_bound x
  have hkey : TinyKeyInvariant S m0 ks' := ⟨htiny', hcache, hcombined⟩
  refine ⟨hkey, hms', hocc, herrEq, rfl, rfl, rfl, ?_, rfl, rfl, hoccNe⟩
  change ks.st.items = []
  exact hitems

/-- Full `Tiny.value` first-byte dispatch and fuel adequacy. -/
theorem tinyValueFuel_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops) :
    (∀ (fuel : Nat) (m0 : Mem),
      TinyFullMethodSpec S m0 (tinyValueFuel S E ops fuel)) ∧
    (∀ m0 : Mem, TinyFullMethodSpec S m0 (tinyFullValueStep S E ops)) := by
  have hfuel : ∀ (fuel : Nat) (m0 : Mem),
      TinyFullMethodSpec S m0 (tinyValueFuel S E ops fuel) := by
    intro fuel
    induction fuel with
    | zero =>
        intro m0 ks hinv hitems herr hi hn
        unfold tinyValueFuel
        dsimp only
        refine ⟨?_, ?_⟩
        · intro o ho
          cases ho
        · intro e he
          cases he
          exact tinyKeyInvariant_fallback_err hinv hitems herr
    | succ fuel ih =>
        intro m0 ks hinv hitems herr hi hn
        unfold tinyValueFuel
        dsimp only
        have hnge : ¬ ks.st.cur.i ≥ ks.st.cur.n := by omega
        rw [if_neg hnge]
        by_cases hobj : ks.st.cur.bytes ks.st.cur.i = 0x7B
        · rw [if_pos hobj]
          have hstep := tinyObjectStep_contract (S := S) (E := E) (ops := ops)
            hspec (tinyValueFuel S E ops fuel) (tinyStringStep S E ops true)
            (fun m0 => ih m0)
            (fun m0 => tinyStringStep_contract (S := S) (E := E)
              (ops := ops) hspec true m0) m0
          exact hstep ks hinv hitems herr hi hn
        · rw [if_neg hobj]
          by_cases harr : ks.st.cur.bytes ks.st.cur.i = 0x5B
          · rw [if_pos harr]
            have hstep := tinyArrayStep_contract (S := S) (E := E) (ops := ops)
              hspec (tinyValueFuel S E ops fuel) (fun m0 => ih m0) m0
            exact hstep ks hinv hitems herr hi hn
          · rw [if_neg harr]
            by_cases hstr : ks.st.cur.bytes ks.st.cur.i = 0x22
            · rw [if_pos hstr]
              exact tinyStringStep_contract (S := S) (E := E) (ops := ops)
                hspec false m0 ks hinv hitems herr hi hn
            · rw [if_neg hstr]
              by_cases hnum : ks.st.cur.bytes ks.st.cur.i = 0x2D ∨
                  (0x30 ≤ ks.st.cur.bytes ks.st.cur.i ∧
                    ks.st.cur.bytes ks.st.cur.i ≤ 0x39)
              · rw [if_pos hnum]
                exact tinyNumberStep_contract (S := S) (E := E) (ops := ops)
                  hspec m0 ks hinv hitems herr hi hn
              · rw [if_neg hnum]
                by_cases hlit : ks.st.cur.bytes ks.st.cur.i = 0x74 ∨
                    ks.st.cur.bytes ks.st.cur.i = 0x66 ∨
                    ks.st.cur.bytes ks.st.cur.i = 0x6E
                · rw [if_pos hlit]
                  exact tinyLiteralStepKey_contract (S := S) (E := E)
                    (ops := ops) hspec m0 ks hinv hitems herr hi hn
                · rw [if_neg hlit]
                  refine ⟨?_, ?_⟩
                  · intro o ho
                    cases ho
                  · intro e he
                    cases he
                    exact tinyKeyInvariant_fallback_err hinv hitems herr
  refine ⟨hfuel, ?_⟩
  intro m0 ks hinv hitems herr hi hn
  unfold tinyFullValueStep
  dsimp only
  by_cases hend : ks.st.cur.i ≥ ks.st.cur.n
  · rw [if_pos hend]
    refine ⟨?_, ?_⟩
    · intro o ho
      cases ho
    · intro e he
      cases he
      exact tinyKeyInvariant_fallback_err hinv hitems herr
  · rw [if_neg hend]
    have hi' : ks.st.cur.i < ks.st.cur.n := by omega
    exact hfuel (ks.st.cur.n - ks.st.cur.i + 1) m0 ks
      hinv hitems herr hi' hn

/-- Key-paired trailing-junk release contract. -/
theorem tinyKeyTrailingJunk_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = []) {o : ObjId} {c : HeapObject}
    {w : RefcountWord} (ho_nc : o ∉ ks.kc.ids)
    (hown : o ∈ ks.st.inv.owned)
    (herr : o ∉ ks.st.inv.errRefs)
    (hl : ks.st.inv.heap.lookup o = some c)
    (hword : ReleaseWordMatches w c) :
    let ks' := tinyKeyTrailingJunkState ks o
    TinyKeyInvariant S m0 ks' ∧ Invocation.MultiSafe S ks'.st.inv ∧
    ks'.st.inv.owned.occurs o = ks.st.inv.owned.occurs o - 1 ∧
    ks'.st.inv.err = ks.st.inv.err ∧ ks'.st.mem = ks.st.mem ∧
    ks'.st.doc = ks.st.doc ∧ ks'.st.cur = ks.st.cur ∧
    ks'.st.items = [] ∧ ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
    (c.immortal = true → ks'.st.inv.heap.lookup o = some c) ∧
    (c.immortal = false ∧ 0 < c.refcnt →
      (c.refcnt = 1 → ks'.st.inv.heap.lookup o = none) ∧
      (1 < c.refcnt →
        ks'.st.inv.heap.lookup o = some { c with refcnt := c.refcnt - 1 })) := by
  dsimp only
  have hstrict : ks.kc.ids.occurs o < ks.st.inv.owned.occurs o := by
    have hz : ks.kc.ids.occurs o = 0 :=
      List.occurs_eq_zero_of_not_mem ho_nc
    have hp : 0 < ks.st.inv.owned.occurs o :=
      List.occurs_pos_of_mem hown
    omega
  have hrel := tinyKeyRelease_emptyFrame (S := S) (m0 := m0)
    (ks := ks) hinv hitems hown herr hstrict
  dsimp only at hrel
  obtain ⟨hkey, hms, hocc, herrEq, hmem, hdoc, hcur, hitems', hcodes, hkc,
    _⟩ := hrel
  have hbase := tinyTrailingJunk_contract (S := S) (m0 := m0)
    (st := ks.st) hinv.tiny hitems hown herr hl hword
  dsimp only at hbase
  obtain ⟨_, _, _, _, _, _, _, _, _, himm, hdec⟩ := hbase
  refine ⟨hkey, hms, hocc, herrEq, hmem, hdoc, hcur, hitems', hcodes, hkc,
    himm, hdec⟩

private theorem tinyFullValueStep_spec {S : Singletons} {E : Env} {m0 : Mem}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (herr : ks.st.inv.err = none) (hitems : ks.st.items = [])
    (hn : ks.st.cur.n ≤ tinyBoundBytes) :
    let out := tinyFullValueStep S E ops ks
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  unfold tinyFullValueStep
  dsimp only
  by_cases hend : ks.st.cur.i ≥ ks.st.cur.n
  · rw [if_pos hend]
    refine ⟨?_, ?_⟩
    · intro o ho
      cases ho
    · intro e he
      cases he
      exact tinyKeyInvariant_fallback_err hinv hitems herr
  · rw [if_neg hend]
    have hi : ks.st.cur.i < ks.st.cur.n := by omega
    have h := (tinyValueFuel_contract (S := S) (E := E) (ops := ops) hspec).2
      m0 ks hinv hitems herr hi hn
    dsimp only at h
    unfold tinyFullValueStep at h
    rw [if_neg hend] at h
    exact h

private theorem tinyResidualOwned_skipWsStep (ks : TinyKeyClientState)
    (x : ObjId) :
    tinyResidualOwned (tinyKeySkipWsStep ks) x = tinyResidualOwned ks x := rfl

private theorem tinyFullRunStep_contract_strong {S : Singletons} {E : Env}
    {m0 : Mem} {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops)
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (herr : ks.st.inv.err = none) (hitems : ks.st.items = [])
    (hn : ks.st.cur.n ≤ tinyBoundBytes) :
    let out := tinyFullRunStep S E ops ks
    TinyFullRunContract S m0 ks out.2 out.1 ∧
    (∀ o, out.1 = .ok o →
      o ∈ out.2.st.inv.owned ∧ out.2.st.inv.err = none ∧
      o ∉ out.2.st.inv.errRefs ∧ out.2.st.items = [] ∧
      (∀ x, tinyResidualOwned out.2 x =
        tinyResidualOwned ks x + (if x = o then 1 else 0))) ∧
    (∀ e, out.1 = .error e →
      ∀ x, tinyResidualOwned out.2 x = tinyResidualOwned ks x) := by
  unfold tinyFullRunStep
  dsimp only
  let ks0 := tinyKeySkipWsStep ks
  have h0key : TinyKeyInvariant S m0 ks0 := tinyKeySkipWsStep_invariant hinv
  have h0mem : ks0.st.mem = ks.st.mem := rfl
  have h0doc : ks0.st.doc = ks.st.doc := rfl
  have h0n : ks0.st.cur.n = ks.st.cur.n := rfl
  have h0bytes : ks0.st.cur.bytes = ks.st.cur.bytes := rfl
  have h0items : ks0.st.items = [] := by
    rw [show ks0.st.items = ks.st.items from rfl, hitems]
  have h0codes : ks0.st.codes = ks.st.codes := rfl
  have h0inv : ks0.st.inv = ks.st.inv := rfl
  have h0err : ks0.st.inv.err = none := by rw [h0inv]; exact herr
  have h0bound : ks0.st.cur.n ≤ tinyBoundBytes := by rw [h0n]; exact hn
  have hvalSpec := tinyFullValueStep_spec (S := S) (E := E) (m0 := m0)
    (ops := ops) hspec h0key h0err h0items h0bound
  dsimp only at hvalSpec
  cases hr : tinyFullValueStep S E ops ks0 with
  | mk res ksV =>
    rw [hr] at hvalSpec
    dsimp only at hvalSpec
    cases res with
    | error e =>
      dsimp only
      obtain ⟨hInvV, hmemV, hdocV, hnV, hbV, hitemsV, hcodesV,
        hresEqV, _, _⟩ := hvalSpec.2 e rfl
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨Or.inl ⟨e, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hInvV⟩
        · rw [hmemV, h0mem]
        · rw [hdocV, h0doc]
        · rw [hnV, h0n]
        · rw [hbV, h0bytes]
        · exact hitemsV
        · rw [hcodesV, h0codes]
        · intro o ho
          cases ho
        · intro o ho
          cases ho
      · intro o ho
        cases ho
      · intro e0 he0 x
        rw [hresEqV x]
        exact tinyResidualOwned_skipWsStep ks x
    | ok o =>
      dsimp only
      have hOkSpec := hvalSpec.1 o rfl
      obtain ⟨hInvV, hmemV, hdocV, hnV, hbV, hitemsV, hcodesV, herrV,
        hownV, herrRefsV, hiAdv, hiLe, hresV⟩ := hOkSpec
      let ks1 := tinyKeySkipWsStep ksV
      have h1key : TinyKeyInvariant S m0 ks1 :=
        tinyKeySkipWsStep_invariant hInvV
      have h1mem : ks1.st.mem = ksV.st.mem := rfl
      have h1doc : ks1.st.doc = ksV.st.doc := rfl
      have h1n : ks1.st.cur.n = ksV.st.cur.n := rfl
      have h1bytes : ks1.st.cur.bytes = ksV.st.cur.bytes := rfl
      have h1items : ks1.st.items = [] := by
        rw [show ks1.st.items = ksV.st.items from rfl, hitemsV]
      have h1codes : ks1.st.codes = ksV.st.codes := rfl
      have h1invEq : ks1.st.inv = ksV.st.inv := rfl
      have h1err : ks1.st.inv.err = none := by rw [h1invEq, herrV]
      have h1errRefs : o ∉ ks1.st.inv.errRefs := by
        have hrefsEq : ks1.st.inv.errRefs = ksV.st.inv.errRefs := by
          unfold Invocation.errRefs
          rw [h1invEq]
        rw [hrefsEq]
        exact herrRefsV
      have h1own : o ∈ ks1.st.inv.owned := by
        rw [h1invEq]
        exact hownV
      have hposV : 0 < ksV.st.cur.n := by omega
      have hpos1 : 0 < ks1.st.cur.n := by
        rw [h1n]
        exact hposV
      have h0res : ∀ x, tinyResidualOwned ks0 x = tinyResidualOwned ks x := by
        intro x
        exact tinyResidualOwned_skipWsStep ks x
      have h1resEq : ∀ x, tinyResidualOwned ks1 x = tinyResidualOwned ksV x := by
        intro x
        exact tinyResidualOwned_skipWsStep ksV x
      have hres1 : ∀ x, tinyResidualOwned ks1 x =
          tinyResidualOwned ks x + (if x = o then 1 else 0) := by
        intro x
        rw [h1resEq x, hresV x, h0res x]
      by_cases hend : ks1.st.cur.i = ks1.st.cur.n
      · rw [if_pos hend]
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨Or.inr ⟨o, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1key⟩
          · rw [h1mem, hmemV, h0mem]
          · rw [h1doc, hdocV, h0doc]
          · rw [h1n, hnV, h0n]
          · rw [h1bytes, hbV, h0bytes]
          · exact h1items
          · rw [h1codes, hcodesV, h0codes]
          · intro o0 ho0
            rcases h1key.tiny.docReadable 0 hpos1 with ⟨c, hc, _, _, _⟩
            exact ⟨c, hc⟩
          · intro o0 ho0
            injection ho0 with ho0'
            subst ho0'
            exact ⟨h1own, h1err, h1errRefs⟩
        · intro o0 ho0
          injection ho0 with ho0'
          subst ho0'
          exact ⟨h1own, h1err, h1errRefs, h1items, hres1⟩
        · intro e he
          cases he
      · rw [if_neg hend]
        have hstrictV : ksV.kc.ids.occurs o < ksV.st.inv.owned.occurs o := by
          have hr : tinyResidualOwned ksV o =
              tinyResidualOwned ks0 o + 1 := by
            simpa using hresV o
          have hpos : 0 < tinyResidualOwned ksV o := by
            rw [hr]
            exact Nat.succ_pos _
          exact Nat.lt_of_sub_pos hpos
        have hstrict : ks1.kc.ids.occurs o < ks1.st.inv.owned.occurs o :=
          hstrictV
        have hrel := tinyKeyRelease_emptyFrame (S := S) (m0 := m0)
          (ks := ks1) h1key h1items h1own h1errRefs hstrict
        dsimp only at hrel
        obtain ⟨h2key, _, h2occ, _, h2mem, h2doc, h2cur, h2items, h2codes,
          h2kc, h2occNe⟩ := hrel
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨Or.inl ⟨.fallback, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            h2key⟩
          · rw [h2mem, h1mem, hmemV, h0mem]
          · rw [h2doc, h1doc, hdocV, h0doc]
          · rw [h2cur, h1n, hnV, h0n]
          · rw [h2cur, h1bytes, hbV, h0bytes]
          · exact h2items
          · rw [h2codes, h1codes, hcodesV, h0codes]
          · intro o0 ho0
            cases ho0
          · intro o0 ho0
            cases ho0
        · intro o0 ho0
          cases ho0
        · intro e he x
          have h2res : ∀ x,
              tinyResidualOwned (tinyKeyTrailingJunkState ks1 o) x =
                tinyResidualOwned ks1 x - (if x = o then 1 else 0) := by
            intro y
            unfold tinyResidualOwned
            by_cases hyo : y = o
            · subst y
              rw [h2occ, h2kc]
              simp only [if_true, Nat.sub_sub]
              rw [Nat.add_comm 1 (ks1.kc.ids.occurs o)]
            · rw [h2occNe y hyo, h2kc]
              simp only [if_neg hyo, Nat.sub_zero]
          rw [h2res x, hres1 x]
          by_cases hxo : x = o
          · subst x
            simp
          · simp [hxo]

/-- Full `Tiny.run` source composition contract. -/
theorem tinyFullRunStep_contract {S : Singletons} {E : Env} {m0 : Mem}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (herr : ks.st.inv.err = none) (hitems : ks.st.items = [])
    (hn : ks.st.cur.n ≤ tinyBoundBytes) :
    let out := tinyFullRunStep S E ops ks
    TinyFullRunContract S m0 ks out.2 out.1 ∧
    (∀ o, out.1 = .ok o →
      o ∈ out.2.st.inv.owned ∧ out.2.st.inv.err = none ∧
      o ∉ out.2.st.inv.errRefs ∧ out.2.st.items = [] ∧
      (∀ x, tinyResidualOwned out.2 x =
        tinyResidualOwned ks x + (if x = o then 1 else 0))) ∧
    (∀ e, out.1 = .error e →
      ∀ x, tinyResidualOwned out.2 x = tinyResidualOwned ks x) := by
  have h := tinyFullRunStep_contract_strong (S := S) (E := E) (m0 := m0)
    (ops := ops) hspec hinv herr hitems hn
  dsimp only at h ⊢
  obtain ⟨hrun, hok, herr'⟩ := h
  refine ⟨hrun, ?_, herr'⟩
  intro o ho
  obtain ⟨hown, herr0, herrRefs, hitems', hres⟩ := hok o ho
  exact ⟨hown, herr0, herrRefs, hitems', hres⟩

/-- Combined item `errdefer` and `clearError` error-path composition. -/
theorem tinyKeyErrorPath_full_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    let ks1 := { ks with st := tinyErrdeferState ks.st }
    let ks2 := tinyKeyClearErrorState ks1
    TinyKeyInvariant S m0 ks2 ∧ Invocation.MultiSafe S ks2.st.inv ∧
    ks2.st.inv.err = none ∧ ks2.st.inv.errRefs = [] ∧
    ks2.st.items = [] ∧
    (∀ o : ObjId, ks2.st.inv.owned.occurs o =
      ks.st.inv.owned.occurs o - (slotIds ks.st.items).occurs o) ∧
    ks2.st.mem = ks.st.mem ∧ ks2.st.doc = ks.st.doc ∧
    ks2.st.cur = ks.st.cur ∧ ks2.st.codes = ks.st.codes ∧
    ks2.kc = ks.kc := by
  dsimp only
  have h := tinyKeyErrorPath_contract (S := S) (m0 := m0) (ks := ks) hinv
  dsimp only at h
  obtain ⟨hkey, hms, herrNone, herrNil, hitems, hocc⟩ := h
  exact ⟨hkey, hms, herrNone, herrNil, hitems, hocc, rfl, rfl, rfl, rfl, rfl⟩

private theorem tinyFullStart_invariant' {S : Singletons} {inv0 : Invocation}
    (hms : Invocation.MultiSafe S inv0) (herr : inv0.err = none)
    {m : Mem} {doc : Ptr} {n : Nat} (hwf : m.WF)
    (hread : ∀ i, i < n → doc.Readable m i) :
    let ks := tinyFullStart S inv0 m doc n
    TinyKeyInvariant S m ks ∧ ks.st.doc = doc ∧ ks.st.mem = m ∧
    ks.st.items = [] ∧ ks.st.inv.err = none ∧
    ks.kc.enabled = decide (n ≤ keyCacheDocLimit) := by
  dsimp only
  let st0 := tinyCoreStart S inv0 m doc n
  let ks0 := tinyKeyInitialState st0
  have hst0 : TinyInvariant S m st0 :=
    tinyCoreStart_invariant (S := S) (inv0 := inv0) hms hwf hread
  have hks0 : TinyKeyInvariant S m ks0 :=
    tinyKeyInitial_invariant (S := S) (m0 := m) hst0
  have hb := tinyKeyBegin_contract (S := S) (m0 := m) (ks := ks0) hks0 n
  dsimp only at hb
  obtain ⟨hInv, -, -, -, -, -, -, htdF, -⟩ := hb
  refine ⟨hInv, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · simpa [tinyFullStart, tinyKeyBeginState, tinyKeyInitialState,
      tinyCoreStart] using herr
  · exact htdF rfl

/-- Full `materializeTiny` start-state invariant including
`zigolean_keycache_begin`. -/
theorem tinyFullStart_invariant {S : Singletons} {inv0 : Invocation}
    (hms : Invocation.MultiSafe S inv0) (herr : inv0.err = none)
    {m : Mem} {doc : Ptr} {n : Nat} (hwf : m.WF)
    (hread : ∀ i, i < n → doc.Readable m i) (hn : n ≤ 64) :
    let ks := tinyFullStart S inv0 m doc n
    TinyKeyInvariant S m ks ∧ ks.st.doc = doc ∧ ks.st.mem = m ∧
    ks.st.items = [] ∧ ks.st.inv.err = none ∧
    ks.kc.enabled = decide (n ≤ keyCacheDocLimit) := by
  exact tinyFullStart_invariant' (S := S) (inv0 := inv0) hms herr hwf hread

/-- Key-paired `materializeTiny` wrapper admissibility. -/
theorem tinyMaterializeOpsOfKeyRun_admissible {S : Singletons}
    (clearError : TinyKeyClientState → TinyKeyClientState)
    (start : Mem → Ptr → Nat → TinyKeyClientState)
    (run : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    (hstart : ∀ m doc n, m.WF →
      (∀ i, i < n → doc.Readable m i) →
      n ≤ tinyBoundBytes →
      let ks := start m doc n
      TinyKeyInvariant S m ks ∧ ks.st.doc = doc ∧ ks.st.mem = m ∧
        ks.st.inv.err = none)
    (hclear : ∀ ks, (clearError ks).st.mem = ks.st.mem)
    (hrun : ∀ m doc n, m.WF →
      (∀ i, i < n → doc.Readable m i) →
      n ≤ tinyBoundBytes →
      let ks := start m doc n
      TinyFullRunContract S m ks (run ks).2 (run ks).1) :
    (tinyMaterializeOpsOfKeyRun S clearError start run).Admissible := by
  constructor
  · intro m doc n hn
    have hgt : tinyBoundBytes < n := by simpa [tinyBoundBytes] using hn
    simp only [tinyMaterializeOpsOfKeyRun, if_pos hgt]
  · intro m doc n hwf hread hnle
    have hle : ¬ tinyBoundBytes < n := by
      simp [tinyBoundBytes]
      omega
    obtain ⟨hminv, hdocStart, hmemStart, herrStart⟩ :=
      hstart m doc n hwf hread hnle
    let ks := start m doc n
    have hrc : TinyFullRunContract S m ks (run ks).2 (run ks).1 := by
      have hrun' := hrun m doc n hwf hread hnle
      dsimp only at hrun'
      exact hrun'
    cases hlit : run ks with
    | mk res ks' =>
      rw [hlit] at hrc
      dsimp only at hrc
      have hmem : ks'.st.mem = m := by rw [hrc.frameMem, hmemStart]
      have hdocEq : ks'.st.doc = doc := by rw [hrc.frameDoc, hdocStart]
      simp only [tinyMaterializeOpsOfKeyRun, if_neg hle]
      rw [hlit]
      dsimp only
      cases res with
      | error e =>
        dsimp only
        have hcmem : (clearError ks').st.mem = ks'.st.mem := hclear ks'
        have hcmem' : (clearError ks').st.mem = m := by rw [hcmem, hmem]
        refine ⟨?_, ?_, ?_⟩
        · rw [hcmem']; exact hwf
        · intro c hc; rw [hcmem']; exact hc
        · intro v hv; cases hv
      | ok o =>
        dsimp only
        have hmemWF : ks'.st.mem.WF := hrc.invariant.tiny.memWF
        have hdocCell : ∀ c : Cell, m.cells doc.prov.id = some c →
            ks'.st.mem.cells doc.prov.id = some c := by
          intro c hc
          have hdc := hrc.invariant.tiny.docCells
          rw [hdocEq] at hdc
          rw [hdc]
          exact hc
        have hdocExists : ∃ c : Cell,
            ks'.st.mem.cells doc.prov.id = some c := by
          obtain ⟨c, hc⟩ := hrc.successDocCell o rfl
          rw [hdocEq] at hc
          exact ⟨c, hc⟩
        refine ⟨?_, ?_, ?_⟩
        · exact tinyAllocHandle_wf hmemWF o
        · intro c hc
          exact tinyAllocHandle_doc_preserved hmemWF (hdocCell c hc) o
        · intro v hv
          injection hv with hvp
          subst hvp
          refine ⟨?_, ?_⟩
          · intro hEq
            obtain ⟨c, hc⟩ := hdocExists
            exact (tinyAllocHandle_id_ne_doc hmemWF hc o) hEq
          · obtain ⟨c, hc, hgen⟩ := tinyAllocHandle_live o
            exact ⟨c, hc, hgen⟩

/-- Final complete tiny-builder `materializeTiny` source contract. -/
theorem tinyMaterializeFull_source_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {inv0 : Invocation} (hms : Invocation.MultiSafe S inv0)
    (herr : inv0.err = none) :
    let op := tinyMaterializeFullOps S E ops inv0
    op.Admissible ∧ TinyMaterializeSourcePost S E ops inv0 op := by
  dsimp only
  have hadm : (tinyMaterializeFullOps S E ops inv0).Admissible := by
    unfold tinyMaterializeFullOps
    apply tinyMaterializeOpsOfKeyRun_admissible (S := S)
      (clearError := tinyKeyClearErrorState)
      (start := tinyFullStart S inv0)
      (run := tinyFullRunStep S E ops)
    · intro m doc n hwf hread hn
      obtain ⟨hkey, hdoc, hmem, -, herrK, -⟩ :=
        tinyFullStart_invariant' (S := S) (inv0 := inv0) hms herr hwf hread
      dsimp only
      exact ⟨hkey, hdoc, hmem, herrK⟩
    · intro ks
      rfl
    · intro m doc n hwf hread hn
      obtain ⟨hkey, -, -, hitems, herrK, -⟩ :=
        tinyFullStart_invariant' (S := S) (inv0 := inv0) hms herr hwf hread
      have h := tinyFullRunStep_contract (S := S) (E := E) (m0 := m)
        (ops := ops) hspec hkey herrK hitems hn
      dsimp only at h
      dsimp only
      exact h.1
  refine ⟨hadm, ?_⟩
  intro m doc n hwf hread
  constructor
  · intro h64
    have hgt : tinyBoundBytes < n := by simpa [tinyBoundBytes] using h64
    unfold tinyMaterializeFullOps tinyMaterializeOpsOfKeyRun
    simp only [if_pos hgt]
  · intro hpos hn
    dsimp only
    have hn64 : n ≤ tinyBoundBytes := by simpa [tinyBoundBytes] using hn
    obtain ⟨hkey, hdocStart, hmemStart, hitems, herrK, -⟩ :=
      tinyFullStart_invariant' (S := S) (inv0 := inv0) hms herr hwf hread
    have hrun := tinyFullRunStep_contract (S := S) (E := E) (m0 := m)
      (ops := ops) hspec hkey herrK hitems hn64
    dsimp only at hrun
    obtain ⟨hfr, hok, herrRun⟩ := hrun
    refine ⟨hfr, ?_, ?_⟩
    · intro o ho
      have hguard : ¬ tinyBoundBytes < n := by
        simp [tinyBoundBytes]
        omega
      have hcall :
          (tinyMaterializeFullOps S E ops inv0).call m doc n =
            (some (tinyAllocHandle
                (tinyFullRunStep S E ops
                  (tinyFullStart S inv0 m doc n)).2.st.mem o).1,
              (tinyAllocHandle
                (tinyFullRunStep S E ops
                  (tinyFullStart S inv0 m doc n)).2.st.mem o).2) := by
        unfold tinyMaterializeFullOps tinyMaterializeOpsOfKeyRun
        dsimp only
        rw [if_neg hguard]
        try dsimp only
        rw [ho]
      obtain ⟨hown, herrOut, herrRefsOut, hitemsOut, hresOut⟩ := hok o ho
      have hmemWF : (tinyFullRunStep S E ops
          (tinyFullStart S inv0 m doc n)).2.st.mem.WF :=
        hfr.invariant.tiny.memWF
      have hdocOut : (tinyFullRunStep S E ops
          (tinyFullStart S inv0 m doc n)).2.st.doc = doc := by
        rw [hfr.frameDoc, hdocStart]
      have hdocExists : ∃ c : Cell,
          (tinyFullRunStep S E ops
            (tinyFullStart S inv0 m doc n)).2.st.mem.cells
              doc.prov.id = some c := by
        obtain ⟨c, hc⟩ := hfr.successDocCell o ho
        rw [hdocOut] at hc
        exact ⟨c, hc⟩
      have hprov :
          (tinyAllocHandle
            (tinyFullRunStep S E ops
              (tinyFullStart S inv0 m doc n)).2.st.mem o).1.prov.id ≠
            doc.prov.id := by
        obtain ⟨c, hc⟩ := hdocExists
        exact tinyAllocHandle_id_ne_doc hmemWF hc o
      have hresAt : tinyResidualOwned
          (tinyFullRunStep S E ops (tinyFullStart S inv0 m doc n)).2 o =
          tinyResidualOwned (tinyFullStart S inv0 m doc n) o + 1 := by
        have h := hresOut o
        simpa using h
      refine ⟨hcall, hprov, hresAt, herrOut, herrRefsOut⟩
    · intro e he
      have hguard : ¬ tinyBoundBytes < n := by
        simp [tinyBoundBytes]
        omega
      have hcall :
          (tinyMaterializeFullOps S E ops inv0).call m doc n =
            (none, (tinyKeyClearErrorState
              (tinyFullRunStep S E ops
                (tinyFullStart S inv0 m doc n)).2).st.mem) := by
        unfold tinyMaterializeFullOps tinyMaterializeOpsOfKeyRun
        dsimp only
        rw [if_neg hguard]
        try dsimp only
        rw [he]
      let out := tinyFullRunStep S E ops (tinyFullStart S inv0 m doc n)
      have hclear := tinyKeyClearError_contract (S := S) (m0 := m)
        (ks := out.2) hfr.invariant
      dsimp only at hclear
      obtain ⟨-, -, herr2', herrNil2', hkc2, hown2, -, -, -, -, -⟩ := hclear
      have hclearRes : ∀ x, tinyResidualOwned
          (tinyKeyClearErrorState out.2) x = tinyResidualOwned out.2 x := by
        intro x
        unfold tinyResidualOwned
        rw [hown2, hkc2]
      refine ⟨hcall, herr2', herrNil2', ?_⟩
      intro x
      rw [hclearRes x]
      exact herrRun e he x

@[reducible] private def tinyRunOkB (r : TinyResult ObjId) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

private theorem exists_ok_of_tinyRunOkB {r : TinyResult ObjId}
    (h : tinyRunOkB r = true) : ∃ o : ObjId, r = .ok o := by
  cases r with
  | error e => simp [tinyRunOkB] at h
  | ok o => exact ⟨o, rfl⟩

private theorem tinyRunOk_doc1 :
    tinyRunOkB (tinyFullRunStep tinySingletons dictEnv
      (shippedTinyConstructorOps tinySingletons dictEnv)
      (tinyFullStart tinySingletons tinyInitialInvocation
        (tinyDocArena
          [0x7B,0x22,0x61,0x22,0x3A,0x5B,0x74,0x72,0x75,0x65,0x2C,0x2D,0x31,0x2C,0x32,0x2E,0x35,0x5D,0x7D]).2
        (tinyDocArena
          [0x7B,0x22,0x61,0x22,0x3A,0x5B,0x74,0x72,0x75,0x65,0x2C,0x2D,0x31,0x2C,0x32,0x2E,0x35,0x5D,0x7D]).1 19)).1 = true := by
  decide

private theorem tinyRunOk_doc2 :
    tinyRunOkB (tinyFullRunStep tinySingletons dictEnv
      (shippedTinyConstructorOps tinySingletons dictEnv)
      (tinyFullStart tinySingletons tinyInitialInvocation
        (tinyDocArena
          [0x5B,0x22,0x5C,0x75,0x30,0x30,0x34,0x31,0x22,0x5D]).2
        (tinyDocArena
          [0x5B,0x22,0x5C,0x75,0x30,0x30,0x34,0x31,0x22,0x5D]).1 10)).1 = true := by
  decide

private theorem tinyMaterializeFull_call_eq_of_ok {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} {inv0 : Invocation}
    {m : Mem} {doc : Ptr} {n : Nat} {o : ObjId}
    (hn : n ≤ tinyBoundBytes)
    (hok : (tinyFullRunStep S E ops
      (tinyFullStart S inv0 m doc n)).1 = .ok o) :
    (tinyMaterializeFullOps S E ops inv0).call m doc n =
      (some (tinyAllocHandle
          (tinyFullRunStep S E ops (tinyFullStart S inv0 m doc n)).2.st.mem o).1,
        (tinyAllocHandle
          (tinyFullRunStep S E ops (tinyFullStart S inv0 m doc n)).2.st.mem o).2) := by
  have hguard : ¬ tinyBoundBytes < n := Nat.not_lt.mpr hn
  unfold tinyMaterializeFullOps tinyMaterializeOpsOfKeyRun
  dsimp only
  rw [if_neg hguard]
  try dsimp only
  rw [hok]

private theorem tinyFullRunStep_ok_handle_ne_doc {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {inv0 : Invocation} (hms : Invocation.MultiSafe S inv0)
    (herr : inv0.err = none)
    {m : Mem} {doc : Ptr} {n : Nat} (hwf : m.WF)
    (hread : ∀ i, i < n → doc.Readable m i)
    (hn : n ≤ tinyBoundBytes) {o : ObjId}
    (hok : (tinyFullRunStep S E ops
      (tinyFullStart S inv0 m doc n)).1 = .ok o) :
    (tinyAllocHandle
        (tinyFullRunStep S E ops
          (tinyFullStart S inv0 m doc n)).2.st.mem o).1.prov.id ≠
      doc.prov.id := by
  have hstart := tinyFullStart_invariant' (S := S) (inv0 := inv0)
    hms herr hwf hread
  dsimp only at hstart
  obtain ⟨hkey, hdocStart, -, hitems, herrK, -⟩ := hstart
  have hrun := tinyFullRunStep_contract (S := S) (E := E) (m0 := m)
    (ops := ops) hspec hkey herrK hitems hn
  dsimp only at hrun
  obtain ⟨hfr, -, -⟩ := hrun
  obtain ⟨c, hc⟩ := hfr.successDocCell o hok
  have hdocOut : (tinyFullRunStep S E ops
      (tinyFullStart S inv0 m doc n)).2.st.doc = doc := by
    rw [hfr.frameDoc, hdocStart]
  rw [hdocOut] at hc
  have hmemWF : (tinyFullRunStep S E ops
      (tinyFullStart S inv0 m doc n)).2.st.mem.WF :=
    hfr.invariant.tiny.memWF
  exact tinyAllocHandle_id_ne_doc hmemWF hc o

/-- Concrete accepting witnesses for the full tiny builder: the compound
document `{"a":[true,-1,2.5]}` and the escaped-string document `["\\u0041"]`
each return a fresh handle with a live allocation cell. -/
theorem witness_tinyFullBuilder_accepts :
    let op := tinyMaterializeFullOps tinySingletons dictEnv
      (shippedTinyConstructorOps tinySingletons dictEnv) tinyInitialInvocation
    let a1 := tinyDocArena
      [0x7B,0x22,0x61,0x22,0x3A,0x5B,0x74,0x72,0x75,0x65,0x2C,0x2D,0x31,0x2C,0x32,0x2E,0x35,0x5D,0x7D]
    let a2 := tinyDocArena
      [0x5B,0x22,0x5C,0x75,0x30,0x30,0x34,0x31,0x22,0x5D]
    (∃ v1 : Ptr, (op.call a1.2 a1.1 19).1 = some v1 ∧
      v1.prov.id ≠ a1.1.prov.id ∧
      (∃ c : Cell, (op.call a1.2 a1.1 19).2.cells v1.prov.id = some c ∧
        c.gen = v1.prov.gen)) ∧
    (∃ v2 : Ptr, (op.call a2.2 a2.1 10).1 = some v2 ∧
      v2.prov.id ≠ a2.1.prov.id ∧
      (∃ c : Cell, (op.call a2.2 a2.1 10).2.cells v2.prov.id = some c ∧
        c.gen = v2.prov.gen)) := by
  intro op a1 a2
  have hop : op = tinyMaterializeFullOps tinySingletons dictEnv
      (shippedTinyConstructorOps tinySingletons dictEnv)
      tinyInitialInvocation := rfl
  rw [hop]
  let b1 : List UInt8 :=
    [0x7B,0x22,0x61,0x22,0x3A,0x5B,0x74,0x72,0x75,0x65,0x2C,0x2D,0x31,0x2C,0x32,0x2E,0x35,0x5D,0x7D]
  let b2 : List UInt8 :=
    [0x5B,0x22,0x5C,0x75,0x30,0x30,0x34,0x31,0x22,0x5D]
  have henv : tinyConstructorEnv dictEnv := by
    have hl : dictEnv.layout.Assumptions := by
      simpa [dictEnv] using witness_pinnedLayout
    rcases hl with ⟨_, _, hfloat, hlong, huni, hseq, hdict, _, _, _⟩
    exact ⟨hseq, hdict, huni, hlong, hfloat⟩
  have hspec : (shippedTinyConstructorOps tinySingletons dictEnv).Spec :=
    shippedTinyConstructorOps_spec (S := tinySingletons) (E := dictEnv) henv
  have hn19 : 19 ≤ tinyBoundBytes := by
    rw [tinyBoundBytes_eq]
    decide
  have hn10 : 10 ≤ tinyBoundBytes := by
    rw [tinyBoundBytes_eq]
    decide
  constructor
  · have hwf : a1.2.WF := tinyDocArena_wf b1
    have hlen : b1.length = 19 := by decide
    have hread : ∀ i, i < 19 → a1.1.Readable a1.2 i := by
      intro i hi
      exact tinyDocArena_readable b1 i (by omega)
    obtain ⟨o, ho⟩ := exists_ok_of_tinyRunOkB tinyRunOk_doc1
    have hcall := tinyMaterializeFull_call_eq_of_ok (S := tinySingletons)
      (E := dictEnv) (ops := shippedTinyConstructorOps tinySingletons dictEnv)
      (inv0 := tinyInitialInvocation) (m := a1.2) (doc := a1.1) (n := 19)
      (o := o) hn19 ho
    have hne := tinyFullRunStep_ok_handle_ne_doc (S := tinySingletons)
      (E := dictEnv) (ops := shippedTinyConstructorOps tinySingletons dictEnv)
      hspec tinyInitialInvocation_multiSafe rfl hwf hread hn19 (o := o) ho
    refine ⟨(tinyAllocHandle
      (tinyFullRunStep tinySingletons dictEnv
        (shippedTinyConstructorOps tinySingletons dictEnv)
        (tinyFullStart tinySingletons tinyInitialInvocation
          a1.2 a1.1 19)).2.st.mem o).1, ?_, ?_, ?_⟩
    · simp [hcall]
    · exact hne
    · obtain ⟨c, hc, hgen⟩ := tinyAllocHandle_live
        (m := (tinyFullRunStep tinySingletons dictEnv
          (shippedTinyConstructorOps tinySingletons dictEnv)
          (tinyFullStart tinySingletons tinyInitialInvocation
            a1.2 a1.1 19)).2.st.mem) o
      refine ⟨c, ?_, hgen⟩
      simpa [hcall] using hc
  · have hwf : a2.2.WF := tinyDocArena_wf b2
    have hlen : b2.length = 10 := by decide
    have hread : ∀ i, i < 10 → a2.1.Readable a2.2 i := by
      intro i hi
      exact tinyDocArena_readable b2 i (by omega)
    obtain ⟨o, ho⟩ := exists_ok_of_tinyRunOkB tinyRunOk_doc2
    have hcall := tinyMaterializeFull_call_eq_of_ok (S := tinySingletons)
      (E := dictEnv) (ops := shippedTinyConstructorOps tinySingletons dictEnv)
      (inv0 := tinyInitialInvocation) (m := a2.2) (doc := a2.1) (n := 10)
      (o := o) hn10 ho
    have hne := tinyFullRunStep_ok_handle_ne_doc (S := tinySingletons)
      (E := dictEnv) (ops := shippedTinyConstructorOps tinySingletons dictEnv)
      hspec tinyInitialInvocation_multiSafe rfl hwf hread hn10 (o := o) ho
    refine ⟨(tinyAllocHandle
      (tinyFullRunStep tinySingletons dictEnv
        (shippedTinyConstructorOps tinySingletons dictEnv)
        (tinyFullStart tinySingletons tinyInitialInvocation
          a2.2 a2.1 10)).2.st.mem o).1, ?_, ?_, ?_⟩
    · simp [hcall]
    · exact hne
    · obtain ⟨c, hc, hgen⟩ := tinyAllocHandle_live
        (m := (tinyFullRunStep tinySingletons dictEnv
          (shippedTinyConstructorOps tinySingletons dictEnv)
          (tinyFullStart tinySingletons tinyInitialInvocation
            a2.2 a2.1 10)).2.st.mem) o
      refine ⟨c, ?_, hgen⟩
      simpa [hcall] using hc

/-- Final wall-closure theorem linking the complete tiny-builder source
semantics to the closed builder/input manifest. -/
theorem tinyBuilderWall_closed {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {inv0 : Invocation} (hms : Invocation.MultiSafe S inv0)
    (herr : inv0.err = none) :
    (tinyMaterializeFullOps S E ops inv0).Admissible ∧
    builderInputWalls = [] ∧ builderInputWalls.length = 0 ∧
    builderInputWallZ0Features = [] ∧
    closedBuilderTinyMaterializeWalls = ["zigolean_tiny_materialize"] := by
  have h := tinyMaterializeFull_source_contract (S := S) (E := E)
    (ops := ops) (inv0 := inv0) hspec hms herr
  dsimp only at h
  exact ⟨h.1, builderInputWalls_eq_nil, builderInputWalls_count,
    by decide, by decide⟩

#print axioms tinyValueFuel_contract
#print axioms tinyKeyTrailingJunk_contract
#print axioms tinyFullRunStep_contract
#print axioms tinyKeyErrorPath_full_contract
#print axioms tinyFullStart_invariant
#print axioms tinyMaterializeOpsOfKeyRun_admissible
#print axioms tinyMaterializeFull_source_contract
#print axioms witness_tinyFullBuilder_accepts
#print axioms tinyBuilderWall_closed

end Zjson.MemoryBridge
