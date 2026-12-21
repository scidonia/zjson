/-
Complete source models and contracts for the bounded tiny builder's container
methods (`python/src/zigolean_tiny_ext.zig:139-214`).

`tinyArrayStep` and `tinyObjectStep` transcribe the exact `Tiny.array` and
`Tiny.object` bodies over the paired key-cache client state: the opening byte
advance, whitespace skip, empty-container fast path, local item slot frame with
recursive child callback calls, comma/close handling, `errdefer` slot release
on every error path, and the container constructor finish.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinySourceBoundary
import Zjson.MemoryBridge.BuilderSourceWalls.TinyHelperDenotations
import Zjson.MemoryBridge.TinyCoreClient
import Zjson.MemoryBridge.TinySlots
import Zjson.MemoryBridge.TinyKeyCache
import Zjson.MemoryBridge.TinyLiteralPilot
import Zjson.MemoryBridge.TinySourcePilot
import Zjson.MemoryBridge.ListOwnership
import Zjson.MemoryBridge.DictOwnership
import Zjson.MemoryBridge.BuilderSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## Container state helpers -/

/-- `Tiny.skipWs` over the paired key-cache client state. -/
private def tinyContainerSkipWs (ks : TinyKeyClientState) : TinyKeyClientState :=
  { ks with st := tinySkipWsStep ks.st }

/-- Advance the document cursor by `k` bytes. -/
private def tinyContainerAdvance (ks : TinyKeyClientState) (k : Nat) :
    TinyKeyClientState :=
  { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + k } } }

/-- The byte at the current document cursor. -/
private def tinyContainerByte (ks : TinyKeyClientState) : UInt8 :=
  ks.st.cur.bytes ks.st.cur.i

/-- The source `errdefer` release loop on the active item slots. -/
private def tinyContainerErrdefer (ks : TinyKeyClientState) : TinyKeyClientState :=
  { ks with st := tinyErrdeferState ks.st }

/-- The source `count = 0` on return: drop the local item frame. -/
private def tinyContainerClearItems (ks : TinyKeyClientState) :
    TinyKeyClientState :=
  { ks with st := { ks.st with items := [] } }

/-- Suspend the parent item frame while a recursive child runs with its own
empty item array. -/
private def tinyContainerSuspendItems (ks : TinyKeyClientState) :
    TinyKeyClientState :=
  { ks with st := { ks.st with items := [] } }

/-- Restore the parent item frame without adding a child result (child error). -/
private def tinyContainerRestore (ks : TinyKeyClientState)
    (saved : List (Option ObjId)) : TinyKeyClientState :=
  { ks with st := { ks.st with items := saved } }

/-- Restore the parent item frame and append one child result slot. -/
private def tinyContainerRestorePush (ks : TinyKeyClientState)
    (saved : List (Option ObjId)) (o : ObjId) : TinyKeyClientState :=
  { ks with st := { ks.st with items := saved ++ [some o] } }

/-- The empty-container fast-path constructor call: source returns before the
local `errdefer` scope is entered. -/
private def tinyContainerEmptyResult
    (r : Except Fail ObjId × TinyKeyClientState) :
    TinyResult ObjId × TinyKeyClientState :=
  match r with
  | (.ok o, ks') => (.ok o, tinyContainerClearItems ks')
  | (.error f, ks') => (.error (.fail f), ks')

/-- The non-empty container finish call: source sets `count = 0` on success
and runs the item `errdefer` release loop on failure. -/
private def tinyContainerFinishResult
    (r : Except Fail ObjId × TinyKeyClientState) :
    TinyResult ObjId × TinyKeyClientState :=
  match r with
  | (.ok o, ks') => (.ok o, tinyContainerClearItems ks')
  | (.error f, ks') => (.error (.fail f), tinyContainerErrdefer ks')

/-! ## Exact container loop models -/

/-- The `Tiny.array` item loop with a cursor-derived step bound.  Each
iteration calls the recursive `self.value()` callback with the parent item
frame suspended, appends a successful child result to the active slots, and
finishes through `ops.newList` on `]` or the item `errdefer` on any error. -/
private def tinyArrayLoop (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E)
    (value : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState) :
    Nat → TinyKeyClientState → TinyResult ObjId × TinyKeyClientState
  | 0, ks => (.error .fallback, tinyContainerErrdefer ks)
  | fuel + 1, ks =>
      if ks.st.cur.i ≥ ks.st.cur.n then
        -- `self.value()` rejects the end of input with `error.Fallback`.
        (.error .fallback, tinyContainerErrdefer ks)
      else
        let saved := ks.st.items
        let out := value (tinyContainerSuspendItems ks)
        match out.1 with
        | .error e =>
            let ksRestored := tinyContainerRestore out.2 saved
            (.error e, tinyContainerErrdefer ksRestored)
        | .ok o =>
            let ksPushed := tinyContainerRestorePush out.2 saved o
            let ksWs := tinyContainerSkipWs ksPushed
            if ksWs.st.cur.i ≥ ksWs.st.cur.n then
              (.error .fallback, tinyContainerErrdefer ksWs)
            else if tinyContainerByte ksWs = 0x5D then
              let ksClose := tinyContainerAdvance ksWs 1
              tinyContainerFinishResult (ops.newList ksClose ksClose.st.items)
            else if tinyContainerByte ksWs ≠ 0x2C then
              (.error .fallback, tinyContainerErrdefer ksWs)
            else
              let ksComma := tinyContainerAdvance ksWs 1
              let ksNext := tinyContainerSkipWs ksComma
              tinyArrayLoop S E ops value fuel ksNext

/-- The exact `Tiny.array` source model (`zigolean_tiny_ext.zig:139-171`). -/
def tinyArrayStep (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (value : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState) :
    TinyKeyClientState → TinyResult ObjId × TinyKeyClientState :=
  fun ks =>
    let ksOpen := tinyContainerAdvance ks 1
    let ksWs := tinyContainerSkipWs ksOpen
    if ksWs.st.cur.i < ksWs.st.cur.n ∧ tinyContainerByte ksWs = 0x5D then
      let ksClose := tinyContainerAdvance ksWs 1
      tinyContainerEmptyResult (ops.newList ksClose [])
    else
      let fuel := ksWs.st.cur.n + 1
      tinyArrayLoop S E ops value fuel ksWs

/-- The `Tiny.object` key/value loop with a cursor-derived step bound.  Each
iteration calls `self.string(true)` for a quoted key and `self.value()` for the
value with the parent item frame suspended, appends each result to the active
slots, and finishes through `ops.newDict` on `}` or the item `errdefer` on any
error. -/
private def tinyObjectLoop (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E)
    (value stringKey : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState) :
    Nat → TinyKeyClientState → TinyResult ObjId × TinyKeyClientState
  | 0, ks => (.error .fallback, tinyContainerErrdefer ks)
  | fuel + 1, ks =>
      if ks.st.cur.i ≥ ks.st.cur.n then
        (.error .fallback, tinyContainerErrdefer ks)
      else if tinyContainerByte ks ≠ 0x22 then
        (.error .fallback, tinyContainerErrdefer ks)
      else
        let savedKey := ks.st.items
        let keyOut := stringKey (tinyContainerSuspendItems ks)
        match keyOut.1 with
        | .error e =>
            let ksRestored := tinyContainerRestore keyOut.2 savedKey
            (.error e, tinyContainerErrdefer ksRestored)
        | .ok keyObj =>
            let ksKey := tinyContainerRestorePush keyOut.2 savedKey keyObj
            let ksColonWs := tinyContainerSkipWs ksKey
            if ksColonWs.st.cur.i ≥ ksColonWs.st.cur.n then
              (.error .fallback, tinyContainerErrdefer ksColonWs)
            else if tinyContainerByte ksColonWs ≠ 0x3A then
              (.error .fallback, tinyContainerErrdefer ksColonWs)
            else
              let ksColon := tinyContainerAdvance ksColonWs 1
              let ksValueWs := tinyContainerSkipWs ksColon
              if ksValueWs.st.cur.i ≥ ksValueWs.st.cur.n then
                -- `self.value()` rejects the end of input with `error.Fallback`.
                (.error .fallback, tinyContainerErrdefer ksValueWs)
              else
                let savedVal := ksValueWs.st.items
                let valOut := value (tinyContainerSuspendItems ksValueWs)
                match valOut.1 with
                | .error e =>
                    let ksRestored := tinyContainerRestore valOut.2 savedVal
                    (.error e, tinyContainerErrdefer ksRestored)
                | .ok valObj =>
                    let ksVal := tinyContainerRestorePush valOut.2 savedVal valObj
                    let ksAfterWs := tinyContainerSkipWs ksVal
                    if ksAfterWs.st.cur.i ≥ ksAfterWs.st.cur.n then
                      (.error .fallback, tinyContainerErrdefer ksAfterWs)
                    else if tinyContainerByte ksAfterWs = 0x7D then
                      let ksClose := tinyContainerAdvance ksAfterWs 1
                      tinyContainerFinishResult
                        (ops.newDict ksClose ksClose.st.items)
                    else if tinyContainerByte ksAfterWs ≠ 0x2C then
                      (.error .fallback, tinyContainerErrdefer ksAfterWs)
                    else
                      let ksComma := tinyContainerAdvance ksAfterWs 1
                      let ksNext := tinyContainerSkipWs ksComma
                      tinyObjectLoop S E ops value stringKey fuel ksNext

/-- The exact `Tiny.object` source model (`zigolean_tiny_ext.zig:173-214`). -/
def tinyObjectStep (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (value stringKey : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState) :
    TinyKeyClientState → TinyResult ObjId × TinyKeyClientState :=
  fun ks =>
    let ksOpen := tinyContainerAdvance ks 1
    let ksWs := tinyContainerSkipWs ksOpen
    if ksWs.st.cur.i < ksWs.st.cur.n ∧ tinyContainerByte ksWs = 0x7D then
      let ksClose := tinyContainerAdvance ksWs 1
      tinyContainerEmptyResult (ops.newDict ksClose [])
    else
      let fuel := ksWs.st.cur.n + 1
      tinyObjectLoop S E ops value stringKey fuel ksWs

/-! ## Auxiliary state, ownership, and finish lemmas -/

private theorem tinySkipWsAux_ge (bytes : Nat → UInt8) (n : Nat) :
    ∀ fuel i, i ≤ tinySkipWsAux bytes n fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i; exact Nat.le_refl i
  | succ fuel ih =>
      intro i
      by_cases h : i < n ∧ tinyIsWs (bytes i) = true
      · simp only [tinySkipWsAux, if_pos h]
        exact Nat.le_trans (Nat.le_succ i) (ih (i + 1))
      · simp [tinySkipWsAux, h]

private theorem tinySkipWsModel_ge (bytes : Nat → UInt8) (n i0 : Nat) :
    i0 ≤ tinySkipWsModel bytes n i0 :=
  tinySkipWsAux_ge bytes n (n - i0 + 1) i0

private theorem tinyContainerSkipWs_invariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    TinyKeyInvariant S m0 (tinyContainerSkipWs ks) := by
  refine ⟨tinySkipWsStep_invariant hinv.tiny, ?_, ?_⟩
  · simpa [tinyContainerSkipWs, tinySkipWsStep] using hinv.cache
  · intro x
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hinv.combined x

private theorem tinyContainerAdvance_invariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {k : Nat}
    (hle : ks.st.cur.i + k ≤ ks.st.cur.n) :
    TinyKeyInvariant S m0 (tinyContainerAdvance ks k) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hinv.tiny.cursorPos (i' := ks.st.cur.i + k) hle
    simpa [tinyContainerAdvance] using h
  · simpa [tinyContainerAdvance] using hinv.cache
  · intro x
    simpa [tinyContainerAdvance] using hinv.combined x

private theorem tinyContainerErrdefer_contract_res {S : Singletons} {m0 : Mem}
    {ksB ks : TinyKeyClientState} (hinvK : TinyKeyInvariant S m0 ks)
    (hres : ∀ x, tinyResidualOwned ks x =
      tinyResidualOwned ksB x + (slotIds ks.st.items).occurs x) :
    let ks' := tinyContainerErrdefer ks
    TinyKeyInvariant S m0 ks' ∧
      (∀ x, tinyResidualOwned ks' x = tinyResidualOwned ksB x) ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = [] ∧
      ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
      ks'.st.inv.err = ks.st.inv.err ∧
      ks'.st.inv.errRefs = ks.st.inv.errRefs := by
  try dsimp only
  let st1 := tinyErrdeferState ks.st
  obtain ⟨hms1, hocc1, herr1, hinv1, hitems1, hmem1, hdoc1, hcur1,
    hcodes1, -, -⟩ := tinyErrdefer_contract hinvK.tiny
  have herrRefs1 : st1.inv.errRefs = ks.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [herr1]
  have hownBound1 : ∀ o, ks.kc.ids.occurs o ≤ st1.inv.owned.occurs o := by
    intro o
    rw [hocc1 o]
    have hc := hinvK.combined o
    omega
  have herrDisj1 : ∀ o ∈ ks.kc.ids, o ∉ st1.inv.errRefs := by
    intro o ho
    rw [herrRefs1]
    exact hinvK.cache.err_disjoint o ho
  have hlive1 : ∀ o ∈ ks.kc.ids, st1.inv.heap.live o = true := by
    intro o ho
    have hpos : 0 < ks.kc.ids.occurs o := List.occurs_pos_of_mem ho
    have hb := hownBound1 o
    have hmemOwn : o ∈ st1.inv.owned := mem_of_occurs_pos_local (by omega)
    have hall : st1.inv.owned.all (fun x => st1.inv.heap.live x) = true :=
      hms1.2.2.1
    exact List.all_eq_true.mp hall o hmemOwn
  have hcache1 : KeyCacheValid S ks.kc st1.inv :=
    ⟨hinvK.cache.single_len, hinvK.cache.table_len, hinvK.cache.slot_len,
     hinvK.cache.bytes_len, hinvK.cache.hash_bound, hinvK.cache.misses_bound,
     hinvK.cache.miss_disable, hinvK.cache.torn_down_disabled,
     hownBound1, herrDisj1, hlive1, hms1⟩
  have hcomb1 : ∀ x, (slotIds st1.items).occurs x +
      ks.kc.ids.occurs x ≤ st1.inv.owned.occurs x := by
    intro x
    rw [hitems1]
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    rw [hz, Nat.zero_add]
    exact hownBound1 x
  have hkey1 : TinyKeyInvariant S m0 { ks with st := st1 } :=
    ⟨hinv1, hcache1, hcomb1⟩
  have hres1 : ∀ x, tinyResidualOwned { ks with st := st1 } x =
      tinyResidualOwned ksB x := by
    intro x
    unfold tinyResidualOwned
    have hc := hres x
    unfold tinyResidualOwned at hc
    have hb := hinvK.combined x
    have hkc := hinvK.cache.owned_bound x
    have hsub1 : (ks.st.inv.owned.occurs x -
        (slotIds ks.st.items).occurs x) - ks.kc.ids.occurs x =
        (ks.st.inv.owned.occurs x - ks.kc.ids.occurs x) -
          (slotIds ks.st.items).occurs x := by omega
    rw [hocc1 x, hsub1, hc]
    omega
  refine ⟨?_, hres1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [st1, tinyContainerErrdefer] using hkey1
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using hmem1
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using hdoc1
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using hcur1
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using hitems1
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using hcodes1
  · rfl
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using herr1
  · simpa [st1, tinyContainerErrdefer, tinyErrdeferState] using herrRefs1

private theorem tinyContainerErrdefer_errPost {S : Singletons} {m0 : Mem}
    {ksB ksE : TinyKeyClientState} {e : TinySourceError}
    (hinvE : TinyKeyInvariant S m0 ksE)
    (hmem : ksE.st.mem = ksB.st.mem) (hdoc : ksE.st.doc = ksB.st.doc)
    (hcurN : ksE.st.cur.n = ksB.st.cur.n)
    (hcurB : ksE.st.cur.bytes = ksB.st.cur.bytes)
    (hcodes : ksE.st.codes = ksB.st.codes)
    (hres : ∀ x, tinyResidualOwned ksE x =
      tinyResidualOwned ksB x + (slotIds ksE.st.items).occurs x)
    (herrRefsE : ksE.st.inv.errRefs = [])
    (hshape : e = .fallback ∨ ∃ f : Fail, e = .fail f) :
    TinyMethodErrPost S m0 ksB e (tinyContainerErrdefer ksE) := by
  obtain ⟨hkey', hres', hmem', hdoc', hcur', hitems', hcodes', -, herr',
    herrRefs'⟩ := tinyContainerErrdefer_contract_res hinvE hres
  refine ⟨hkey', ?_, ?_, ?_, ?_, hitems', ?_, hres', ?_, hshape⟩
  · rw [hmem']; exact hmem
  · rw [hdoc']; exact hdoc
  · rw [hcur']; exact hcurN
  · rw [hcur']; exact hcurB
  · rw [hcodes']; exact hcodes
  · rw [herrRefs']
    exact herrRefsE

private theorem listNew_postErr_facts {E : Env} {s t : Invocation}
    {n : Nat} {r : ApiResult} {out : List Arg} {e : PyErr}
    (h : (listNew E).postErr s [.num n] r out e t) :
    r = .null ∧
      e = ⟨.memory, "PyList_New", none, none⟩ ∧
      t = s.raise ⟨.memory, "PyList_New", none, none⟩ ∧
      t.owned = s.owned ∧ t.errRefs = [] := by
  unfold listNew at h
  try dsimp only at h
  obtain ⟨hr, -, he, ht⟩ := h
  refine ⟨hr, he, ht, ?_, ?_⟩
  · rw [ht]; rfl
  · rw [ht]; simp [Invocation.raise, Invocation.errRefs]

private theorem newListFromRefsDenotes_newRef_err {E : Env} {s t : Invocation}
    {slots : List (Option ObjId)} {d : ObjId}
    (hd : newListFromRefsDenotes E s slots (.newRef d) t) : t.err = s.err := by
  rcases hd with ⟨out, e, hpost⟩ | ⟨out, l, t0, hpostOk, hcell, hdisj, ht, hr⟩
  · obtain ⟨hrnull, -, -, -, -⟩ := listNew_postErr_facts hpost
    cases hrnull
  · unfold listNew at hpostOk
    obtain ⟨halloc, -⟩ := hpostOk
    obtain ⟨o, -, -, -, -, ht0⟩ := halloc
    rw [ht]
    change (listInstall t0 l slots).err = s.err
    rw [ht0]
    rfl

private theorem occurs_nil_rev (x : ObjId) :
    ([] : List ObjId).occurs x = 0 := rfl

private theorem occurs_singleton_rev (k x : ObjId) :
    ([k] : List ObjId).occurs x = (if x = k then 1 else 0) := by
  rw [occurs_singleton_local]
  by_cases h : k = x
  · subst h; simp
  · have hx : x ≠ k := fun hh => h hh.symm
    simp [h, hx]

private theorem occurs_cons_rev (a : ObjId) (l : List ObjId) (x : ObjId) :
    (a :: l).occurs x = (if x = a then 1 else 0) + l.occurs x := by
  rw [List.occurs_cons]
  by_cases h : a = x
  · subst h; simp
  · have hx : x ≠ a := fun hh => h hh.symm
    simp [h, hx]

private theorem pairIds_append_local (a b : List (ObjId × ObjId)) :
    pairIds (a ++ b) = pairIds a ++ pairIds b := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp [pairIds, ih, List.append_assoc]

private theorem occurs_pairIds_cons_local (k v : ObjId)
    (rest : List (ObjId × ObjId)) (x : ObjId) :
    (pairIds ((k, v) :: rest)).occurs x =
      (if x = k then 1 else 0) + (if x = v then 1 else 0) +
        (pairIds rest).occurs x := by
  rw [pairIds_cons, occurs_cons_rev, occurs_cons_rev]
  omega

private theorem pairIds_rest_occurs_le_local {s t : Invocation} {k v : ObjId}
    {rest : List (ObjId × ObjId)}
    (hocc : ∀ x, t.owned.occurs x = s.owned.occurs x -
      (if x = k then 1 else 0) - (if x = v then 1 else 0))
    (hcount : ∀ x, (pairIds ((k, v) :: rest)).occurs x ≤ s.owned.occurs x) :
    ∀ x, (pairIds rest).occurs x ≤ t.owned.occurs x := by
  intro x
  have hc := hcount x
  rw [occurs_pairIds_cons_local] at hc
  have heq := hocc x
  omega

private theorem mem_pairIds_fst_local {pairs : List (ObjId × ObjId)}
    {p : ObjId × ObjId} (hp : p ∈ pairs) : p.1 ∈ pairIds pairs := by
  induction pairs with
  | nil => cases hp
  | cons q rest ih =>
      obtain ⟨k, v⟩ := q
      obtain ⟨pk, pv⟩ := p
      simp only [List.mem_cons] at hp
      rcases hp with hEq | hmem
      · rw [hEq]; simp [pairIds_cons]
      · simp only [pairIds_cons, List.mem_cons]
        exact Or.inr (Or.inr (ih hmem))

private theorem mem_pairIds_snd_local {pairs : List (ObjId × ObjId)}
    {p : ObjId × ObjId} (hp : p ∈ pairs) : p.2 ∈ pairIds pairs := by
  induction pairs with
  | nil => cases hp
  | cons q rest ih =>
      obtain ⟨k, v⟩ := q
      obtain ⟨pk, pv⟩ := p
      simp only [List.mem_cons] at hp
      rcases hp with hEq | hmem
      · rw [hEq]; simp [pairIds_cons]
      · simp only [pairIds_cons, List.mem_cons]
        exact Or.inr (Or.inr (ih hmem))

private theorem slotIds_livePairSlots_local (pairs : List (ObjId × ObjId)) :
    slotIds (livePairSlots pairs) = pairIds pairs := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change slotIds ([some k, some v] ++ livePairSlots rest) =
        k :: v :: pairIds rest
      rw [slotIds_append, ih]
      rfl

private theorem slotIds_clearedPairsSlots_local (pairs : List (ObjId × ObjId)) :
    slotIds (clearedPairsSlots pairs) = [] := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change slotIds ([none, none] ++ clearedPairsSlots rest) = []
      rw [slotIds_append, ih]
      rfl

private theorem slotIds_clearedSlots_local (pairs : List (ObjId × ObjId))
    (tail : List (Option ObjId)) :
    slotIds (clearedSlots pairs tail) = slotIds tail := by
  unfold clearedSlots
  rw [slotIds_append, slotIds_clearedPairsSlots_local, List.nil_append]

private theorem clearedPairsSlots_append_local
    (a b : List (ObjId × ObjId)) :
    clearedPairsSlots (a ++ b) = clearedPairsSlots a ++ clearedPairsSlots b := by
  unfold clearedPairsSlots
  rw [List.flatMap_append]

private theorem dictFail_out_ne_local
    (pref rest : List (ObjId × ObjId)) (k v : ObjId) :
    clearedPairsSlots pref ++ [some k, some v] ++ livePairSlots rest ≠
      clearedPairsSlots (pref ++ (k, v) :: rest) := by
  intro h
  rw [clearedPairsSlots_append_local, List.append_assoc] at h
  have hcs : clearedPairsSlots ((k, v) :: rest) =
      none :: none :: clearedPairsSlots rest := by
    simp [clearedPairsSlots]
  rw [hcs] at h
  have h2 := List.append_cancel_left h
  simp only [List.cons_append] at h2
  cases h2

private theorem slotIds_failureOut_local
    (pref rest : List (ObjId × ObjId)) (k v : ObjId)
    (tail : List (Option ObjId)) :
    slotIds (clearedPairsSlots pref ++ [some k, some v] ++
      livePairSlots rest ++ tail) =
      [k, v] ++ pairIds rest ++ slotIds tail := by
  simp only [slotIds_append, slotIds_clearedPairsSlots_local,
    slotIds_livePairSlots_local, List.nil_append]
  rfl

private theorem dictLoopTrace_failure_counts {E : Env} {S : Singletons}
    {d : ObjId} {s0 sf : Invocation} {pairs : List (ObjId × ObjId)}
    {out : List (Option ObjId)}
    (h : DictLoopTrace E S d s0 pairs sf out)
    (hinit : Invocation.MultiSafe S s0) (hdOwn : d ∈ s0.owned)
    (hoccD : s0.owned.occurs d = 1)
    (hdNe : ∀ p ∈ pairs, p.1 ≠ d ∧ p.2 ≠ d)
    (hcount : ∀ x, (pairIds pairs).occurs x ≤ s0.owned.occurs x)
    (pref rest : List (ObjId × ObjId)) (k v : ObjId)
    (hdecomp : pairs = pref ++ (k, v) :: rest)
    (hout : out = clearedPairsSlots pref ++ [some k, some v] ++
      livePairSlots rest) :
    Invocation.MultiSafe S sf ∧ d ∉ sf.owned ∧
      (∀ x, x ≠ d → sf.owned.occurs x =
        s0.owned.occurs x - (pairIds pref).occurs x) := by
  revert hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
  induction h with
  | nil s =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      simp at hdecomp
  | success a0 a1 a2 af k0 v0 cached hh rest0 outRest hcache hhash hpre hset
      hrel hp hr ih =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      cases pref with
      | nil =>
          rw [List.nil_append] at hdecomp
          have h' : none :: none :: outRest =
              some k :: some v :: livePairSlots rest := by
            apply Eq.trans hout
            simp [clearedPairsSlots]
          simp at h'
      | cons p0 prefTail =>
          cases p0 with
          | mk kp vp =>
              simp only [List.cons_append] at hdecomp
              injection hdecomp with hpEq hrest
              injection hpEq with hkEq hvEq
              subst kp
              subst vp
              have houtRest : outRest = clearedPairsSlots prefTail ++
                  [some k, some v] ++ livePairSlots rest := by
                simpa [clearedPairsSlots, List.append_assoc] using hout
              have hcountRest : ∀ x,
                  (pairIds rest0).occurs x ≤ a2.owned.occurs x :=
                pairIds_rest_occurs_le_local (s := a0) (t := a2)
                  (k := k0) (v := v0) (rest := rest0) hp.occ_eq hcount
              have hdNeRest : ∀ p ∈ rest0, p.1 ≠ d ∧ p.2 ≠ d :=
                fun p hpMem => hdNe p (List.mem_cons_of_mem _ hpMem)
              have hdOwn2 : d ∈ a2.owned := hp.d_kept hdOwn
              have hk0d : k0 ≠ d := (hdNe (k0, v0) (by simp)).1
              have hv0d : v0 ≠ d := (hdNe (k0, v0) (by simp)).2
              have hoccD2 : a2.owned.occurs d = 1 := by
                rw [hp.occ_eq d]
                have hdk0 : ¬ d = k0 := fun h => hk0d h.symm
                have hdv0 : ¬ d = v0 := fun h => hv0d h.symm
                rw [if_neg hdk0, if_neg hdv0]
                simpa [hoccD]
              obtain ⟨hMf, hdNot, hdelt⟩ :=
                ih hp.multiSafe hdOwn2 hoccD2 hdNeRest hcountRest
                  prefTail rest k v hrest houtRest
              refine ⟨hMf, hdNot, ?_⟩
              intro x hxd
              have hcons := occurs_pairIds_cons_local k0 v0 prefTail x
              have hprefLeRest : (pairIds prefTail).occurs x ≤
                  (pairIds rest0).occurs x := by
                rw [hrest, pairIds_append_local, occurs_append_local]
                omega
              have hleC : (pairIds prefTail).occurs x ≤ a2.owned.occurs x :=
                Nat.le_trans hprefLeRest (hcountRest x)
              have hleH : (if x = k0 then (1 : Nat) else 0) +
                  (if x = v0 then 1 else 0) +
                  (pairIds prefTail).occurs x ≤ a0.owned.occurs x := by
                have hc := hcount x
                rw [occurs_pairIds_cons_local] at hc
                omega
              rw [hdelt x hxd, hp.occ_eq x, hcons]
              omega
  | hashFail a0 a1 k0 v0 rest0 cached rH outH e hcache hmiss hpostHash hp =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      cases pref with
      | cons p0 prefTail =>
          simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
            List.nil_append] at hout
          injection hout with hbad _
          cases hbad
      | nil =>
          simp only [List.nil_append] at hdecomp
          injection hdecomp with hpEq hrest
          injection hpEq with hkEq hvEq
          subst k
          subst v
          subst rest
          have hdNot : d ∉ (a1.releaseOne d).owned := by
            intro hmem
            have hpos := List.occurs_pos_of_mem hmem
            have hdocc := hp.d_occ
            omega
          refine ⟨hp.multiSafe, hdNot, ?_⟩
          intro x hxd
          rw [hp.other_occ x hxd]
          simp [pairIds, List.occurs]
  | setFail a0 a1 k0 v0 rest0 hh rK outK e hpostSet hp =>
      intro hinit hdOwn hoccD hdNe hcount pref rest k v hdecomp hout
      cases pref with
      | cons p0 prefTail =>
          simp only [clearedPairsSlots, List.flatMap_cons, List.cons_append,
            List.nil_append] at hout
          injection hout with hbad _
          cases hbad
      | nil =>
          simp only [List.nil_append] at hdecomp
          injection hdecomp with hpEq hrest
          injection hpEq with hkEq hvEq
          subst k
          subst v
          subst rest
          have hdNot : d ∉ (a1.releaseOne d).owned := by
            intro hmem
            have hpos := List.occurs_pos_of_mem hmem
            have hdocc := hp.d_occ
            omega
          refine ⟨hp.multiSafe, hdNot, ?_⟩
          intro x hxd
          rw [hp.other_occ x hxd]
          simp [pairIds, List.occurs]

private theorem dictLoopTrace_cleared_err_local {E : Env} {S : Singletons}
    {d : ObjId} :
    ∀ {s0 pairs sf out}, DictLoopTrace E S d s0 pairs sf out →
      out = clearedPairsSlots pairs → sf.err = s0.err := by
  intro s0 pairs sf out h
  induction h with
  | nil s =>
      intro _
      rfl
  | success s0 s1 s2 sf k v cached hh rest outRest hcache hhash hpre hset
      hrel hp hr ih =>
      intro hout
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs] at hout
      have houtRest : outRest = clearedPairsSlots rest := by
        simpa using congrArg (List.drop 2) hout
      have htail := ih houtRest
      have h1eq : s1.err = s0.err := by
        obtain ⟨rK, outK, hpostSet⟩ := hset
        exact (knownHash_ok_reference_unchanged hpostSet).2.2
      have h2eq : s2.err = s1.err := by
        rcases hrel with ⟨-, -, -, -, hrelEq, -⟩
        rw [hrelEq]
        simp [Invocation.releaseOne]
      rw [htail, h2eq, h1eq]
  | hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro hout
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs] at hout
      cases hout
  | setFail s0 s1 k v rest hh rK outK e hpostSet hp =>
      intro hout
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs] at hout
      cases hout

private theorem dictLoopTrace_errRefs_nil_local {E : Env} {S : Singletons}
    {d : ObjId} :
    ∀ {s0 pairs sf out}, DictLoopTrace E S d s0 pairs sf out →
      out ≠ clearedPairsSlots pairs → sf.errRefs = [] := by
  intro s0 pairs sf out h
  induction h with
  | nil s =>
      intro hne
      exact absurd rfl hne
  | success s0 s1 s2 sf k v cached hh rest outRest hcache hhash hpre hset
      hrel hp hr ih =>
      intro hne
      apply ih
      intro hrest
      apply hne
      have hcs : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        simp [clearedPairsSlots]
      rw [hcs, hrest]
  | hashFail s0 s1 k v rest cached rH outH e hcache hmiss hpostHash hp =>
      intro _
      unfold objectHash at hpostHash
      try dsimp only at hpostHash
      obtain ⟨-, -, -, htHash⟩ := hpostHash
      rw [htHash]
      simp [Invocation.errRefs, Invocation.raise, Invocation.releaseOne]
  | setFail s0 s1 k v rest hh rK outK e hpostSet hp =>
      intro _
      unfold dictSetItemKnownHash at hpostSet
      try dsimp only at hpostSet
      obtain ⟨-, -, -, htSet⟩ := hpostSet
      rw [htSet]
      simp [Invocation.errRefs, Invocation.raise, Invocation.releaseOne]

private theorem allocPostDict_multiSafe {S : Singletons} {s t : Invocation}
    {r : ApiResult} (hs : Invocation.MultiSafe S s)
    (h : AllocPost s (.dict []) r t) : Invocation.MultiSafe S t :=
  allocPost_multiSafe hs h rfl rfl rfl (by decide) (by decide) (by decide)

private theorem newDictCreation_multiSafe_local {S : Singletons} {E : Env}
    {s t0 : Invocation} {pairs : List (ObjId × ObjId)} {d : ObjId}
    (hs : Invocation.MultiSafe S s)
    (hcre : NewDictCreationPost E s pairs d t0) :
    Invocation.MultiSafe S t0 := by
  rcases hcre with ⟨hchoice, -, -, -⟩
  rcases hchoice with ⟨-, out, hpost⟩ | ⟨-, out, hpost⟩
  · unfold dictNew at hpost
    try dsimp only at hpost
    obtain ⟨halloc, -⟩ := hpost
    exact allocPostDict_multiSafe hs halloc
  · unfold dictNewPresized at hpost
    try dsimp only at hpost
    obtain ⟨halloc, -⟩ := hpost
    exact allocPostDict_multiSafe hs halloc

private theorem tinyDictFromRefsDenotes_newRef_err {S : Singletons} {E : Env}
    {s t : Invocation} {slots outSlots : List (Option ObjId)} {k : ObjId}
    (hden : TinyDictFromRefsDenotes S E s slots (.newRef k) t outSlots) :
    t.err = s.err := by
  rcases hden with
    ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hrnew, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k0, v, d, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, houtSlots⟩
  · unfold dictNew at hpostErr
    try dsimp only at hpostErr
    obtain ⟨hrnull, -, -, -⟩ := hpostErr
    cases hrnull
  · unfold dictNewPresized at hpostErr
    try dsimp only at hpostErr
    obtain ⟨hrnull, -, -, -⟩ := hpostErr
    cases hrnull
  · have ht0 : t0.err = s.err := by
      rcases hcre with ⟨hchoice, -, -, -⟩
      rcases hchoice with ⟨-, out, hpost⟩ | ⟨-, out, hpost⟩
      · unfold dictNew at hpost
        try dsimp only at hpost
        obtain ⟨halloc, -⟩ := hpost
        obtain ⟨o, r, hfresh, hown, hbor, ht0⟩ := halloc
        rw [ht0]; rfl
      · unfold dictNewPresized at hpost
        try dsimp only at hpost
        obtain ⟨halloc, -⟩ := hpost
        obtain ⟨o, r, hfresh, hown, hbor, ht0⟩ := halloc
        rw [ht0]; rfl
    have htr := dictLoopTrace_cleared_err_local htrace rfl
    rw [ht, htr, ht0]
  · cases hrnew

private theorem tinyDictFromRefsDenotes_null_errRefs_nil {S : Singletons}
    {E : Env} {s t : Invocation} {slots outSlots : List (Option ObjId)}
    (hden : TinyDictFromRefsDenotes S E s slots .null t outSlots) :
    t.errRefs = [] := by
  rcases hden with
    ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hrnew, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k0, v, d, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, houtSlots⟩
  · unfold dictNew at hpostErr
    try dsimp only at hpostErr
    obtain ⟨-, -, he, htEq⟩ := hpostErr
    rw [htEq]
    simp [Invocation.raise, Invocation.errRefs, he]
  · unfold dictNewPresized at hpostErr
    try dsimp only at hpostErr
    obtain ⟨-, -, he, htEq⟩ := hpostErr
    rw [htEq]
    simp [Invocation.raise, Invocation.errRefs, he]
  · cases hrnew
  · have hne : (clearedPairsSlots pref ++ [some k0, some v] ++
        livePairSlots rest) ≠ clearedPairsSlots sp.pairs := by
      rw [hsplit]
      exact dictFail_out_ne_local pref rest k0 v
    rw [ht]
    exact dictLoopTrace_errRefs_nil_local htrace hne

private theorem tinyDictFromRefsDenotes_null_sub_slots {S : Singletons}
    {E : Env} {m0 : Mem} {ksC : TinyKeyClientState} {s t : Invocation}
    {slots outSlots : List (Option ObjId)}
    (hinvC : TinyKeyInvariant S m0 ksC) (hs : ksC.st.inv = s)
    (hslots : ksC.st.items = slots)
    (hden : TinyDictFromRefsDenotes S E s slots .null t outSlots) :
    ∀ x, t.owned.occurs x - (slotIds outSlots).occurs x =
      s.owned.occurs x - (slotIds slots).occurs x := by
  rcases hden with
    ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hrnew, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k0, v, d, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, houtSlots⟩
  · unfold dictNew at hpostErr
    try dsimp only at hpostErr
    obtain ⟨-, -, he, htEq⟩ := hpostErr
    intro x
    rw [htEq, houtSlots]
    rfl
  · unfold dictNewPresized at hpostErr
    try dsimp only at hpostErr
    obtain ⟨-, -, he, htEq⟩ := hpostErr
    intro x
    rw [htEq, houtSlots]
    rfl
  · cases hrnew
  · rcases hcre with ⟨hchoice, ht0own, hdfresh, hcell⟩
    have hsMulti : Invocation.MultiSafe S s := by
      simpa [hs] using hinvC.tiny.multiSafe
    have hMt0 : Invocation.MultiSafe S t0 :=
      newDictCreation_multiSafe_local hsMulti ⟨hchoice, ht0own, hdfresh, hcell⟩
    have hslotIdsSlots : slotIds slots =
        pairIds sp.pairs ++ slotIds sp.tail := by
      have h := congrArg slotIds sp.split
      rw [slotIds_append, slotIds_livePairSlots_local] at h
      exact h
    have hpairSlots : ∀ p ∈ sp.pairs,
        p.1 ∈ slotIds slots ∧ p.2 ∈ slotIds slots := by
      intro p hpMem
      constructor
      · rw [hslotIdsSlots]
        exact List.mem_append.mpr (Or.inl (mem_pairIds_fst_local hpMem))
      · rw [hslotIdsSlots]
        exact List.mem_append.mpr (Or.inl (mem_pairIds_snd_local hpMem))
    have hdNe : ∀ p ∈ sp.pairs, p.1 ≠ d ∧ p.2 ≠ d := by
      intro p hpMem
      have hps := hpairSlots p hpMem
      have hmem1 : p.1 ∈ s.owned := by
        have hpos := List.occurs_pos_of_mem hps.1
        have hb := hinvC.tiny.slotBound p.1
        rw [hslots, hs] at hb
        exact mem_of_occurs_pos_local (by omega)
      have hmem2 : p.2 ∈ s.owned := by
        have hpos := List.occurs_pos_of_mem hps.2
        have hb := hinvC.tiny.slotBound p.2
        rw [hslots, hs] at hb
        exact mem_of_occurs_pos_local (by omega)
      exact ⟨fun h => hdfresh (h ▸ hmem1), fun h => hdfresh (h ▸ hmem2)⟩
    have hleSlotOwn : ∀ x, (slotIds slots).occurs x ≤ s.owned.occurs x := by
      intro x
      have hb := hinvC.tiny.slotBound x
      rw [hslots, hs] at hb
      exact hb
    have hcount : ∀ x, (pairIds sp.pairs).occurs x ≤ t0.owned.occurs x := by
      intro x
      have hleSlot : (pairIds sp.pairs).occurs x ≤ (slotIds slots).occurs x := by
        rw [hslotIdsSlots, occurs_append_local]
        omega
      have hleOwn : (pairIds sp.pairs).occurs x ≤ s.owned.occurs x :=
        Nat.le_trans hleSlot (hleSlotOwn x)
      by_cases hxd : x = d
      · subst x
        have hdZero : s.owned.occurs d = 0 :=
          List.occurs_eq_zero_of_not_mem hdfresh
        have hleZero : (pairIds sp.pairs).occurs d = 0 := by omega
        rw [ht0own, List.occurs_cons]
        have hif : (if d = d then (1 : Nat) else 0) = 1 := by simp
        rw [hif]
        omega
      · rw [ht0own, List.occurs_cons]
        have hne : ¬ d = x := fun h => hxd h.symm
        rw [if_neg hne, Nat.zero_add]
        exact hleOwn
    have hdOwn0 : d ∈ t0.owned := by
      rw [ht0own]
      exact List.mem_cons_self ..
    have hoccD0 : t0.owned.occurs d = 1 := by
      rw [ht0own, List.occurs_cons]
      have hdZero : s.owned.occurs d = 0 :=
        List.occurs_eq_zero_of_not_mem hdfresh
      simp [hdZero]
    obtain ⟨hMsf, hdNotF, hdeltaF⟩ :=
      dictLoopTrace_failure_counts htrace hMt0 hdOwn0 hoccD0 hdNe hcount
        pref rest k0 v hsplit rfl
    have hdOcc_s : s.owned.occurs d = 0 :=
      List.occurs_eq_zero_of_not_mem hdfresh
    have hpairDZero : (pairIds sp.pairs).occurs d = 0 := by
      have hle := hleSlotOwn d
      have hleSlot : (pairIds sp.pairs).occurs d ≤ (slotIds slots).occurs d := by
        rw [hslotIdsSlots, occurs_append_local]
        omega
      omega
    have hprefDZero : (pairIds pref).occurs d = 0 := by
      have hpairsEq : pairIds sp.pairs =
          pairIds pref ++ pairIds ((k0, v) :: rest) := by
        rw [← pairIds_append_local, ← hsplit]
      have htot := hpairDZero
      rw [hpairsEq, occurs_append_local] at htot
      omega
    intro x
    rw [ht, houtSlots]
    have houtOcc : (slotIds (clearedPairsSlots pref ++ [some k0, some v] ++
        livePairSlots rest ++ sp.tail)).occurs x =
        (if x = k0 then 1 else 0) + (if x = v then 1 else 0) +
          (pairIds rest).occurs x + (slotIds sp.tail).occurs x := by
      rw [slotIds_failureOut_local]
      simp only [occurs_append_local, occurs_cons_rev, occurs_nil_rev]
      omega
    have hspPairsEq : sp.pairs = pref ++ (k0, v) :: rest := hsplit
    have hpairsOcc : (pairIds sp.pairs).occurs x =
        (pairIds pref).occurs x + (if x = k0 then 1 else 0) +
          (if x = v then 1 else 0) + (pairIds rest).occurs x := by
      rw [hspPairsEq, pairIds_append_local, occurs_append_local,
        occurs_pairIds_cons_local]
      omega
    have hslotSlotsOcc : (slotIds slots).occurs x =
        (pairIds pref).occurs x + (if x = k0 then 1 else 0) +
          (if x = v then 1 else 0) + (pairIds rest).occurs x +
            (slotIds sp.tail).occurs x := by
      rw [hslotIdsSlots, occurs_append_local, hpairsOcc]
    rw [houtOcc, hslotSlotsOcc]
    by_cases hxd : x = d
    · subst x
      have hdsOwn : s.owned.occurs d = 0 := hdOcc_s
      have hnot : d ∉ t'.owned := hdNotF
      have htZero : t'.owned.occurs d = 0 :=
        List.occurs_eq_zero_of_not_mem hnot
      rw [htZero, hprefDZero, hdsOwn]
      have hpairRestD : (pairIds rest).occurs d = 0 := by
        have htot := hpairDZero
        rw [hpairsOcc] at htot
        omega
      have htailD : (slotIds sp.tail).occurs d = 0 := by
        have htot := hleSlotOwn d
        rw [hslotSlotsOcc] at htot
        omega
      rw [hpairRestD, htailD]
      simp
    · have ht0x : t0.owned.occurs x = s.owned.occurs x := by
        rw [ht0own, List.occurs_cons]
        have hne : ¬ d = x := fun h => hxd h.symm
        rw [if_neg hne, Nat.zero_add]
      have hdelta := hdeltaF x hxd
      rw [hdelta, ht0x]
      omega

/-! ## Loop-state frame and arithmetic helpers -/

private theorem tinyContainerErrRefs_eq_nil_of_err_none {s : Invocation}
    (h : s.err = none) : s.errRefs = [] := by
  unfold Invocation.errRefs
  rw [h]

private theorem tinyContainerAdvance_frame (ks : TinyKeyClientState) (k : Nat) :
    (tinyContainerAdvance ks k).st.mem = ks.st.mem ∧
    (tinyContainerAdvance ks k).st.doc = ks.st.doc ∧
    (tinyContainerAdvance ks k).st.cur.n = ks.st.cur.n ∧
    (tinyContainerAdvance ks k).st.cur.bytes = ks.st.cur.bytes ∧
    (tinyContainerAdvance ks k).st.cur.i = ks.st.cur.i + k ∧
    (tinyContainerAdvance ks k).st.items = ks.st.items ∧
    (tinyContainerAdvance ks k).st.codes = ks.st.codes ∧
    (tinyContainerAdvance ks k).st.inv = ks.st.inv ∧
    (tinyContainerAdvance ks k).kc = ks.kc := by
  simp [tinyContainerAdvance]

private theorem tinyContainerSkipWs_frame (ks : TinyKeyClientState) :
    (tinyContainerSkipWs ks).st.mem = ks.st.mem ∧
    (tinyContainerSkipWs ks).st.doc = ks.st.doc ∧
    (tinyContainerSkipWs ks).st.cur.n = ks.st.cur.n ∧
    (tinyContainerSkipWs ks).st.cur.bytes = ks.st.cur.bytes ∧
    (tinyContainerSkipWs ks).st.cur.i =
      tinySkipWsModel ks.st.cur.bytes ks.st.cur.n ks.st.cur.i ∧
    (tinyContainerSkipWs ks).st.items = ks.st.items ∧
    (tinyContainerSkipWs ks).st.codes = ks.st.codes ∧
    (tinyContainerSkipWs ks).st.inv = ks.st.inv ∧
    (tinyContainerSkipWs ks).kc = ks.kc := by
  simp [tinyContainerSkipWs, tinySkipWsStep]

private theorem tinyContainerSkipWs_i_ge (ks : TinyKeyClientState) :
    ks.st.cur.i ≤ (tinyContainerSkipWs ks).st.cur.i := by
  have h := tinySkipWsModel_ge ks.st.cur.bytes ks.st.cur.n ks.st.cur.i
  simpa [tinyContainerSkipWs, tinySkipWsStep] using h

private theorem tinyContainerSkipWs_i_le (ks : TinyKeyClientState)
    (h : ks.st.cur.i ≤ ks.st.cur.n) :
    (tinyContainerSkipWs ks).st.cur.i ≤ ks.st.cur.n := by
  have h' := tinySkipWsModel_le ks.st.cur.bytes ks.st.cur.n ks.st.cur.i h
  simpa [tinyContainerSkipWs, tinySkipWsStep] using h'

private theorem tinyContainerClearItems_invariant
    {S : Singletons} {m0 : Mem} {ks : TinyKeyClientState}
    (hinv : TinyKeyInvariant S m0 ks) :
    TinyKeyInvariant S m0 (tinyContainerClearItems ks) := by
  refine ⟨?_, ?_, ?_⟩
  · have htiny := hinv.tiny.itemsFrame (items' := [])
      (by simp [tinyItemCapacity])
      (fun x => by
        have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
        rw [hz]
        exact Nat.zero_le _)
      (fun o ho => by
        have hbad : o ∈ slotIds ([] : List (Option ObjId)) := ho
        simp [slotIds] at hbad)
    simpa [tinyContainerClearItems] using htiny
  · simpa [tinyContainerClearItems] using hinv.cache
  · intro x
    have hc := hinv.cache.owned_bound x
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    simpa [tinyContainerClearItems, hz] using hc

private theorem tinyContainerRestore_invariant
    {S : Singletons} {m0 : Mem} {cur ks1 : TinyKeyClientState}
    {saved : List (Option ObjId)}
    (hcur : TinyKeyInvariant S m0 cur)
    (hsaved : cur.st.items = saved)
    (hkey1 : TinyKeyInvariant S m0 ks1)
    (hresEq : ∀ x, tinyResidualOwned ks1 x = tinyResidualOwned cur x)
    (hdisj : ∀ o ∈ slotIds saved, o ∉ ks1.st.inv.errRefs) :
    TinyKeyInvariant S m0 (tinyContainerRestore ks1 saved) := by
  have hcap : saved.length ≤ tinyItemCapacity := by
    rw [← hsaved]
    exact hcur.tiny.itemsCap
  have hslotLe : ∀ x, (slotIds saved).occurs x ≤ ks1.st.inv.owned.occurs x := by
    intro x
    have hcomb := hcur.combined x
    rw [hsaved] at hcomb
    have hresCur : tinyResidualOwned cur x ≥ (slotIds saved).occurs x := by
      unfold tinyResidualOwned
      omega
    have hres1 := hresEq x
    have hkc1 := hkey1.cache.owned_bound x
    have hres1ge : tinyResidualOwned ks1 x ≥ (slotIds saved).occurs x := by
      rw [hres1]
      exact hresCur
    unfold tinyResidualOwned at hres1ge hkc1
    omega
  have htiny : TinyInvariant S m0
      { ks1.st with items := saved } :=
    hkey1.tiny.itemsFrame (items' := saved) hcap hslotLe
      (fun o ho => hdisj o ho)
  have hcomb : ∀ x, (slotIds saved).occurs x +
      ks1.kc.ids.occurs x ≤ ks1.st.inv.owned.occurs x := by
    intro x
    have hres := hresEq x
    have hresCur : tinyResidualOwned cur x ≥ (slotIds saved).occurs x := by
      have hc := hcur.combined x
      rw [hsaved] at hc
      unfold tinyResidualOwned
      omega
    have hkc1 := hkey1.cache.owned_bound x
    have hge : tinyResidualOwned ks1 x ≥ (slotIds saved).occurs x := by
      rw [hres]
      exact hresCur
    unfold tinyResidualOwned at hge hkc1
    omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [tinyContainerRestore] using htiny
  · simpa [tinyContainerRestore] using hkey1.cache
  · simpa [tinyContainerRestore] using hcomb

private theorem tinyContainerChildErrRestorePost {S : Singletons} {m0 : Mem}
    {base cur ksOut : TinyKeyClientState} {saved : List (Option ObjId)}
    {e : TinySourceError}
    (hcur : TinyKeyInvariant S m0 cur)
    (hsaved : cur.st.items = saved)
    (hkeyOut : TinyKeyInvariant S m0 ksOut)
    (hresEq : ∀ x, tinyResidualOwned ksOut x = tinyResidualOwned cur x)
    (hdisjSaved : ∀ o ∈ slotIds saved, o ∉ ksOut.st.inv.errRefs)
    (herrRefsOut : ksOut.st.inv.errRefs = [])
    (hmemOut : ksOut.st.mem = cur.st.mem)
    (hdocOut : ksOut.st.doc = cur.st.doc)
    (hcurNOut : ksOut.st.cur.n = cur.st.cur.n)
    (hcurBOut : ksOut.st.cur.bytes = cur.st.cur.bytes)
    (hcodesOut : ksOut.st.codes = cur.st.codes)
    (hmemCur : cur.st.mem = base.st.mem)
    (hdocCur : cur.st.doc = base.st.doc)
    (hcurNCur : cur.st.cur.n = base.st.cur.n)
    (hcurBCur : cur.st.cur.bytes = base.st.cur.bytes)
    (hcodesCur : cur.st.codes = base.st.codes)
    (hresCur : ∀ x, tinyResidualOwned cur x =
      tinyResidualOwned base x + (slotIds cur.st.items).occurs x)
    (hshape : e = .fallback ∨ ∃ f : Fail, e = .fail f) :
    TinyMethodErrPost S m0 base e
      (tinyContainerErrdefer (tinyContainerRestore ksOut saved)) := by
  let ksRest := tinyContainerRestore ksOut saved
  have hkeyRest : TinyKeyInvariant S m0 ksRest :=
    tinyContainerRestore_invariant (S := S) (m0 := m0)
      (cur := cur) (ks1 := ksOut) (saved := saved)
      hcur hsaved hkeyOut hresEq hdisjSaved
  have hmemRest : ksRest.st.mem = base.st.mem := by
    have h1 : ksRest.st.mem = ksOut.st.mem := by
      simp [ksRest, tinyContainerRestore]
    rw [h1, hmemOut, hmemCur]
  have hdocRest : ksRest.st.doc = base.st.doc := by
    have h1 : ksRest.st.doc = ksOut.st.doc := by
      simp [ksRest, tinyContainerRestore]
    rw [h1, hdocOut, hdocCur]
  have hcurNRest : ksRest.st.cur.n = base.st.cur.n := by
    have h1 : ksRest.st.cur.n = ksOut.st.cur.n := by
      simp [ksRest, tinyContainerRestore]
    rw [h1, hcurNOut, hcurNCur]
  have hcurBRest : ksRest.st.cur.bytes = base.st.cur.bytes := by
    have h1 : ksRest.st.cur.bytes = ksOut.st.cur.bytes := by
      simp [ksRest, tinyContainerRestore]
    rw [h1, hcurBOut, hcurBCur]
  have hcodesRest : ksRest.st.codes = base.st.codes := by
    have h1 : ksRest.st.codes = ksOut.st.codes := by
      simp [ksRest, tinyContainerRestore]
    rw [h1, hcodesOut, hcodesCur]
  have hresRest : ∀ x, tinyResidualOwned ksRest x =
      tinyResidualOwned base x + (slotIds ksRest.st.items).occurs x := by
    intro x
    have h1 : tinyResidualOwned ksRest x = tinyResidualOwned ksOut x := by
      simp [tinyResidualOwned, ksRest, tinyContainerRestore]
    rw [h1, hresEq x, hresCur x]
    have h2 : ksRest.st.items = cur.st.items := by
      simp [ksRest, tinyContainerRestore, hsaved]
    rw [h2]
  have herrRefsRest : ksRest.st.inv.errRefs = [] := by
    simpa [ksRest, tinyContainerRestore] using herrRefsOut
  exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
    (ksB := base) (ksE := ksRest) (e := e)
    hkeyRest hmemRest hdocRest hcurNRest hcurBRest hcodesRest
    hresRest herrRefsRest hshape

private theorem tinyDictFromRefsDenotes_newRef_split {S : Singletons} {E : Env}
    {s t : Invocation} {slots outSlots : List (Option ObjId)} {k : ObjId}
    (hden : TinyDictFromRefsDenotes S E s slots (.newRef k) t outSlots) :
    ∃ sp : DictSlotSplit slots, outSlots = clearedSlots sp.pairs sp.tail := by
  rcases hden with
    ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hrnew, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k0, v, d, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, houtSlots⟩
  · unfold dictNew at hpostErr
    try dsimp only at hpostErr
    obtain ⟨hrnull, -, -, -⟩ := hpostErr
    cases hrnull
  · unfold dictNewPresized at hpostErr
    try dsimp only at hpostErr
    obtain ⟨hrnull, -, -, -⟩ := hpostErr
    cases hrnull
  · exact ⟨sp, houtSlots⟩
  · cases hrnew

private theorem livePairSlots_length_local (pairs : List (ObjId × ObjId)) :
    (livePairSlots pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      change ([some k, some v] ++ livePairSlots rest).length =
        2 * (rest.length + 1)
      rw [List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem tinyDictFromRefsDenotes_null_empty {S : Singletons} {E : Env}
    {s t : Invocation} {outSlots : List (Option ObjId)}
    (hden : TinyDictFromRefsDenotes S E s ([] : List (Option ObjId))
      .null t outSlots) :
    outSlots = [] := by
  rcases hden with
    ⟨out, e, hzero, hpostErr, houtSlots⟩ |
    ⟨out, e, hnz, hpostErr, houtSlots⟩ |
    ⟨sp, d, t0, t', out, hcre, hpairs, htrace, hrnew, ht, houtSlots⟩ |
    ⟨sp, pref, rest, k0, v, d, t0, t', hsplit, hcre, hpairs, htrace, hrnew,
      ht, houtSlots⟩
  · exact houtSlots
  · have h0 : ([] : List (Option ObjId)).length / 2 = 0 := rfl
    exfalso
    exact absurd h0 hnz
  · cases hrnew
  · have hpairs : sp.pairs = [] := by
      have hlen : ([] : List (Option ObjId)).length =
          (livePairSlots sp.pairs).length + sp.tail.length := by
        have h := congrArg List.length sp.split
        rw [List.length_append] at h
        exact h
      have hl := livePairSlots_length_local sp.pairs
      have hlt : sp.pairs.length = 0 := by
        simp at hlen
        omega
      exact List.eq_nil_of_length_eq_zero hlt
    rw [hpairs] at hsplit
    cases pref with
    | nil => simp at hsplit
    | cons p prefTail => simp at hsplit

private theorem tinyResidual_container_arith (R O C S K : Nat)
    (hOC : C ≤ O) (hres : O - C = R + S) :
    (O - S + K) - C = R + K := by
  have hle : S + C ≤ O := by omega
  have h1 : (O - S + K) - C = (O - C) - S + K := by omega
  rw [h1, hres]
  omega

private theorem dictSlotSplit_tail_nil_of_even {slots : List (Option ObjId)}
    (sp : DictSlotSplit slots) (heven : ∃ m, slots.length = 2 * m) :
    sp.tail = [] := by
  rcases heven with ⟨m, hm⟩
  have hlen : slots.length = (livePairSlots sp.pairs).length + sp.tail.length := by
    have h := congrArg List.length sp.split
    rw [List.length_append] at h
    exact h
  have hlenPairs := livePairSlots_length_local sp.pairs
  have htailLe : sp.tail.length ≤ 1 := sp.tailLen
  have htail0 : sp.tail.length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero htail0

private theorem tinyOkPost_assemble {S : Singletons} {m0 : Mem}
    {ks ks' : TinyKeyClientState} {o : ObjId}
    (hinv : TinyKeyInvariant S m0 ks')
    (hmem : ks'.st.mem = ks.st.mem) (hdoc : ks'.st.doc = ks.st.doc)
    (hcurN : ks'.st.cur.n = ks.st.cur.n)
    (hcurB : ks'.st.cur.bytes = ks.st.cur.bytes)
    (hitems : ks'.st.items = [])
    (hcodes : ks'.st.codes = ks.st.codes)
    (herr : ks'.st.inv.err = none) (hown : o ∈ ks'.st.inv.owned)
    (hi : ks.st.cur.i < ks'.st.cur.i)
    (hile : ks'.st.cur.i ≤ ks'.st.cur.n)
    (hres : ∀ x : ObjId, tinyResidualOwned ks' x =
      tinyResidualOwned ks x + (if x = o then 1 else 0)) :
    TinyMethodOkPost S m0 ks o ks' := by
  refine ⟨hinv, hmem, hdoc, hcurN, hcurB, hitems, hcodes, herr, hown,
    ?_, hi, hile, hres⟩
  rw [tinyContainerErrRefs_eq_nil_of_err_none herr]
  simp

private theorem tinyErrPost_assemble {S : Singletons} {m0 : Mem}
    {ks ks' : TinyKeyClientState} {e : TinySourceError}
    (hinv : TinyKeyInvariant S m0 ks')
    (hmem : ks'.st.mem = ks.st.mem) (hdoc : ks'.st.doc = ks.st.doc)
    (hcurN : ks'.st.cur.n = ks.st.cur.n)
    (hcurB : ks'.st.cur.bytes = ks.st.cur.bytes)
    (hitems : ks'.st.items = [])
    (hcodes : ks'.st.codes = ks.st.codes)
    (hres : ∀ x : ObjId, tinyResidualOwned ks' x = tinyResidualOwned ks x)
    (herrNil : ks'.st.inv.errRefs = [])
    (hshape : e = .fallback ∨ ∃ f : Fail, e = .fail f) :
    TinyMethodErrPost S m0 ks e ks' := by
  refine ⟨hinv, hmem, hdoc, hcurN, hcurB, hitems, hcodes, hres, herrNil, hshape⟩

/-! ## Container method contracts -/

/-- Recursive item-frame composition for nested `self.value()` calls: suspend
the parent item frame, run a `TinyFullMethodSpec` child, push a successful
child result onto the saved frame under the slot capacity bound, or hand the
saved frame to the item `errdefer` on child error. -/
theorem tinyRecursiveFrame_contract {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (herr : ks.st.inv.err = none) (hi : ks.st.cur.i < ks.st.cur.n)
    (hn : ks.st.cur.n ≤ tinyBoundBytes)
    (child : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    (hchild : TinyFullMethodSpec S m0 child)
    (saved : List (Option ObjId)) (hsaved : ks.st.items = saved)
    (hcap : saved.length < tinyItemCapacity) :
    let ks0 := { ks with st := { ks.st with items := [] } }
    let out := child ks0
    let ks1 := out.2
    (∀ o, out.1 = .ok o →
      TinyMethodOkPost S m0 ks0 o ks1 ∧
      TinyKeyInvariant S m0
        { ks1 with st := { ks1.st with items := saved ++ [some o] } } ∧
      (∀ x, (slotIds (saved ++ [some o])).occurs x ≤
        tinyResidualOwned ks1 x)) ∧
    (∀ e, out.1 = .error e →
      TinyMethodErrPost S m0 ks0 e ks1 ∧
      (∀ x, tinyResidualOwned ks1 x = tinyResidualOwned ks x) ∧
      TinyKeyInvariant S m0 ks1 ∧
      (∀ o ∈ slotIds saved, o ∉ ks1.st.inv.errRefs)) := by
  try dsimp only
  let ks0 : TinyKeyClientState := { ks with st := { ks.st with items := [] } }
  let out := child ks0
  let ks1 := out.2
  change (∀ o, out.1 = .ok o →
    TinyMethodOkPost S m0 ks0 o ks1 ∧
    TinyKeyInvariant S m0
      { ks1 with st := { ks1.st with items := saved ++ [some o] } } ∧
    (∀ x, (slotIds (saved ++ [some o])).occurs x ≤
      tinyResidualOwned ks1 x)) ∧
    (∀ e, out.1 = .error e →
    TinyMethodErrPost S m0 ks0 e ks1 ∧
    (∀ x, tinyResidualOwned ks1 x = tinyResidualOwned ks x) ∧
    TinyKeyInvariant S m0 ks1 ∧
    (∀ o, o ∈ slotIds saved → o ∉ ks1.st.inv.errRefs))
  have hks0_inv : TinyKeyInvariant S m0 ks0 := by
    have htiny0 : TinyInvariant S m0 { ks.st with items := [] } :=
      hinv.tiny.itemsFrame (items' := [])
        (by simp [tinyItemCapacity])
        (fun x => by
          have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
          rw [hz]
          exact Nat.zero_le _)
        (fun o ho => by
          have hbad : o ∈ slotIds ([] : List (Option ObjId)) := ho
          simp [slotIds] at hbad)
    refine ⟨?_, ?_, ?_⟩
    · simpa [ks0] using htiny0
    · simpa [ks0] using hinv.cache
    · intro x
      have hc := hinv.combined x
      have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
      have hcomb0 : (slotIds ([] : List (Option ObjId))).occurs x +
          ks.kc.ids.occurs x ≤ ks.st.inv.owned.occurs x := by
        rw [hz, Nat.zero_add]
        omega
      simpa [ks0] using hcomb0
  have hspec := hchild ks0 hks0_inv (by simp [ks0]) herr hi hn
  try dsimp only at hspec
  refine ⟨?_, ?_⟩
  · intro o hok
    have hpost : TinyMethodOkPost S m0 ks0 o ks1 := by
      have hok' : (child ks0).1 = .ok o := by simpa [out] using hok
      simpa [out, ks1] using hspec.1 o hok'
    have hpostKeep := hpost
    rcases hpost with ⟨hkey1, hmem1, hdoc1, hcurN1, hcurB1, hitems1,
      hcodes1, herr1, hownedMem1, herrO1, hi1, hle1, hres1⟩
    have hresSaved : ∀ x, (slotIds saved).occurs x ≤ tinyResidualOwned ks x := by
      intro x
      have hbc := hinv.combined x
      rw [hsaved] at hbc
      have hkc := hinv.cache.owned_bound x
      unfold tinyResidualOwned
      omega
    have hslotResidual : ∀ x,
        (slotIds (saved ++ [some o])).occurs x ≤ tinyResidualOwned ks1 x := by
      intro x
      have hs := hresSaved x
      have hres1x := hres1 x
      have hks0Res : tinyResidualOwned ks0 x = tinyResidualOwned ks x := by
        simp [tinyResidualOwned, ks0]
      have hsing := occurs_singleton_rev o x
      have hids : slotIds (saved ++ [some o]) = slotIds saved ++ [o] := by
        rw [slotIds_append]
        rfl
      rw [hids, occurs_append_local, hsing, hres1x, hks0Res]
      omega
    have hcapRest : (saved ++ [some o]).length ≤ tinyItemCapacity := by
      rw [List.length_append]
      simp
      omega
    have hslotOwned : ∀ x, (slotIds (saved ++ [some o])).occurs x ≤
        ks1.st.inv.owned.occurs x := by
      intro x
      have h := hslotResidual x
      unfold tinyResidualOwned at h
      omega
    have herrRefs1 : ks1.st.inv.errRefs = [] := by
      unfold Invocation.errRefs
      rw [herr1]
    have herrRest : ∀ x ∈ slotIds (saved ++ [some o]),
        x ∉ ks1.st.inv.errRefs := by
      intro x hx
      rw [herrRefs1]
      simp
    have htinyRest : TinyInvariant S m0
        { ks1.st with items := saved ++ [some o] } :=
      hkey1.tiny.itemsFrame (items' := saved ++ [some o])
        hcapRest hslotOwned herrRest
    have hkcLe : ∀ x, ks1.kc.ids.occurs x ≤ ks1.st.inv.owned.occurs x := by
      intro x
      have hc := hkey1.combined x
      rw [hitems1] at hc
      have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
      rw [hz, Nat.zero_add] at hc
      exact hc
    have hcombinedRest : ∀ x,
        (slotIds (saved ++ [some o])).occurs x +
          ks1.kc.ids.occurs x ≤ ks1.st.inv.owned.occurs x := by
      intro x
      have hs := hslotResidual x
      unfold tinyResidualOwned at hs
      have hk := hkcLe x
      omega
    have hkeyRest : TinyKeyInvariant S m0
        { ks1 with st := { ks1.st with items := saved ++ [some o] } } := by
      refine ⟨?_, ?_, ?_⟩
      · simpa using htinyRest
      · simpa using hkey1.cache
      · simpa using hcombinedRest
    exact ⟨hpostKeep, hkeyRest, hslotResidual⟩
  · intro e herrOut
    have herrPost : TinyMethodErrPost S m0 ks0 e ks1 := by
      have herrOut' : (child ks0).1 = .error e := by simpa [out] using herrOut
      simpa [out, ks1] using hspec.2 e herrOut'
    have herrPostKeep := herrPost
    rcases herrPost with ⟨hkey1, hmem1, hdoc1, hcurN1, hcurB1, hitems1,
      hcodes1, hres1, herrRefs1, hshape⟩
    have hresEq : ∀ x, tinyResidualOwned ks1 x = tinyResidualOwned ks x := by
      intro x
      have hres1x := hres1 x
      have hks0Res : tinyResidualOwned ks0 x = tinyResidualOwned ks x := by
        simp [tinyResidualOwned, ks0]
      rw [hks0Res] at hres1x
      exact hres1x
    have hmemOwned : ∀ x ∈ slotIds saved, x ∈ ks0.st.inv.owned := by
      intro x hx
      have hpos : 0 < (slotIds saved).occurs x := List.occurs_pos_of_mem hx
      have hb : (slotIds saved).occurs x ≤ ks.st.inv.owned.occurs x := by
        rw [← hsaved]
        exact hinv.tiny.slotBound x
      have hks0Own : ks0.st.inv.owned = ks.st.inv.owned := rfl
      apply mem_of_occurs_pos_local
      rw [hks0Own]
      omega
    have hsavedErr : ∀ x ∈ slotIds saved, x ∉ ks1.st.inv.errRefs := by
      intro x hx
      rw [herrRefs1]
      simp
    exact ⟨herrPostKeep, hresEq, hkey1, hsavedErr⟩

private theorem tinyContainerFallbackErrPost {S : Singletons} {m0 : Mem}
    {base ksE : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ksE)
    (hmem : ksE.st.mem = base.st.mem)
    (hdoc : ksE.st.doc = base.st.doc)
    (hcurN : ksE.st.cur.n = base.st.cur.n)
    (hcurB : ksE.st.cur.bytes = base.st.cur.bytes)
    (hcodes : ksE.st.codes = base.st.codes)
    (hres : ∀ x, tinyResidualOwned ksE x =
      tinyResidualOwned base x + (slotIds ksE.st.items).occurs x)
    (herrNone : ksE.st.inv.err = none) :
    TinyMethodErrPost S m0 base .fallback (tinyContainerErrdefer ksE) := by
  have herrRefsE : ksE.st.inv.errRefs = [] :=
    tinyContainerErrRefs_eq_nil_of_err_none herrNone
  exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
    (ksB := base) (ksE := ksE) (e := .fallback)
    hkey hmem hdoc hcurN hcurB hcodes hres herrRefsE (Or.inl rfl)

private theorem tinyContainerFallbackPost {S : Singletons} {m0 : Mem}
    {base ksE : TinyKeyClientState}
    (hErr : TinyMethodErrPost S m0 base .fallback (tinyContainerErrdefer ksE)) :
    (∀ o : ObjId, (Except.error .fallback : TinyResult ObjId) = .ok o →
      TinyMethodOkPost S m0 base o (tinyContainerErrdefer ksE)) ∧
    (∀ e : TinySourceError,
      (Except.error .fallback : TinyResult ObjId) = .error e →
      TinyMethodErrPost S m0 base e (tinyContainerErrdefer ksE)) := by
  refine ⟨?_, ?_⟩
  · intro o ho
    cases ho
  · intro e he
    have heq : e = .fallback := by
      injection he with h
      exact h.symm
    subst e
    exact hErr

private theorem tinyArrayLoop_contract {S : Singletons} {m0 : Mem} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops)
    (value : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    (hvalue : ∀ m0 : Mem, TinyFullMethodSpec S m0 value)
    (base : TinyKeyClientState)
    (hbound : base.st.cur.n ≤ tinyBoundBytes) :
    ∀ (fuel : Nat) (cur : TinyKeyClientState),
      TinyKeyInvariant S m0 cur →
      cur.st.mem = base.st.mem →
      cur.st.doc = base.st.doc →
      cur.st.cur.n = base.st.cur.n →
      cur.st.cur.bytes = base.st.cur.bytes →
      cur.st.codes = base.st.codes →
      cur.st.inv.err = none →
      base.st.cur.i ≤ cur.st.cur.i →
      cur.st.cur.i ≤ cur.st.cur.n →
      (∀ x, tinyResidualOwned cur x =
        tinyResidualOwned base x + (slotIds cur.st.items).occurs x) →
      2 * cur.st.items.length ≤ cur.st.cur.i - base.st.cur.i →
      cur.st.cur.n - cur.st.cur.i + 1 ≤ fuel →
      ((∀ o : ObjId, (tinyArrayLoop S E ops value fuel cur).1 = .ok o →
          TinyMethodOkPost S m0 base o (tinyArrayLoop S E ops value fuel cur).2) ∧
       (∀ e : TinySourceError,
          (tinyArrayLoop S E ops value fuel cur).1 = .error e →
          TinyMethodErrPost S m0 base e (tinyArrayLoop S E ops value fuel cur).2)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur hkey hmem hdoc hcurN hcurB hcodes herrNone hbasele hile hres
        hcap hfuel
      omega
  | succ fuel ih =>
      intro cur hkey hmem hdoc hcurN hcurB hcodes herrNone hbasele hile hres
        hcap hfuel
      simp only [tinyArrayLoop]
      by_cases hend : cur.st.cur.i ≥ cur.st.cur.n
      · rw [if_pos hend]
        try dsimp only
        refine ⟨?_, ?_⟩
        · intro o ho
          cases ho
        · intro e he
          have heq : e = .fallback := by
            injection he with h
            exact h.symm
          subst e
          have herrRefsE : cur.st.inv.errRefs = [] :=
            tinyContainerErrRefs_eq_nil_of_err_none herrNone
          exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
            (ksB := base) (ksE := cur) (e := .fallback)
            hkey hmem hdoc hcurN hcurB hcodes hres herrRefsE (Or.inl rfl)
      · rw [if_neg hend]
        try dsimp only
        have hi : cur.st.cur.i < cur.st.cur.n := by omega
        have hn : cur.st.cur.n ≤ tinyBoundBytes := by
          rw [hcurN]
          exact hbound
        have hdeltaLe : cur.st.cur.i - base.st.cur.i ≤ tinyBoundBytes := by
          have h1 : cur.st.cur.i ≤ cur.st.cur.n := hile
          have h2 : cur.st.cur.n ≤ tinyBoundBytes := hn
          omega
        have hcapItem : cur.st.items.length < tinyItemCapacity := by
          have hlen : cur.st.items.length ≤ 32 := by
            rw [tinyBoundBytes_eq] at hdeltaLe
            omega
          rw [tinyItemCapacity_eq]
          omega
        have hchild := tinyRecursiveFrame_contract (S := S) (m0 := m0)
          (ks := cur) hkey herrNone hi hn value (hvalue m0)
          (saved := cur.st.items) rfl hcapItem
        try dsimp only at hchild
        cases hval : value (tinyContainerSuspendItems cur) with
        | mk res ksOut =>
            cases res with
            | error ech =>
                try dsimp only
                have hvalFull :
                    value { kc := cur.kc,
                            st := { doc := cur.st.doc, cur := cur.st.cur,
                                    inv := cur.st.inv, mem := cur.st.mem,
                                    items := [], codes := cur.st.codes } } =
                      (Except.error ech, ksOut) := by
                  change value (tinyContainerSuspendItems cur) =
                    (Except.error ech, ksOut)
                  exact hval
                simp only [hvalFull] at hchild
                try dsimp only at hchild
                have houtErr :
                    (value (tinyContainerSuspendItems cur)).1 = .error ech := by
                  rw [hval]
                have hc4e := hchild.2 ech
                  (by simpa [tinyContainerSuspendItems] using houtErr)
                rcases hc4e with ⟨hpostChild, hresChildEq, hkeyChild,
                  hdisjSaved⟩
                rcases hpostChild with ⟨hkeyChild', hmemK0, hdocK0, hcurNK0,
                  hcurBK0, hitemsK0, hcodesK0, hresK0, herrRefsChild,
                  hshapeChild⟩
                have hmemChild : ksOut.st.mem = cur.st.mem := by
                  simpa [tinyContainerSuspendItems] using hmemK0
                have hdocChild : ksOut.st.doc = cur.st.doc := by
                  simpa [tinyContainerSuspendItems] using hdocK0
                have hcurNChild : ksOut.st.cur.n = cur.st.cur.n := by
                  simpa [tinyContainerSuspendItems] using hcurNK0
                have hcurBChild : ksOut.st.cur.bytes = cur.st.cur.bytes := by
                  simpa [tinyContainerSuspendItems] using hcurBK0
                have hcodesChild : ksOut.st.codes = cur.st.codes := by
                  simpa [tinyContainerSuspendItems] using hcodesK0
                have hkeyRest : TinyKeyInvariant S m0
                    (tinyContainerRestore ksOut cur.st.items) :=
                  tinyContainerRestore_invariant (S := S) (m0 := m0)
                    (cur := cur) (ks1 := ksOut) (saved := cur.st.items)
                    hkey rfl hkeyChild hresChildEq hdisjSaved
                have hmemRest : (tinyContainerRestore ksOut cur.st.items).st.mem =
                    base.st.mem := by
                  have h1 : (tinyContainerRestore ksOut cur.st.items).st.mem =
                      ksOut.st.mem := by simp [tinyContainerRestore]
                  rw [h1, hmemChild, hmem]
                have hdocRest : (tinyContainerRestore ksOut cur.st.items).st.doc =
                    base.st.doc := by
                  have h1 : (tinyContainerRestore ksOut cur.st.items).st.doc =
                      ksOut.st.doc := by simp [tinyContainerRestore]
                  rw [h1, hdocChild, hdoc]
                have hcurNRest :
                    (tinyContainerRestore ksOut cur.st.items).st.cur.n =
                      base.st.cur.n := by
                  have h1 : (tinyContainerRestore ksOut cur.st.items).st.cur.n =
                      ksOut.st.cur.n := by simp [tinyContainerRestore]
                  rw [h1, hcurNChild, hcurN]
                have hcurBRest :
                    (tinyContainerRestore ksOut cur.st.items).st.cur.bytes =
                      base.st.cur.bytes := by
                  have h1 : (tinyContainerRestore ksOut cur.st.items).st.cur.bytes =
                      ksOut.st.cur.bytes := by simp [tinyContainerRestore]
                  rw [h1, hcurBChild, hcurB]
                have hcodesRest :
                    (tinyContainerRestore ksOut cur.st.items).st.codes =
                      base.st.codes := by
                  have h1 : (tinyContainerRestore ksOut cur.st.items).st.codes =
                      ksOut.st.codes := by simp [tinyContainerRestore]
                  rw [h1, hcodesChild, hcodes]
                have hresRest : ∀ x, tinyResidualOwned
                    (tinyContainerRestore ksOut cur.st.items) x =
                    tinyResidualOwned base x +
                      (slotIds (tinyContainerRestore ksOut cur.st.items).st.items).occurs x := by
                  intro x
                  have h1 : tinyResidualOwned
                      (tinyContainerRestore ksOut cur.st.items) x =
                      tinyResidualOwned ksOut x := by
                    simp [tinyResidualOwned, tinyContainerRestore]
                  rw [h1, hresChildEq x]
                  simpa [tinyContainerRestore] using hres x
                have herrRefsRest :
                    (tinyContainerRestore ksOut cur.st.items).st.inv.errRefs = [] := by
                  simpa [tinyContainerRestore] using herrRefsChild
                refine ⟨?_, ?_⟩
                · intro oo hoo
                  cases hoo
                · intro e he
                  have heq : e = ech := by
                    injection he with h
                    exact h.symm
                  subst e
                  exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
                    (ksB := base)
                    (ksE := tinyContainerRestore ksOut cur.st.items)
                    (e := ech) hkeyRest hmemRest hdocRest hcurNRest hcurBRest
                    hcodesRest hresRest herrRefsRest hshapeChild
            | ok o =>
                try dsimp only
                have hvalFull :
                    value { kc := cur.kc,
                            st := { doc := cur.st.doc, cur := cur.st.cur,
                                    inv := cur.st.inv, mem := cur.st.mem,
                                    items := [], codes := cur.st.codes } } =
                      (Except.ok o, ksOut) := by
                  change value (tinyContainerSuspendItems cur) =
                    (Except.ok o, ksOut)
                  exact hval
                simp only [hvalFull] at hchild
                try dsimp only at hchild
                have houtOk :
                    (value (tinyContainerSuspendItems cur)).1 = .ok o := by
                  rw [hval]
                have hc4o := hchild.1 o
                  (by simpa [tinyContainerSuspendItems] using houtOk)
                rcases hc4o with ⟨hpostOk, hkeyPushed0, hboundPushed⟩
                rcases hpostOk with ⟨hInvOut, hmemOut0, hdocOut0, hcurNOut0,
                  hcurBOut0, hitemsOut, hcodesOut0, herrOutNone, hownOut,
                  herrRefsOut, hiOut, hileOut, hresOut⟩
                have hmemOut : ksOut.st.mem = cur.st.mem := by
                  simpa [tinyContainerSuspendItems] using hmemOut0
                have hdocOut : ksOut.st.doc = cur.st.doc := by
                  simpa [tinyContainerSuspendItems] using hdocOut0
                have hcurNOut : ksOut.st.cur.n = cur.st.cur.n := by
                  simpa [tinyContainerSuspendItems] using hcurNOut0
                have hcurBOut : ksOut.st.cur.bytes = cur.st.cur.bytes := by
                  simpa [tinyContainerSuspendItems] using hcurBOut0
                have hcodesOut : ksOut.st.codes = cur.st.codes := by
                  simpa [tinyContainerSuspendItems] using hcodesOut0
                have hcurIOut : cur.st.cur.i < ksOut.st.cur.i := by
                  simpa [tinyContainerSuspendItems] using hiOut
                have hcurILeOut : ksOut.st.cur.i ≤ ksOut.st.cur.n := hileOut
                have hkeyPush : TinyKeyInvariant S m0
                    (tinyContainerRestorePush ksOut cur.st.items o) := by
                  simpa [tinyContainerRestorePush] using hkeyPushed0
                have hmemPush :
                    (tinyContainerRestorePush ksOut cur.st.items o).st.mem =
                      cur.st.mem := by
                  have h1 : (tinyContainerRestorePush ksOut cur.st.items o).st.mem =
                      ksOut.st.mem := by simp [tinyContainerRestorePush]
                  rw [h1, hmemOut]
                have hdocPush :
                    (tinyContainerRestorePush ksOut cur.st.items o).st.doc =
                      cur.st.doc := by
                  have h1 : (tinyContainerRestorePush ksOut cur.st.items o).st.doc =
                      ksOut.st.doc := by simp [tinyContainerRestorePush]
                  rw [h1, hdocOut]
                have hcurNPush :
                    (tinyContainerRestorePush ksOut cur.st.items o).st.cur.n =
                      cur.st.cur.n := by
                  have h1 : (tinyContainerRestorePush ksOut cur.st.items o).st.cur.n =
                      ksOut.st.cur.n := by simp [tinyContainerRestorePush]
                  rw [h1, hcurNOut]
                have hcurBPush :
                    (tinyContainerRestorePush ksOut cur.st.items o).st.cur.bytes =
                      cur.st.cur.bytes := by
                  have h1 : (tinyContainerRestorePush ksOut cur.st.items o).st.cur.bytes =
                      ksOut.st.cur.bytes := by simp [tinyContainerRestorePush]
                  rw [h1, hcurBOut]
                have hcodesPush :
                    (tinyContainerRestorePush ksOut cur.st.items o).st.codes =
                      cur.st.codes := by
                  have h1 : (tinyContainerRestorePush ksOut cur.st.items o).st.codes =
                      ksOut.st.codes := by simp [tinyContainerRestorePush]
                  rw [h1, hcodesOut]
                have herrPush :
                    (tinyContainerRestorePush ksOut cur.st.items o).st.inv.err =
                      none := by
                  simpa [tinyContainerRestorePush] using herrOutNone
                have hcurIPush :
                    cur.st.cur.i <
                      (tinyContainerRestorePush ksOut cur.st.items o).st.cur.i := by
                  simpa [tinyContainerRestorePush] using hcurIOut
                have hresPush : ∀ x, tinyResidualOwned
                    (tinyContainerRestorePush ksOut cur.st.items o) x =
                    tinyResidualOwned base x +
                      (slotIds (tinyContainerRestorePush ksOut cur.st.items o).st.items).occurs x := by
                  intro x
                  have hresP : tinyResidualOwned
                      (tinyContainerRestorePush ksOut cur.st.items o) x =
                      tinyResidualOwned ksOut x := by
                    simp [tinyResidualOwned, tinyContainerRestorePush]
                  have hresKs0 : tinyResidualOwned
                      { kc := cur.kc,
                        st := { doc := cur.st.doc, cur := cur.st.cur,
                                inv := cur.st.inv, mem := cur.st.mem,
                                items := [], codes := cur.st.codes } } x =
                      tinyResidualOwned cur x := by
                    simp [tinyResidualOwned]
                  rw [hresP, hresOut x, hresKs0, hres x]
                  have hsid : slotIds
                      (tinyContainerRestorePush ksOut cur.st.items o).st.items =
                      slotIds cur.st.items ++ [o] := by
                    simp [tinyContainerRestorePush, slotIds_append, slotIds]
                  rw [hsid, occurs_append_local, occurs_singleton_rev]
                  omega
                let ksPush := tinyContainerRestorePush ksOut cur.st.items o
                let ksWs := tinyContainerSkipWs ksPush
                have hkeyWs : TinyKeyInvariant S m0 ksWs :=
                  tinyContainerSkipWs_invariant hkeyPush
                have hmemWsBase : ksWs.st.mem = base.st.mem := by
                  have h1 : ksWs.st.mem = ksPush.st.mem := by
                    simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                  rw [h1]
                  exact hmemPush.trans hmem
                have hdocWsBase : ksWs.st.doc = base.st.doc := by
                  have h1 : ksWs.st.doc = ksPush.st.doc := by
                    simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                  rw [h1]
                  exact hdocPush.trans hdoc
                have hcurNWsBase : ksWs.st.cur.n = base.st.cur.n := by
                  have h1 : ksWs.st.cur.n = ksPush.st.cur.n := by
                    simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                  rw [h1]
                  exact hcurNPush.trans hcurN
                have hcurBWsBase : ksWs.st.cur.bytes = base.st.cur.bytes := by
                  have h1 : ksWs.st.cur.bytes = ksPush.st.cur.bytes := by
                    simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                  rw [h1]
                  exact hcurBPush.trans hcurB
                have hcodesWsBase : ksWs.st.codes = base.st.codes := by
                  have h1 : ksWs.st.codes = ksPush.st.codes := by
                    simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                  rw [h1]
                  exact hcodesPush.trans hcodes
                have herrWs : ksWs.st.inv.err = none := by
                  have h1 : ksWs.st.inv = ksPush.st.inv := by
                    simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                  rw [h1]
                  exact herrPush
                have hitemsWs : ksWs.st.items = ksPush.st.items := by
                  simp [ksWs, tinyContainerSkipWs, tinySkipWsStep]
                have hcurIWs : cur.st.cur.i < ksWs.st.cur.i := by
                  have hskip := tinyContainerSkipWs_i_ge ksPush
                  have h1 : ksPush.st.cur.i = ksOut.st.cur.i := by
                    simp [ksPush, tinyContainerRestorePush]
                  have hWsI : ksWs.st.cur.i =
                      (tinyContainerSkipWs ksPush).st.cur.i := rfl
                  rw [h1] at hskip
                  omega
                have hbaseIW : base.st.cur.i < ksWs.st.cur.i := by omega
                have hresWs : ∀ x, tinyResidualOwned ksWs x =
                    tinyResidualOwned base x +
                      (slotIds ksWs.st.items).occurs x := by
                  intro x
                  have hresSkip : tinyResidualOwned ksWs x =
                      tinyResidualOwned ksPush x := by
                    simp [tinyResidualOwned, ksWs, tinyContainerSkipWs,
                      tinySkipWsStep]
                  rw [hresSkip]
                  exact hresPush x
                by_cases hendWs : ksWs.st.cur.i ≥ ksWs.st.cur.n
                · rw [if_pos hendWs]
                  try dsimp only
                  refine ⟨?_, ?_⟩
                  · intro oo hoo
                    cases hoo
                  · intro e he
                    have heq : e = .fallback := by
                      injection he with h
                      exact h.symm
                    subst e
                    have herrRefsE : ksWs.st.inv.errRefs = [] :=
                      tinyContainerErrRefs_eq_nil_of_err_none herrWs
                    exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
                      (ksB := base) (ksE := ksWs) (e := .fallback)
                      hkeyWs hmemWsBase hdocWsBase hcurNWsBase hcurBWsBase
                      hcodesWsBase hresWs herrRefsE (Or.inl rfl)
                · rw [if_neg hendWs]
                  try dsimp only
                  have hiWs : ksWs.st.cur.i < ksWs.st.cur.n := by omega
                  by_cases hclose : tinyContainerByte ksWs = 0x5D
                  · rw [if_pos hclose]
                    try dsimp only
                    let ksClose := tinyContainerAdvance ksWs 1
                    have hkeyClose : TinyKeyInvariant S m0 ksClose := by
                      have hle : ksWs.st.cur.i + 1 ≤ ksWs.st.cur.n := by omega
                      exact tinyContainerAdvance_invariant hkeyWs hle
                    have hmemCloseBase : ksClose.st.mem = base.st.mem := by
                      have h1 : ksClose.st.mem = ksWs.st.mem := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact hmemWsBase
                    have hdocCloseBase : ksClose.st.doc = base.st.doc := by
                      have h1 : ksClose.st.doc = ksWs.st.doc := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact hdocWsBase
                    have hcurNCloseBase : ksClose.st.cur.n = base.st.cur.n := by
                      have h1 : ksClose.st.cur.n = ksWs.st.cur.n := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact hcurNWsBase
                    have hcurBCloseBase : ksClose.st.cur.bytes = base.st.cur.bytes := by
                      have h1 : ksClose.st.cur.bytes = ksWs.st.cur.bytes := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact hcurBWsBase
                    have hcodesCloseBase : ksClose.st.codes = base.st.codes := by
                      have h1 : ksClose.st.codes = ksWs.st.codes := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact hcodesWsBase
                    have herrClose : ksClose.st.inv.err = none := by
                      have h1 : ksClose.st.inv = ksWs.st.inv := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact herrWs
                    have hAitems : ksClose.st.items = ksPush.st.items := by
                      have h1 : ksClose.st.items = ksWs.st.items := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      exact hitemsWs
                    have hresClose : ∀ x, tinyResidualOwned ksClose x =
                        tinyResidualOwned base x +
                          (slotIds ksClose.st.items).occurs x := by
                      intro x
                      have h1 : tinyResidualOwned ksClose x =
                          tinyResidualOwned ksWs x := by
                        simp [tinyResidualOwned, ksClose, tinyContainerAdvance]
                      rw [h1]
                      simpa [ksClose, tinyContainerAdvance] using hresWs x
                    have hbaseIClose : base.st.cur.i < ksClose.st.cur.i := by
                      have h1 : ksClose.st.cur.i = ksWs.st.cur.i + 1 := by
                        simp [ksClose, tinyContainerAdvance]
                      rw [h1]
                      omega
                    cases hnew : ops.newList ksClose ksClose.st.items with
                    | mk r ksL =>
                        cases r with
                        | ok k =>
                            try dsimp only
                            simp only [tinyContainerFinishResult]
                            obtain ⟨hcall, hden⟩ := hspec.newList_ok
                              (m0 := m0) (ks := ksClose) (ks' := ksL)
                              (slots := ksClose.st.items) (k := k)
                              hkeyClose rfl hnew
                            rcases hcall with ⟨hKF, hitemsL, hresCont⟩
                            rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL, hcodesL, hkcL⟩
                            rcases hresCont with ⟨hmsCont, hoccCont⟩
                            let ksFin := tinyContainerClearItems ksL
                            have hkeyFin : TinyKeyInvariant S m0 ksFin :=
                              tinyContainerClearItems_invariant hkeyL
                            have hmemFinBase : ksFin.st.mem = base.st.mem := by
                              simpa [ksFin, tinyContainerClearItems] using
                                (hmemL.trans hmemCloseBase)
                            have hdocFinBase : ksFin.st.doc = base.st.doc := by
                              simpa [ksFin, tinyContainerClearItems] using
                                (hdocL.trans hdocCloseBase)
                            have hcurNFinBase : ksFin.st.cur.n = base.st.cur.n := by
                              have h1 : ksFin.st.cur.n = ksClose.st.cur.n := by
                                refine congrArg TinyCursor.n ?_
                                simpa [ksFin, tinyContainerClearItems] using hcurL
                              rw [h1]
                              exact hcurNCloseBase
                            have hcurBFinBase : ksFin.st.cur.bytes = base.st.cur.bytes := by
                              have h1 : ksFin.st.cur.bytes = ksClose.st.cur.bytes := by
                                refine congrArg TinyCursor.bytes ?_
                                simpa [ksFin, tinyContainerClearItems] using hcurL
                              rw [h1]
                              exact hcurBCloseBase
                            have hcodesFinBase : ksFin.st.codes = base.st.codes := by
                              simpa [ksFin, tinyContainerClearItems] using
                                (hcodesL.trans hcodesCloseBase)
                            have hitemsFin : ksFin.st.items = [] := by
                              simp [ksFin, tinyContainerClearItems]
                            have herrEqL : ksL.st.inv.err = ksClose.st.inv.err :=
                              newListFromRefsDenotes_newRef_err (E := E)
                                (s := ksClose.st.inv) (t := ksL.st.inv)
                                (slots := ksClose.st.items) (d := k) hden
                            have herrFin : ksFin.st.inv.err = none := by
                              have h1 : ksFin.st.inv.err = ksL.st.inv.err := by
                                simp [ksFin, tinyContainerClearItems]
                              rw [h1, herrEqL, herrClose]
                            have hkOcc : 0 < ksL.st.inv.owned.occurs k := by
                              have hk := hoccCont k
                              have hif : (if k = k then (1 : Nat) else 0) = 1 := by
                                simp
                              rw [hk, hif]
                              omega
                            have hkMemL : k ∈ ksL.st.inv.owned :=
                              mem_of_occurs_pos_local hkOcc
                            have hkMemFin : k ∈ ksFin.st.inv.owned := by
                              simpa [ksFin, tinyContainerClearItems] using hkMemL
                            have hiFin : base.st.cur.i < ksFin.st.cur.i := by
                              have hcurFin : ksFin.st.cur = ksClose.st.cur := by
                                simpa [ksFin, tinyContainerClearItems] using hcurL
                              rw [hcurFin]
                              exact hbaseIClose
                            have hresFin : ∀ x, tinyResidualOwned ksFin x =
                                tinyResidualOwned base x +
                                  (if x = k then 1 else 0) := by
                              intro x
                              have hresL : tinyResidualOwned ksFin x =
                                  tinyResidualOwned ksL x := by
                                simp [tinyResidualOwned, ksFin,
                                  tinyContainerClearItems]
                              rw [hresL]
                              have hocc := hoccCont x
                              have hkcEq : ksL.kc = ksClose.kc := hkcL
                              have hresC := hresClose x
                              unfold tinyResidualOwned
                              rw [hocc, hkcEq]
                              exact tinyResidual_container_arith
                                (tinyResidualOwned base x)
                                (ksClose.st.inv.owned.occurs x)
                                (ksClose.kc.ids.occurs x)
                                ((slotIds ksClose.st.items).occurs x)
                                (if x = k then 1 else 0)
                                (hkeyClose.cache.owned_bound x)
                                (by
                                  unfold tinyResidualOwned at hresC
                                  exact hresC)
                            refine ⟨?_, ?_⟩
                            · intro oo hoo
                              have hoEq : oo = k := by
                                injection hoo with h
                                exact h.symm
                              subst oo
                              exact tinyOkPost_assemble hkeyFin hmemFinBase
                                hdocFinBase hcurNFinBase hcurBFinBase hitemsFin
                                hcodesFinBase herrFin hkMemFin hiFin
                                hkeyFin.tiny.posLe hresFin
                            · intro e he
                              cases he
                        | error f =>
                            try dsimp only
                            simp only [tinyContainerFinishResult]
                            obtain ⟨hf, hframeErr, out, err, hpostErr⟩ :=
                              hspec.newList_err (m0 := m0) (ks := ksClose)
                                (ks' := ksL) (slots := ksClose.st.items) (f := f)
                                hkeyClose rfl hnew
                            have hfEq : f = .pyError := hf
                            subst f
                            rcases hframeErr with ⟨hKF, hitemsKEEq⟩
                            rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL,
                              hcodesL, hkcL⟩
                            have hfacts := listNew_postErr_facts hpostErr
                            rcases hfacts with ⟨hrnull, -, -, hownEq, herrRefsNil⟩
                            have hmemKBase : ksL.st.mem = base.st.mem := by
                              simpa using (hmemL.trans hmemCloseBase)
                            have hdocKBase : ksL.st.doc = base.st.doc := by
                              simpa using (hdocL.trans hdocCloseBase)
                            have hcurNKBase : ksL.st.cur.n = base.st.cur.n := by
                              have h1 : ksL.st.cur.n = ksClose.st.cur.n := by
                                rw [← hcurL]
                              rw [h1]
                              exact hcurNCloseBase
                            have hcurBKBase : ksL.st.cur.bytes = base.st.cur.bytes := by
                              have h1 : ksL.st.cur.bytes = ksClose.st.cur.bytes := by
                                rw [← hcurL]
                              rw [h1]
                              exact hcurBCloseBase
                            have hcodesKBase : ksL.st.codes = base.st.codes := by
                              simpa using (hcodesL.trans hcodesCloseBase)
                            have hitemsKClose : ksL.st.items = ksClose.st.items :=
                              hitemsKEEq
                            have hresK : ∀ x, tinyResidualOwned ksL x =
                                tinyResidualOwned base x +
                                  (slotIds ksL.st.items).occurs x := by
                              intro x
                              have hresC := hresClose x
                              have hownX : ksL.st.inv.owned.occurs x =
                                  ksClose.st.inv.owned.occurs x := by
                                rw [hownEq]
                              have hkcX : ksL.kc = ksClose.kc := hkcL
                              unfold tinyResidualOwned
                              rw [hownX, hkcX]
                              rw [hitemsKClose]
                              exact hresC
                            have hshape : (TinySourceError.fail .pyError) =
                                .fallback ∨ ∃ ff : Fail,
                                  TinySourceError.fail .pyError = .fail ff :=
                              Or.inr ⟨.pyError, rfl⟩
                            refine ⟨?_, ?_⟩
                            · intro oo hoo
                              cases hoo
                            · intro e he
                              have heq : e = .fail .pyError := by
                                injection he with h
                                exact h.symm
                              subst e
                              exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
                                (ksB := base) (ksE := ksL)
                                (e := .fail .pyError) hkeyL hmemKBase
                                hdocKBase hcurNKBase hcurBKBase hcodesKBase
                                hresK herrRefsNil hshape
                  · rw [if_neg hclose]
                    try dsimp only
                    by_cases hcomma : tinyContainerByte ksWs ≠ 0x2C
                    · rw [if_pos hcomma]
                      try dsimp only
                      refine ⟨?_, ?_⟩
                      · intro oo hoo
                        cases hoo
                      · intro e he
                        have heq : e = .fallback := by
                          injection he with h
                          exact h.symm
                        subst e
                        have herrRefsE : ksWs.st.inv.errRefs = [] :=
                          tinyContainerErrRefs_eq_nil_of_err_none herrWs
                        exact tinyContainerErrdefer_errPost (S := S) (m0 := m0)
                          (ksB := base) (ksE := ksWs) (e := .fallback)
                          hkeyWs hmemWsBase hdocWsBase hcurNWsBase hcurBWsBase
                          hcodesWsBase hresWs herrRefsE (Or.inl rfl)
                    · rw [if_neg hcomma]
                      try dsimp only
                      have hleAdv : ksWs.st.cur.i + 1 ≤ ksWs.st.cur.n := by omega
                      let ksComma := tinyContainerAdvance ksWs 1
                      let ksNext := tinyContainerSkipWs ksComma
                      have hkeyComma : TinyKeyInvariant S m0 ksComma :=
                        tinyContainerAdvance_invariant hkeyWs hleAdv
                      have hkeyNext : TinyKeyInvariant S m0 ksNext :=
                        tinyContainerSkipWs_invariant hkeyComma
                      have hmemComma : ksComma.st.mem = base.st.mem := by
                        have h1 : ksComma.st.mem = ksWs.st.mem := by
                          simp [ksComma, tinyContainerAdvance]
                        rw [h1]
                        exact hmemWsBase
                      have hdocComma : ksComma.st.doc = base.st.doc := by
                        have h1 : ksComma.st.doc = ksWs.st.doc := by
                          simp [ksComma, tinyContainerAdvance]
                        rw [h1]
                        exact hdocWsBase
                      have hcurNComma : ksComma.st.cur.n = base.st.cur.n := by
                        have h1 : ksComma.st.cur.n = ksWs.st.cur.n := by
                          simp [ksComma, tinyContainerAdvance]
                        rw [h1]
                        exact hcurNWsBase
                      have hcurBComma : ksComma.st.cur.bytes = base.st.cur.bytes := by
                        have h1 : ksComma.st.cur.bytes = ksWs.st.cur.bytes := by
                          simp [ksComma, tinyContainerAdvance]
                        rw [h1]
                        exact hcurBWsBase
                      have hcodesComma : ksComma.st.codes = base.st.codes := by
                        have h1 : ksComma.st.codes = ksWs.st.codes := by
                          simp [ksComma, tinyContainerAdvance]
                        rw [h1]
                        exact hcodesWsBase
                      have herrComma : ksComma.st.inv.err = none := by
                        have h1 : ksComma.st.inv = ksWs.st.inv := by
                          simp [ksComma, tinyContainerAdvance]
                        rw [h1]
                        exact herrWs
                      have hresComma : ∀ x, tinyResidualOwned ksComma x =
                          tinyResidualOwned base x +
                            (slotIds ksComma.st.items).occurs x := by
                        intro x
                        have h1 : tinyResidualOwned ksComma x =
                            tinyResidualOwned ksWs x := by
                          simp [tinyResidualOwned, ksComma, tinyContainerAdvance]
                        rw [h1]
                        simpa [ksComma, tinyContainerAdvance] using hresWs x
                      have hmemNext : ksNext.st.mem = base.st.mem := by
                        have h1 : ksNext.st.mem = ksComma.st.mem := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hmemComma
                      have hdocNext : ksNext.st.doc = base.st.doc := by
                        have h1 : ksNext.st.doc = ksComma.st.doc := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hdocComma
                      have hcurNNext : ksNext.st.cur.n = base.st.cur.n := by
                        have h1 : ksNext.st.cur.n = ksComma.st.cur.n := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hcurNComma
                      have hcurBNext : ksNext.st.cur.bytes = base.st.cur.bytes := by
                        have h1 : ksNext.st.cur.bytes = ksComma.st.cur.bytes := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hcurBComma
                      have hcodesNext : ksNext.st.codes = base.st.codes := by
                        have h1 : ksNext.st.codes = ksComma.st.codes := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hcodesComma
                      have herrNext : ksNext.st.inv.err = none := by
                        have h1 : ksNext.st.inv = ksComma.st.inv := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact herrComma
                      have hresNext : ∀ x, tinyResidualOwned ksNext x =
                          tinyResidualOwned base x +
                            (slotIds ksNext.st.items).occurs x := by
                        intro x
                        have h1 : tinyResidualOwned ksNext x =
                            tinyResidualOwned ksComma x := by
                          simp [tinyResidualOwned, ksNext, tinyContainerSkipWs,
                            tinySkipWsStep]
                        rw [h1]
                        simpa [ksNext, tinyContainerSkipWs, tinySkipWsStep,
                          ksComma, tinyContainerAdvance] using hresComma x
                      have hbaseINext : base.st.cur.i ≤ ksNext.st.cur.i := by
                        have hgeComma : ksWs.st.cur.i ≤ ksComma.st.cur.i := by
                          have h1 : ksComma.st.cur.i = ksWs.st.cur.i + 1 := by
                            simp [ksComma, tinyContainerAdvance]
                          rw [h1]
                          omega
                        have hgeNext : ksComma.st.cur.i ≤ ksNext.st.cur.i :=
                          tinyContainerSkipWs_i_ge ksComma
                        omega
                      have hileNext : ksNext.st.cur.i ≤ ksNext.st.cur.n := by
                        have hleComma : ksComma.st.cur.i ≤ ksComma.st.cur.n := by
                          have h1 : ksComma.st.cur.i = ksWs.st.cur.i + 1 := by
                            simp [ksComma, tinyContainerAdvance]
                          have h2 : ksComma.st.cur.n = ksWs.st.cur.n := by
                            simp [ksComma, tinyContainerAdvance]
                          rw [h1, h2]
                          omega
                        have hleSkip := tinyContainerSkipWs_i_le ksComma hleComma
                        have h2 : ksComma.st.cur.n = ksNext.st.cur.n := by
                          simp [ksNext, tinyContainerSkipWs, tinySkipWsStep]
                        have hWsNext : ksNext.st.cur.i =
                            (tinyContainerSkipWs ksComma).st.cur.i := rfl
                        omega
                      have hcapNext : 2 * ksNext.st.items.length ≤
                          ksNext.st.cur.i - base.st.cur.i := by
                        have hitemsLen : ksNext.st.items.length =
                            cur.st.items.length + 1 := by
                          have heqItems : ksNext.st.items =
                              cur.st.items ++ [some o] := by
                            simp [ksNext, ksComma, ksWs, ksPush,
                              tinyContainerSkipWs, tinyContainerAdvance,
                              tinySkipWsStep, tinyContainerRestorePush]
                          rw [heqItems]
                          simp
                        have hnextIge : cur.st.cur.i + 2 ≤ ksNext.st.cur.i := by
                          have hwsI : cur.st.cur.i + 1 ≤ ksWs.st.cur.i := by
                            have h1 : cur.st.cur.i < ksOut.st.cur.i := hcurIOut
                            have hskip := tinyContainerSkipWs_i_ge
                              (tinyContainerRestorePush ksOut cur.st.items o)
                            have h2 : (tinyContainerRestorePush ksOut cur.st.items o).st.cur.i =
                                ksOut.st.cur.i := by
                              simp [tinyContainerRestorePush]
                            have hWsI : ksWs.st.cur.i =
                                (tinyContainerSkipWs
                                  (tinyContainerRestorePush ksOut cur.st.items o)).st.cur.i := rfl
                            omega
                          have hcommaI : ksComma.st.cur.i = ksWs.st.cur.i + 1 := by
                            simp [ksComma, tinyContainerAdvance]
                          have hskip2 := tinyContainerSkipWs_i_ge ksComma
                          have hWsNext : ksNext.st.cur.i =
                              (tinyContainerSkipWs ksComma).st.cur.i := rfl
                          omega
                        rw [hitemsLen]
                        omega
                      have hfus : ksNext.st.cur.n - ksNext.st.cur.i + 1 ≤ fuel := by
                        have h1 : ksNext.st.cur.n = ksWs.st.cur.n := by
                          simp [ksNext, ksComma, tinyContainerSkipWs,
                            tinyContainerAdvance, tinySkipWsStep]
                        have h2 : ksWs.st.cur.i + 1 ≤ ksNext.st.cur.i := by
                          have hskip := tinyContainerSkipWs_i_ge
                            (tinyContainerAdvance ksWs 1)
                          have h1' : (tinyContainerAdvance ksWs 1).st.cur.i =
                              ksWs.st.cur.i + 1 := by
                            simp [tinyContainerAdvance]
                          have hWsNext : ksNext.st.cur.i =
                              (tinyContainerSkipWs
                                (tinyContainerAdvance ksWs 1)).st.cur.i := rfl
                          rw [h1'] at hskip
                          rw [← hWsNext] at hskip
                          exact hskip
                        omega
                      exact ih ksNext hkeyNext hmemNext hdocNext hcurNNext
                        hcurBNext hcodesNext herrNext hbaseINext hileNext
                        hresNext hcapNext hfus

/-- Complete `Tiny.array` source method contract. -/
theorem tinyArrayStep_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    (value : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    (hvalue : ∀ m0 : Mem, TinyFullMethodSpec S m0 value)
    (m0 : Mem) :
    TinyFullMethodSpec S m0 (tinyArrayStep S E ops value) := by
  intro ks hinv hitems herr hi hn
  unfold tinyArrayStep
  try dsimp only
  let ksOpen := tinyContainerAdvance ks 1
  let ksWs := tinyContainerSkipWs ksOpen
  have hkeyOpen : TinyKeyInvariant S m0 ksOpen := by
    refine tinyContainerAdvance_invariant (k := 1) hinv ?_
    omega
  have hkeyWs : TinyKeyInvariant S m0 ksWs :=
    tinyContainerSkipWs_invariant hkeyOpen
  obtain ⟨hOmem, hOdoc, hOn, hOb, hOi, hOitems, hOcodes, hOinv,
    hOkc⟩ := tinyContainerAdvance_frame ks 1
  obtain ⟨hWmem, hWdoc, hWn, hWb, hWi, hWitemsEq, hWcodes, hWinv,
    hWkc⟩ := tinyContainerSkipWs_frame ksOpen
  have hWmemBase : ksWs.st.mem = ks.st.mem := hWmem.trans hOmem
  have hWdocBase : ksWs.st.doc = ks.st.doc := hWdoc.trans hOdoc
  have hWcurNBase : ksWs.st.cur.n = ks.st.cur.n := hWn.trans hOn
  have hWcurBBase : ksWs.st.cur.bytes = ks.st.cur.bytes := hWb.trans hOb
  have hWcodesBase : ksWs.st.codes = ks.st.codes := hWcodes.trans hOcodes
  have hWErr : ksWs.st.inv.err = none := by
    have h1 : ksWs.st.inv = ksOpen.st.inv := hWinv
    have h2 : ksOpen.st.inv = ks.st.inv := hOinv
    rw [h1, h2]
    exact herr
  have hWitemsNil : ksWs.st.items = [] := by
    rw [hWitemsEq, hOitems, hitems]
  have hbaseleWs : ks.st.cur.i ≤ ksWs.st.cur.i := by
    have hskip := tinyContainerSkipWs_i_ge ksOpen
    have hOi' : ksOpen.st.cur.i = ks.st.cur.i + 1 := hOi
    have hWsI : ksWs.st.cur.i = (tinyContainerSkipWs ksOpen).st.cur.i := rfl
    omega
  have hresEqWs : ∀ x, tinyResidualOwned ksWs x = tinyResidualOwned ks x := by
    intro x
    unfold tinyResidualOwned
    rw [hWinv, hOinv, hWkc, hOkc]
  have hresWs : ∀ x, tinyResidualOwned ksWs x =
      tinyResidualOwned ks x + (slotIds ksWs.st.items).occurs x := by
    intro x
    rw [hresEqWs x, hWitemsNil]
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    rw [hz, Nat.add_zero]
  have hcapWs : 2 * ksWs.st.items.length ≤ ksWs.st.cur.i - ks.st.cur.i := by
    rw [hWitemsNil]
    simp
  have hfuelWs : ksWs.st.cur.n - ksWs.st.cur.i + 1 ≤ ksWs.st.cur.n + 1 := by
    have hpos := hkeyWs.tiny.posLe
    omega
  by_cases hempty : ksWs.st.cur.i < ksWs.st.cur.n ∧
      tinyContainerByte ksWs = 0x5D
  · rw [if_pos hempty]
    try dsimp only
    let ksClose := tinyContainerAdvance ksWs 1
    have hleClose : ksWs.st.cur.i + 1 ≤ ksWs.st.cur.n := by omega
    have hkeyClose : TinyKeyInvariant S m0 ksClose :=
      tinyContainerAdvance_invariant (k := 1) hkeyWs hleClose
    obtain ⟨hCmem, hCdoc, hCn, hCb, hCi, hCitems, hCcodes, hCinv,
      hCkc⟩ := tinyContainerAdvance_frame ksWs 1
    have hmemCloseBase : ksClose.st.mem = ks.st.mem :=
      hCmem.trans hWmemBase
    have hdocCloseBase : ksClose.st.doc = ks.st.doc :=
      hCdoc.trans hWdocBase
    have hcurNCloseBase : ksClose.st.cur.n = ks.st.cur.n :=
      hCn.trans hWcurNBase
    have hcurBCloseBase : ksClose.st.cur.bytes = ks.st.cur.bytes :=
      hCb.trans hWcurBBase
    have hcodesCloseBase : ksClose.st.codes = ks.st.codes :=
      hCcodes.trans hWcodesBase
    have herrClose : ksClose.st.inv.err = none := by
      have h1 : ksClose.st.inv = ksWs.st.inv := hCinv
      rw [h1]
      exact hWErr
    have hitemsClose : ksClose.st.items = [] := by
      rw [hCitems, hWitemsNil]
    have hresClose : ∀ x, tinyResidualOwned ksClose x =
        tinyResidualOwned ks x + (slotIds ksClose.st.items).occurs x := by
      intro x
      have h1 : tinyResidualOwned ksClose x = tinyResidualOwned ksWs x := by
        unfold tinyResidualOwned
        rw [hCinv, hCkc]
      rw [h1, hresWs x, hitemsClose, hWitemsNil]
    have hbaseIClose : ks.st.cur.i < ksClose.st.cur.i := by
      have hskip := tinyContainerSkipWs_i_ge ksOpen
      have hOi' : ksOpen.st.cur.i = ks.st.cur.i + 1 := hOi
      have hCi' : ksClose.st.cur.i = ksWs.st.cur.i + 1 := hCi
      omega
    cases hnew : ops.newList ksClose [] with
    | mk r ksL =>
        cases r with
        | ok k =>
            try dsimp only
            simp only [tinyContainerEmptyResult]
            obtain ⟨hcall, hden⟩ := hspec.newList_ok
              (m0 := m0) (ks := ksClose) (ks' := ksL)
              (slots := []) (k := k) hkeyClose hitemsClose.symm hnew
            rcases hcall with ⟨hKF, hitemsL, hresCont⟩
            rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL, hcodesL, hkcL⟩
            rcases hresCont with ⟨hmsCont, hoccCont⟩
            let ksFin := tinyContainerClearItems ksL
            have hkeyFin : TinyKeyInvariant S m0 ksFin :=
              tinyContainerClearItems_invariant hkeyL
            have hmemFinBase : ksFin.st.mem = ks.st.mem := by
              simpa [ksFin, tinyContainerClearItems] using
                (hmemL.trans hmemCloseBase)
            have hdocFinBase : ksFin.st.doc = ks.st.doc := by
              simpa [ksFin, tinyContainerClearItems] using
                (hdocL.trans hdocCloseBase)
            have hcurNFinBase : ksFin.st.cur.n = ks.st.cur.n := by
              have h1 : ksFin.st.cur.n = ksClose.st.cur.n := by
                refine congrArg TinyCursor.n ?_
                simpa [ksFin, tinyContainerClearItems] using hcurL
              rw [h1]
              exact hcurNCloseBase
            have hcurBFinBase : ksFin.st.cur.bytes = ks.st.cur.bytes := by
              have h1 : ksFin.st.cur.bytes = ksClose.st.cur.bytes := by
                refine congrArg TinyCursor.bytes ?_
                simpa [ksFin, tinyContainerClearItems] using hcurL
              rw [h1]
              exact hcurBCloseBase
            have hcodesFinBase : ksFin.st.codes = ks.st.codes := by
              simpa [ksFin, tinyContainerClearItems] using
                (hcodesL.trans hcodesCloseBase)
            have hitemsFin : ksFin.st.items = [] := by
              simp [ksFin, tinyContainerClearItems]
            have herrEqL : ksL.st.inv.err = ksClose.st.inv.err :=
              newListFromRefsDenotes_newRef_err (E := E)
                (s := ksClose.st.inv) (t := ksL.st.inv)
                (slots := []) (d := k) hden
            have herrFin : ksFin.st.inv.err = none := by
              have h1 : ksFin.st.inv.err = ksL.st.inv.err := by
                simp [ksFin, tinyContainerClearItems]
              rw [h1, herrEqL, herrClose]
            have hslot0 : ∀ x, (slotIds ([] : List (Option ObjId))).occurs x = 0 :=
              fun x => rfl
            have hkOcc : 0 < ksL.st.inv.owned.occurs k := by
              have hk := hoccCont k
              rw [hslot0 k] at hk
              have hif : (if k = k then (1 : Nat) else 0) = 1 := by simp
              rw [hif] at hk
              simp only [Nat.sub_zero] at hk
              rw [hk]
              exact Nat.succ_pos _
            have hkMemL : k ∈ ksL.st.inv.owned :=
              mem_of_occurs_pos_local hkOcc
            have hkMemFin : k ∈ ksFin.st.inv.owned := by
              simpa [ksFin, tinyContainerClearItems] using hkMemL
            have hiFin : ks.st.cur.i < ksFin.st.cur.i := by
              have hcurFin : ksFin.st.cur = ksClose.st.cur := by
                simpa [ksFin, tinyContainerClearItems] using hcurL
              rw [hcurFin]
              exact hbaseIClose
            have hresFin : ∀ x, tinyResidualOwned ksFin x =
                tinyResidualOwned ks x + (if x = k then 1 else 0) := by
              intro x
              have hresL : tinyResidualOwned ksFin x =
                  tinyResidualOwned ksL x := by
                simp [tinyResidualOwned, ksFin, tinyContainerClearItems]
              rw [hresL]
              have hrc : ksClose.st.inv.owned.occurs x -
                  ksClose.kc.ids.occurs x =
                  tinyResidualOwned ks x + 0 := by
                have h := hresClose x
                unfold tinyResidualOwned at h
                have h0 : (slotIds ksClose.st.items).occurs x = 0 := by
                  rw [hitemsClose]
                  rfl
                rw [h0, Nat.add_zero] at h
                exact h
              have harith := tinyResidual_container_arith
                (tinyResidualOwned ks x)
                (ksClose.st.inv.owned.occurs x)
                (ksClose.kc.ids.occurs x) 0
                (if x = k then 1 else 0)
                (hkeyClose.cache.owned_bound x) hrc
              change (ksL.st.inv.owned.occurs x - ksL.kc.ids.occurs x) =
                tinyResidualOwned ks x + (if x = k then 1 else 0)
              rw [hoccCont x, hslot0 x, hkcL]
              exact harith
            refine ⟨?_, ?_⟩
            · intro oo hoo
              have hoEq : oo = k := by
                injection hoo with h
                exact h.symm
              subst oo
              exact tinyOkPost_assemble hkeyFin hmemFinBase hdocFinBase
                hcurNFinBase hcurBFinBase hitemsFin hcodesFinBase herrFin
                hkMemFin hiFin hkeyFin.tiny.posLe hresFin
            · intro e he
              cases he
        | error f =>
            try dsimp only
            simp only [tinyContainerEmptyResult]
            obtain ⟨hf, hframeErr, out, err, hpostErr⟩ :=
              hspec.newList_err (m0 := m0) (ks := ksClose)
                (ks' := ksL) (slots := []) (f := f)
                hkeyClose hitemsClose.symm hnew
            rcases hframeErr with ⟨hKF, hitemsKEEq⟩
            rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL, hcodesL, hkcL⟩
            have hfacts := listNew_postErr_facts hpostErr
            rcases hfacts with ⟨hrnull, -, -, hownEq, herrRefsNil⟩
            have hmemKBase : ksL.st.mem = ks.st.mem :=
              (hmemL.trans hmemCloseBase)
            have hdocKBase : ksL.st.doc = ks.st.doc :=
              (hdocL.trans hdocCloseBase)
            have hcurNKBase : ksL.st.cur.n = ks.st.cur.n := by
              have h1 : ksL.st.cur.n = ksClose.st.cur.n := by
                rw [← hcurL]
              rw [h1]
              exact hcurNCloseBase
            have hcurBKBase : ksL.st.cur.bytes = ks.st.cur.bytes := by
              have h1 : ksL.st.cur.bytes = ksClose.st.cur.bytes := by
                rw [← hcurL]
              rw [h1]
              exact hcurBCloseBase
            have hcodesKBase : ksL.st.codes = ks.st.codes :=
              hcodesL.trans hcodesCloseBase
            have hitemsK : ksL.st.items = [] := by
              rw [hitemsKEEq, hitemsClose]
            have hresK : ∀ x, tinyResidualOwned ksL x =
                tinyResidualOwned ks x := by
              intro x
              have hresC := hresClose x
              unfold tinyResidualOwned at hresC ⊢
              have hownX : ksL.st.inv.owned.occurs x =
                  ksClose.st.inv.owned.occurs x := by
                rw [hownEq]
              have h0 : (slotIds ksClose.st.items).occurs x = 0 := by
                rw [hitemsClose]
                rfl
              rw [hownX, hkcL]
              rw [h0, Nat.add_zero] at hresC
              exact hresC
            refine ⟨?_, ?_⟩
            · intro oo hoo
              cases hoo
            · intro e he
              have heq : e = .fail f := by
                injection he with h
                exact h.symm
              subst e
              exact tinyErrPost_assemble hkeyL hmemKBase hdocKBase
                hcurNKBase hcurBKBase hitemsK hcodesKBase hresK
                herrRefsNil (Or.inr ⟨f, rfl⟩)
  · rw [if_neg hempty]
    try dsimp only
    have hloop := tinyArrayLoop_contract (S := S) (m0 := m0) (E := E)
      (ops := ops) hspec value hvalue ks hn
    exact hloop (ksWs.st.cur.n + 1) ksWs hkeyWs hWmemBase hWdocBase
      hWcurNBase hWcurBBase hWcodesBase hWErr hbaseleWs hkeyWs.tiny.posLe
      hresWs hcapWs hfuelWs

private theorem tinyObjectLoop_contract {S : Singletons} {m0 : Mem} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops)
    (value stringKey : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    (hvalue : ∀ m0 : Mem, TinyFullMethodSpec S m0 value)
    (hstring : ∀ m0 : Mem, TinyFullMethodSpec S m0 stringKey)
    (base : TinyKeyClientState)
    (hbound : base.st.cur.n ≤ tinyBoundBytes) :
    ∀ (fuel : Nat) (cur : TinyKeyClientState),
      TinyKeyInvariant S m0 cur →
      cur.st.mem = base.st.mem →
      cur.st.doc = base.st.doc →
      cur.st.cur.n = base.st.cur.n →
      cur.st.cur.bytes = base.st.cur.bytes →
      cur.st.codes = base.st.codes →
      cur.st.inv.err = none →
      base.st.cur.i ≤ cur.st.cur.i →
      cur.st.cur.i ≤ cur.st.cur.n →
      (∀ x, tinyResidualOwned cur x =
        tinyResidualOwned base x + (slotIds cur.st.items).occurs x) →
      (∃ m, cur.st.items.length = 2 * m) →
      2 * cur.st.items.length ≤ cur.st.cur.i - base.st.cur.i →
      cur.st.cur.n - cur.st.cur.i + 1 ≤ fuel →
      ((∀ o : ObjId, (tinyObjectLoop S E ops value stringKey fuel cur).1 = .ok o →
          TinyMethodOkPost S m0 base o
            (tinyObjectLoop S E ops value stringKey fuel cur).2) ∧
       (∀ e : TinySourceError,
          (tinyObjectLoop S E ops value stringKey fuel cur).1 = .error e →
          TinyMethodErrPost S m0 base e
            (tinyObjectLoop S E ops value stringKey fuel cur).2)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur hkey hmem hdoc hcurN hcurB hcodes herrNone hbasele hile hres
        heven hcap hfuel
      omega
  | succ fuel ih =>
      intro cur hkey hmem hdoc hcurN hcurB hcodes herrNone hbasele hile hres
        heven hcap hfuel
      simp only [tinyObjectLoop]
      by_cases hend : cur.st.cur.i ≥ cur.st.cur.n
      · rw [if_pos hend]
        try dsimp only
        exact tinyContainerFallbackPost
          (tinyContainerFallbackErrPost (S := S) (m0 := m0)
            (base := base) (ksE := cur) hkey hmem hdoc hcurN hcurB hcodes
            hres herrNone)
      · rw [if_neg hend]
        try dsimp only
        have hi : cur.st.cur.i < cur.st.cur.n := by omega
        have hn : cur.st.cur.n ≤ tinyBoundBytes := by
          rw [hcurN]
          exact hbound
        have hdeltaLe : cur.st.cur.i - base.st.cur.i ≤ tinyBoundBytes := by
          have h1 : cur.st.cur.i ≤ cur.st.cur.n := hile
          have h2 : cur.st.cur.n ≤ tinyBoundBytes := hn
          omega
        have hcapItem : cur.st.items.length < tinyItemCapacity := by
          have hlen : cur.st.items.length ≤ 32 := by
            rw [tinyBoundBytes_eq] at hdeltaLe
            omega
          rw [tinyItemCapacity_eq]
          omega
        by_cases hquoteBad : tinyContainerByte cur ≠ 0x22
        · rw [if_pos hquoteBad]
          try dsimp only
          exact tinyContainerFallbackPost
            (tinyContainerFallbackErrPost (S := S) (m0 := m0)
              (base := base) (ksE := cur) hkey hmem hdoc hcurN hcurB hcodes
              hres herrNone)
        · rw [if_neg hquoteBad]
          try dsimp only
          have hchildKey := tinyRecursiveFrame_contract (S := S) (m0 := m0)
            (ks := cur) hkey herrNone hi hn stringKey (hstring m0)
            (saved := cur.st.items) rfl hcapItem
          try dsimp only at hchildKey
          cases hkv : stringKey (tinyContainerSuspendItems cur) with
          | mk resKey ksKeyOut =>
              cases resKey with
              | error eKey =>
                  try dsimp only
                  have hkvFull :
                      stringKey { kc := cur.kc,
                                  st := { doc := cur.st.doc, cur := cur.st.cur,
                                          inv := cur.st.inv, mem := cur.st.mem,
                                          items := [], codes := cur.st.codes } } =
                        (Except.error eKey, ksKeyOut) := by
                    change stringKey (tinyContainerSuspendItems cur) =
                      (Except.error eKey, ksKeyOut)
                    exact hkv
                  simp only [hkvFull] at hchildKey
                  try dsimp only at hchildKey
                  have houtErr :
                      (stringKey (tinyContainerSuspendItems cur)).1 =
                        .error eKey := by
                    rw [hkv]
                  have hc4e := hchildKey.2 eKey
                    (by simpa [tinyContainerSuspendItems] using houtErr)
                  rcases hc4e with ⟨hpostChild, hresChildEq, hkeyChild,
                    hdisjSaved⟩
                  rcases hpostChild with ⟨hkeyChild', hmemK0, hdocK0,
                    hcurNK0, hcurBK0, hitemsK0, hcodesK0, hresK0,
                    herrRefsChild, hshapeChild⟩
                  have hmemOut : ksKeyOut.st.mem = cur.st.mem := by
                    simpa [tinyContainerSuspendItems] using hmemK0
                  have hdocOut : ksKeyOut.st.doc = cur.st.doc := by
                    simpa [tinyContainerSuspendItems] using hdocK0
                  have hcurNOut : ksKeyOut.st.cur.n = cur.st.cur.n := by
                    simpa [tinyContainerSuspendItems] using hcurNK0
                  have hcurBOut : ksKeyOut.st.cur.bytes = cur.st.cur.bytes := by
                    simpa [tinyContainerSuspendItems] using hcurBK0
                  have hcodesOut : ksKeyOut.st.codes = cur.st.codes := by
                    simpa [tinyContainerSuspendItems] using hcodesK0
                  refine ⟨?_, ?_⟩
                  · intro oo hoo
                    cases hoo
                  · intro e he
                    have heq : e = eKey := by
                      injection he with h
                      exact h.symm
                    subst e
                    exact tinyContainerChildErrRestorePost (S := S) (m0 := m0)
                      (base := base) (cur := cur) (ksOut := ksKeyOut)
                      (saved := cur.st.items) (e := eKey)
                      hkey rfl hkeyChild hresChildEq hdisjSaved herrRefsChild
                      hmemOut hdocOut hcurNOut hcurBOut hcodesOut
                      hmem hdoc hcurN hcurB hcodes hres hshapeChild
              | ok keyObj =>
                  try dsimp only
                  have hkvFull :
                      stringKey { kc := cur.kc,
                                  st := { doc := cur.st.doc, cur := cur.st.cur,
                                          inv := cur.st.inv, mem := cur.st.mem,
                                          items := [], codes := cur.st.codes } } =
                        (Except.ok keyObj, ksKeyOut) := by
                    change stringKey (tinyContainerSuspendItems cur) =
                      (Except.ok keyObj, ksKeyOut)
                    exact hkv
                  simp only [hkvFull] at hchildKey
                  try dsimp only at hchildKey
                  have houtOk :
                      (stringKey (tinyContainerSuspendItems cur)).1 =
                        .ok keyObj := by
                    rw [hkv]
                  have hc4o := hchildKey.1 keyObj
                    (by simpa [tinyContainerSuspendItems] using houtOk)
                  rcases hc4o with ⟨hpostKey, hkeyPushed0, hboundKeyPushed⟩
                  rcases hpostKey with ⟨hInvKeyOut, hmemKeyOut0, hdocKeyOut0,
                    hcurNKeyOut0, hcurBKeyOut0, hitemsKeyOut,
                    hcodesKeyOut0, herrKeyOutNone, hownKeyOut,
                    herrRefsKeyOut, hiKeyOut, hileKeyOut, hresKeyOut⟩
                  have hmemKeyOut : ksKeyOut.st.mem = cur.st.mem := by
                    simpa [tinyContainerSuspendItems] using hmemKeyOut0
                  have hdocKeyOut : ksKeyOut.st.doc = cur.st.doc := by
                    simpa [tinyContainerSuspendItems] using hdocKeyOut0
                  have hcurNKeyOut : ksKeyOut.st.cur.n = cur.st.cur.n := by
                    simpa [tinyContainerSuspendItems] using hcurNKeyOut0
                  have hcurBKeyOut : ksKeyOut.st.cur.bytes = cur.st.cur.bytes := by
                    simpa [tinyContainerSuspendItems] using hcurBKeyOut0
                  have hcodesKeyOut : ksKeyOut.st.codes = cur.st.codes := by
                    simpa [tinyContainerSuspendItems] using hcodesKeyOut0
                  have hcurIKeyOut : cur.st.cur.i < ksKeyOut.st.cur.i := by
                    simpa [tinyContainerSuspendItems] using hiKeyOut
                  have hkeyKey : TinyKeyInvariant S m0
                      (tinyContainerRestorePush ksKeyOut cur.st.items keyObj) := by
                    simpa [tinyContainerRestorePush] using hkeyPushed0
                  let ksKey :=
                    tinyContainerRestorePush ksKeyOut cur.st.items keyObj
                  have hmemKey : ksKey.st.mem = cur.st.mem := by
                    have h1 : ksKey.st.mem = ksKeyOut.st.mem := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1, hmemKeyOut]
                  have hdocKey : ksKey.st.doc = cur.st.doc := by
                    have h1 : ksKey.st.doc = ksKeyOut.st.doc := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1, hdocKeyOut]
                  have hcurNKey : ksKey.st.cur.n = cur.st.cur.n := by
                    have h1 : ksKey.st.cur.n = ksKeyOut.st.cur.n := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1, hcurNKeyOut]
                  have hcurBKey : ksKey.st.cur.bytes = cur.st.cur.bytes := by
                    have h1 : ksKey.st.cur.bytes = ksKeyOut.st.cur.bytes := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1, hcurBKeyOut]
                  have hcodesKey : ksKey.st.codes = cur.st.codes := by
                    have h1 : ksKey.st.codes = ksKeyOut.st.codes := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1, hcodesKeyOut]
                  have herrKey : ksKey.st.inv.err = none := by
                    simpa [ksKey, tinyContainerRestorePush] using herrKeyOutNone
                  have hcurIKey : cur.st.cur.i < ksKey.st.cur.i := by
                    have h1 : ksKey.st.cur.i = ksKeyOut.st.cur.i := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1]
                    exact hcurIKeyOut
                  have hresKey : ∀ x, tinyResidualOwned ksKey x =
                      tinyResidualOwned base x +
                        (slotIds ksKey.st.items).occurs x := by
                    intro x
                    have hresP : tinyResidualOwned ksKey x =
                        tinyResidualOwned ksKeyOut x := by
                      simp [tinyResidualOwned, ksKey, tinyContainerRestorePush]
                    have hresKs0 : tinyResidualOwned
                        { kc := cur.kc,
                          st := { doc := cur.st.doc, cur := cur.st.cur,
                                  inv := cur.st.inv, mem := cur.st.mem,
                                  items := [], codes := cur.st.codes } } x =
                        tinyResidualOwned cur x := by
                      simp [tinyResidualOwned]
                    rw [hresP, hresKeyOut x, hresKs0, hres x]
                    have hsid : slotIds ksKey.st.items =
                        slotIds cur.st.items ++ [keyObj] := by
                      simp [ksKey, tinyContainerRestorePush, slotIds_append,
                        slotIds]
                    rw [hsid, occurs_append_local, occurs_singleton_rev]
                    omega
                  have hitemsKeyLen : ksKey.st.items.length =
                      cur.st.items.length + 1 := by
                    have h1 : ksKey.st.items = cur.st.items ++ [some keyObj] := by
                      simp [ksKey, tinyContainerRestorePush]
                    rw [h1]
                    simp
                  let ksColonWs := tinyContainerSkipWs ksKey
                  have hkeyColonWs : TinyKeyInvariant S m0 ksColonWs :=
                    tinyContainerSkipWs_invariant hkeyKey
                  have hmemColonWs : ksColonWs.st.mem = base.st.mem := by
                    have h1 : ksColonWs.st.mem = ksKey.st.mem := by
                      simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep]
                    rw [h1, hmemKey, hmem]
                  have hdocColonWs : ksColonWs.st.doc = base.st.doc := by
                    have h1 : ksColonWs.st.doc = ksKey.st.doc := by
                      simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep]
                    rw [h1, hdocKey, hdoc]
                  have hcurNColonWs : ksColonWs.st.cur.n = base.st.cur.n := by
                    have h1 : ksColonWs.st.cur.n = ksKey.st.cur.n := by
                      simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep]
                    rw [h1, hcurNKey, hcurN]
                  have hcurBColonWs : ksColonWs.st.cur.bytes =
                      base.st.cur.bytes := by
                    have h1 : ksColonWs.st.cur.bytes = ksKey.st.cur.bytes := by
                      simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep]
                    rw [h1, hcurBKey, hcurB]
                  have hcodesColonWs : ksColonWs.st.codes = base.st.codes := by
                    have h1 : ksColonWs.st.codes = ksKey.st.codes := by
                      simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep]
                    rw [h1, hcodesKey, hcodes]
                  have herrColonWs : ksColonWs.st.inv.err = none := by
                    have h1 : ksColonWs.st.inv = ksKey.st.inv := by
                      simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep]
                    rw [h1]
                    exact herrKey
                  have hresColonWs : ∀ x, tinyResidualOwned ksColonWs x =
                      tinyResidualOwned base x +
                        (slotIds ksColonWs.st.items).occurs x := by
                    intro x
                    have h1 : tinyResidualOwned ksColonWs x =
                        tinyResidualOwned ksKey x := by
                      simp [tinyResidualOwned, ksColonWs, tinyContainerSkipWs,
                        tinySkipWsStep]
                    rw [h1]
                    exact hresKey x
                  have hbaseIColonWs : base.st.cur.i ≤ ksColonWs.st.cur.i := by
                    have hskip := tinyContainerSkipWs_i_ge ksKey
                    have hWsI : ksColonWs.st.cur.i =
                        (tinyContainerSkipWs ksKey).st.cur.i := rfl
                    omega
                  by_cases hendColonWs : ksColonWs.st.cur.i ≥ ksColonWs.st.cur.n
                  · rw [if_pos hendColonWs]
                    try dsimp only
                    exact tinyContainerFallbackPost
                      (tinyContainerFallbackErrPost (S := S) (m0 := m0)
                        (base := base) (ksE := ksColonWs) hkeyColonWs
                        hmemColonWs hdocColonWs hcurNColonWs hcurBColonWs
                        hcodesColonWs hresColonWs herrColonWs)
                  · rw [if_neg hendColonWs]
                    try dsimp only
                    have hiColonWs : ksColonWs.st.cur.i <
                        ksColonWs.st.cur.n := by omega
                    by_cases hcolonBad : tinyContainerByte ksColonWs ≠ 0x3A
                    · rw [if_pos hcolonBad]
                      try dsimp only
                      exact tinyContainerFallbackPost
                        (tinyContainerFallbackErrPost (S := S) (m0 := m0)
                          (base := base) (ksE := ksColonWs) hkeyColonWs
                          hmemColonWs hdocColonWs hcurNColonWs hcurBColonWs
                          hcodesColonWs hresColonWs herrColonWs)
                    · rw [if_neg hcolonBad]
                      try dsimp only
                      have hleColon : ksColonWs.st.cur.i + 1 ≤
                          ksColonWs.st.cur.n := by omega
                      let ksColon := tinyContainerAdvance ksColonWs 1
                      have hkeyColon : TinyKeyInvariant S m0 ksColon :=
                        tinyContainerAdvance_invariant (k := 1)
                          hkeyColonWs hleColon
                      have hmemColon : ksColon.st.mem = base.st.mem := by
                        have h1 : ksColon.st.mem = ksColonWs.st.mem := by
                          simp [ksColon, tinyContainerAdvance]
                        rw [h1]
                        exact hmemColonWs
                      have hdocColon : ksColon.st.doc = base.st.doc := by
                        have h1 : ksColon.st.doc = ksColonWs.st.doc := by
                          simp [ksColon, tinyContainerAdvance]
                        rw [h1]
                        exact hdocColonWs
                      have hcurNColon : ksColon.st.cur.n = base.st.cur.n := by
                        have h1 : ksColon.st.cur.n = ksColonWs.st.cur.n := by
                          simp [ksColon, tinyContainerAdvance]
                        rw [h1]
                        exact hcurNColonWs
                      have hcurBColon : ksColon.st.cur.bytes =
                          base.st.cur.bytes := by
                        have h1 : ksColon.st.cur.bytes =
                            ksColonWs.st.cur.bytes := by
                          simp [ksColon, tinyContainerAdvance]
                        rw [h1]
                        exact hcurBColonWs
                      have hcodesColon : ksColon.st.codes = base.st.codes := by
                        have h1 : ksColon.st.codes = ksColonWs.st.codes := by
                          simp [ksColon, tinyContainerAdvance]
                        rw [h1]
                        exact hcodesColonWs
                      have herrColon : ksColon.st.inv.err = none := by
                        have h1 : ksColon.st.inv = ksColonWs.st.inv := by
                          simp [ksColon, tinyContainerAdvance]
                        rw [h1]
                        exact herrColonWs
                      have hresColon : ∀ x, tinyResidualOwned ksColon x =
                          tinyResidualOwned base x +
                            (slotIds ksColon.st.items).occurs x := by
                        intro x
                        have h1 : tinyResidualOwned ksColon x =
                            tinyResidualOwned ksColonWs x := by
                          simp [tinyResidualOwned, ksColon, tinyContainerAdvance]
                        rw [h1]
                        simpa [ksColon, tinyContainerAdvance] using
                          hresColonWs x
                      let ksValueWs := tinyContainerSkipWs ksColon
                      have hkeyValueWs : TinyKeyInvariant S m0 ksValueWs :=
                        tinyContainerSkipWs_invariant hkeyColon
                      have hmemValueWs : ksValueWs.st.mem = base.st.mem := by
                        have h1 : ksValueWs.st.mem = ksColon.st.mem := by
                          simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hmemColon
                      have hdocValueWs : ksValueWs.st.doc = base.st.doc := by
                        have h1 : ksValueWs.st.doc = ksColon.st.doc := by
                          simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hdocColon
                      have hcurNValueWs : ksValueWs.st.cur.n = base.st.cur.n := by
                        have h1 : ksValueWs.st.cur.n = ksColon.st.cur.n := by
                          simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hcurNColon
                      have hcurBValueWs : ksValueWs.st.cur.bytes =
                          base.st.cur.bytes := by
                        have h1 : ksValueWs.st.cur.bytes =
                            ksColon.st.cur.bytes := by
                          simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hcurBColon
                      have hcodesValueWs : ksValueWs.st.codes = base.st.codes := by
                        have h1 : ksValueWs.st.codes = ksColon.st.codes := by
                          simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact hcodesColon
                      have herrValueWs : ksValueWs.st.inv.err = none := by
                        have h1 : ksValueWs.st.inv = ksColon.st.inv := by
                          simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        exact herrColon
                      have hresValueWs : ∀ x, tinyResidualOwned ksValueWs x =
                          tinyResidualOwned base x +
                            (slotIds ksValueWs.st.items).occurs x := by
                        intro x
                        have h1 : tinyResidualOwned ksValueWs x =
                            tinyResidualOwned ksColon x := by
                          simp [tinyResidualOwned, ksValueWs,
                            tinyContainerSkipWs, tinySkipWsStep]
                        rw [h1]
                        simpa [ksValueWs, tinyContainerSkipWs,
                          tinySkipWsStep, ksColon, tinyContainerAdvance] using
                          hresColon x
                      have hbaseIValueWs : base.st.cur.i ≤ ksValueWs.st.cur.i := by
                        have hskip := tinyContainerSkipWs_i_ge ksColon
                        have hWsI : ksValueWs.st.cur.i =
                            (tinyContainerSkipWs ksColon).st.cur.i := rfl
                        have hadv : ksColon.st.cur.i =
                            ksColonWs.st.cur.i + 1 := by
                          simp [ksColon, tinyContainerAdvance]
                        omega
                      by_cases hendValueWs :
                          ksValueWs.st.cur.i ≥ ksValueWs.st.cur.n
                      · rw [if_pos hendValueWs]
                        try dsimp only
                        exact tinyContainerFallbackPost
                          (tinyContainerFallbackErrPost (S := S) (m0 := m0)
                            (base := base) (ksE := ksValueWs) hkeyValueWs
                            hmemValueWs hdocValueWs hcurNValueWs hcurBValueWs
                            hcodesValueWs hresValueWs herrValueWs)
                      · rw [if_neg hendValueWs]
                        try dsimp only
                        have hiValueWs : ksValueWs.st.cur.i <
                            ksValueWs.st.cur.n := by omega
                        have hitemsValWsLen : ksValueWs.st.items.length =
                            cur.st.items.length + 1 := by
                          have h1 : ksValueWs.st.items = ksKey.st.items := by
                            simp [ksValueWs, ksColonWs, ksColon,
                              tinyContainerSkipWs, tinyContainerAdvance,
                              tinySkipWsStep]
                          rw [h1]
                          exact hitemsKeyLen
                        have hcapItemVal : ksValueWs.st.items.length <
                            tinyItemCapacity := by
                          have hlenCur : cur.st.items.length ≤ 32 := by
                            rw [tinyBoundBytes_eq] at hdeltaLe
                            omega
                          rw [hitemsValWsLen, tinyItemCapacity_eq]
                          omega
                        have hchildVal := tinyRecursiveFrame_contract
                          (S := S) (m0 := m0) (ks := ksValueWs)
                          hkeyValueWs herrValueWs hiValueWs
                          (by rw [hcurNValueWs]; exact hbound)
                          value (hvalue m0)
                          (saved := ksValueWs.st.items) rfl hcapItemVal
                        try dsimp only at hchildVal
                        cases hvv : value
                            (tinyContainerSuspendItems ksValueWs) with
                        | mk resVal ksValOut =>
                            cases resVal with
                            | error eVal =>
                                try dsimp only
                                have hvvFull :
                                    value { kc := ksValueWs.kc,
                                            st := { doc := ksValueWs.st.doc,
                                                    cur := ksValueWs.st.cur,
                                                    inv := ksValueWs.st.inv,
                                                    mem := ksValueWs.st.mem,
                                                    items := [],
                                                    codes := ksValueWs.st.codes } } =
                                      (Except.error eVal, ksValOut) := by
                                  change value (tinyContainerSuspendItems
                                    ksValueWs) = (Except.error eVal, ksValOut)
                                  exact hvv
                                simp only [hvvFull] at hchildVal
                                try dsimp only at hchildVal
                                have houtErrVal :
                                    (value (tinyContainerSuspendItems
                                      ksValueWs)).1 = .error eVal := by
                                  rw [hvv]
                                have hc4e := hchildVal.2 eVal
                                  (by
                                    simpa [tinyContainerSuspendItems] using
                                      houtErrVal)
                                rcases hc4e with ⟨hpostChildV, hresChildEqV,
                                  hkeyChildV, hdisjSavedV⟩
                                rcases hpostChildV with ⟨hkeyChildV',
                                  hmemV0, hdocV0, hcurNV0, hcurBV0, hitemsV0,
                                  hcodesV0, hresV0, herrRefsChildV,
                                  hshapeChildV⟩
                                have hmemOutV : ksValOut.st.mem =
                                    ksValueWs.st.mem := by
                                  simpa [tinyContainerSuspendItems] using
                                    hmemV0
                                have hdocOutV : ksValOut.st.doc =
                                    ksValueWs.st.doc := by
                                  simpa [tinyContainerSuspendItems] using
                                    hdocV0
                                have hcurNOutV : ksValOut.st.cur.n =
                                    ksValueWs.st.cur.n := by
                                  simpa [tinyContainerSuspendItems] using
                                    hcurNV0
                                have hcurBOutV : ksValOut.st.cur.bytes =
                                    ksValueWs.st.cur.bytes := by
                                  simpa [tinyContainerSuspendItems] using
                                    hcurBV0
                                have hcodesOutV : ksValOut.st.codes =
                                    ksValueWs.st.codes := by
                                  simpa [tinyContainerSuspendItems] using
                                    hcodesV0
                                refine ⟨?_, ?_⟩
                                · intro oo hoo
                                  cases hoo
                                · intro e he
                                  have heq : e = eVal := by
                                    injection he with h
                                    exact h.symm
                                  subst e
                                  exact tinyContainerChildErrRestorePost
                                    (S := S) (m0 := m0) (base := base)
                                    (cur := ksValueWs) (ksOut := ksValOut)
                                    (saved := ksValueWs.st.items) (e := eVal)
                                    hkeyValueWs rfl hkeyChildV hresChildEqV
                                    hdisjSavedV herrRefsChildV
                                    hmemOutV hdocOutV hcurNOutV hcurBOutV
                                    hcodesOutV hmemValueWs hdocValueWs
                                    hcurNValueWs hcurBValueWs hcodesValueWs
                                    hresValueWs hshapeChildV
                            | ok valObj =>
                                try dsimp only
                                have hvvFull :
                                    value { kc := ksValueWs.kc,
                                            st := { doc := ksValueWs.st.doc,
                                                    cur := ksValueWs.st.cur,
                                                    inv := ksValueWs.st.inv,
                                                    mem := ksValueWs.st.mem,
                                                    items := [],
                                                    codes := ksValueWs.st.codes } } =
                                      (Except.ok valObj, ksValOut) := by
                                  change value (tinyContainerSuspendItems
                                    ksValueWs) = (Except.ok valObj, ksValOut)
                                  exact hvv
                                simp only [hvvFull] at hchildVal
                                try dsimp only at hchildVal
                                have houtOkVal :
                                    (value (tinyContainerSuspendItems
                                      ksValueWs)).1 = .ok valObj := by
                                  rw [hvv]
                                have hc4o := hchildVal.1 valObj
                                  (by
                                    simpa [tinyContainerSuspendItems] using
                                      houtOkVal)
                                rcases hc4o with ⟨hpostVal, hkeyValPushed0,
                                  hboundValPushed⟩
                                rcases hpostVal with ⟨hInvValOut,
                                  hmemValOut0, hdocValOut0, hcurNValOut0,
                                  hcurBValOut0, hitemsValOut,
                                  hcodesValOut0, herrValOutNone, hownValOut,
                                  herrRefsValOut, hiValOut, hileValOut,
                                  hresValOut⟩
                                have hmemValOut : ksValOut.st.mem =
                                    ksValueWs.st.mem := by
                                  simpa [tinyContainerSuspendItems] using
                                    hmemValOut0
                                have hdocValOut : ksValOut.st.doc =
                                    ksValueWs.st.doc := by
                                  simpa [tinyContainerSuspendItems] using
                                    hdocValOut0
                                have hcurNValOut : ksValOut.st.cur.n =
                                    ksValueWs.st.cur.n := by
                                  simpa [tinyContainerSuspendItems] using
                                    hcurNValOut0
                                have hcurBValOut : ksValOut.st.cur.bytes =
                                    ksValueWs.st.cur.bytes := by
                                  simpa [tinyContainerSuspendItems] using
                                    hcurBValOut0
                                have hcodesValOut : ksValOut.st.codes =
                                    ksValueWs.st.codes := by
                                  simpa [tinyContainerSuspendItems] using
                                    hcodesValOut0
                                have hcurIValOut : ksValueWs.st.cur.i <
                                    ksValOut.st.cur.i := by
                                  simpa [tinyContainerSuspendItems] using
                                    hiValOut
                                have hkeyVal : TinyKeyInvariant S m0
                                    (tinyContainerRestorePush ksValOut
                                      ksValueWs.st.items valObj) := by
                                  simpa [tinyContainerRestorePush] using
                                    hkeyValPushed0
                                let ksVal :=
                                  tinyContainerRestorePush ksValOut
                                    ksValueWs.st.items valObj
                                have hmemVal : ksVal.st.mem =
                                    base.st.mem := by
                                  have h1 : ksVal.st.mem = ksValOut.st.mem := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  rw [h1, hmemValOut, hmemValueWs]
                                have hdocVal : ksVal.st.doc =
                                    base.st.doc := by
                                  have h1 : ksVal.st.doc = ksValOut.st.doc := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  rw [h1, hdocValOut, hdocValueWs]
                                have hcurNVal : ksVal.st.cur.n =
                                    base.st.cur.n := by
                                  have h1 : ksVal.st.cur.n =
                                      ksValOut.st.cur.n := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  rw [h1, hcurNValOut, hcurNValueWs]
                                have hcurBVal : ksVal.st.cur.bytes =
                                    base.st.cur.bytes := by
                                  have h1 : ksVal.st.cur.bytes =
                                      ksValOut.st.cur.bytes := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  rw [h1, hcurBValOut, hcurBValueWs]
                                have hcodesVal : ksVal.st.codes =
                                    base.st.codes := by
                                  have h1 : ksVal.st.codes =
                                      ksValOut.st.codes := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  rw [h1, hcodesValOut, hcodesValueWs]
                                have herrVal : ksVal.st.inv.err = none := by
                                  simpa [ksVal, tinyContainerRestorePush]
                                    using herrValOutNone
                                have hcurIVal : ksValueWs.st.cur.i <
                                    ksVal.st.cur.i := by
                                  have h1 : ksVal.st.cur.i =
                                      ksValOut.st.cur.i := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  rw [h1]
                                  exact hcurIValOut
                                have hitemsVal : ksVal.st.items =
                                    (cur.st.items ++ [some keyObj]) ++
                                      [some valObj] := by
                                  have h1 : ksVal.st.items =
                                      ksValueWs.st.items ++ [some valObj] := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  have h2 : ksValueWs.st.items =
                                      cur.st.items ++ [some keyObj] := by
                                    simp [ksValueWs, ksColonWs, ksColon,
                                      tinyContainerSkipWs, tinyContainerAdvance,
                                      tinySkipWsStep, ksKey,
                                      tinyContainerRestorePush]
                                  rw [h1, h2]
                                have hresVal : ∀ x, tinyResidualOwned ksVal x =
                                    tinyResidualOwned base x +
                                      (slotIds ksVal.st.items).occurs x := by
                                  intro x
                                  have hresP : tinyResidualOwned ksVal x =
                                      tinyResidualOwned ksValOut x := by
                                    simp [tinyResidualOwned, ksVal,
                                      tinyContainerRestorePush]
                                  have hresKs0 : tinyResidualOwned
                                      { kc := ksValueWs.kc,
                                        st := { doc := ksValueWs.st.doc,
                                                cur := ksValueWs.st.cur,
                                                inv := ksValueWs.st.inv,
                                                mem := ksValueWs.st.mem,
                                                items := [],
                                                codes := ksValueWs.st.codes } } x =
                                      tinyResidualOwned ksValueWs x := by
                                    simp [tinyResidualOwned]
                                  rw [hresP, hresValOut x, hresKs0,
                                    hresValueWs x]
                                  have hsid : slotIds ksVal.st.items =
                                      slotIds ksValueWs.st.items ++ [valObj] := by
                                    simp [ksVal, tinyContainerRestorePush,
                                      slotIds_append, slotIds]
                                  rw [hsid, occurs_append_local,
                                    occurs_singleton_rev]
                                  omega
                                have hlenVal : ksVal.st.items.length =
                                    cur.st.items.length + 2 := by
                                  rw [hitemsVal]
                                  simp only [List.length_append, List.length_cons,
                                    List.length_nil]
                                  try omega
                                let ksAfterWs := tinyContainerSkipWs ksVal
                                have hkeyAfterWs : TinyKeyInvariant S m0
                                    ksAfterWs :=
                                  tinyContainerSkipWs_invariant hkeyVal
                                have hmemAfterWs : ksAfterWs.st.mem =
                                    base.st.mem := by
                                  have h1 : ksAfterWs.st.mem = ksVal.st.mem := by
                                    simp [ksAfterWs, tinyContainerSkipWs,
                                      tinySkipWsStep]
                                  rw [h1]
                                  exact hmemVal
                                have hdocAfterWs : ksAfterWs.st.doc =
                                    base.st.doc := by
                                  have h1 : ksAfterWs.st.doc = ksVal.st.doc := by
                                    simp [ksAfterWs, tinyContainerSkipWs,
                                      tinySkipWsStep]
                                  rw [h1]
                                  exact hdocVal
                                have hcurNAfterWs : ksAfterWs.st.cur.n =
                                    base.st.cur.n := by
                                  have h1 : ksAfterWs.st.cur.n = ksVal.st.cur.n := by
                                    simp [ksAfterWs, tinyContainerSkipWs,
                                      tinySkipWsStep]
                                  rw [h1]
                                  exact hcurNVal
                                have hcurBAfterWs : ksAfterWs.st.cur.bytes =
                                    base.st.cur.bytes := by
                                  have h1 : ksAfterWs.st.cur.bytes =
                                      ksVal.st.cur.bytes := by
                                    simp [ksAfterWs, tinyContainerSkipWs,
                                      tinySkipWsStep]
                                  rw [h1]
                                  exact hcurBVal
                                have hcodesAfterWs : ksAfterWs.st.codes =
                                    base.st.codes := by
                                  have h1 : ksAfterWs.st.codes = ksVal.st.codes := by
                                    simp [ksAfterWs, tinyContainerSkipWs,
                                      tinySkipWsStep]
                                  rw [h1]
                                  exact hcodesVal
                                have herrAfterWs : ksAfterWs.st.inv.err =
                                    none := by
                                  have h1 : ksAfterWs.st.inv = ksVal.st.inv := by
                                    simp [ksAfterWs, tinyContainerSkipWs,
                                      tinySkipWsStep]
                                  rw [h1]
                                  exact herrVal
                                have hresAfterWs : ∀ x,
                                    tinyResidualOwned ksAfterWs x =
                                      tinyResidualOwned base x +
                                        (slotIds ksAfterWs.st.items).occurs x := by
                                  intro x
                                  have h1 : tinyResidualOwned ksAfterWs x =
                                      tinyResidualOwned ksVal x := by
                                    simp [tinyResidualOwned, ksAfterWs,
                                      tinyContainerSkipWs, tinySkipWsStep]
                                  rw [h1]
                                  exact hresVal x
                                have hcurIAfterWs : cur.st.cur.i <
                                    ksAfterWs.st.cur.i := by
                                  have h1 : ksVal.st.cur.i = ksValOut.st.cur.i := by
                                    simp [ksVal, tinyContainerRestorePush]
                                  have hcolonAdv : ksColon.st.cur.i =
                                      ksColonWs.st.cur.i + 1 := by
                                    simp [ksColon, tinyContainerAdvance]
                                  have hskipKey := tinyContainerSkipWs_i_ge ksKey
                                  have hWsColon : ksColonWs.st.cur.i =
                                      (tinyContainerSkipWs ksKey).st.cur.i := rfl
                                  have hskipValWs :=
                                    tinyContainerSkipWs_i_ge ksColon
                                  have hWsValue : ksValueWs.st.cur.i =
                                      (tinyContainerSkipWs ksColon).st.cur.i := rfl
                                  have hskipAfter := tinyContainerSkipWs_i_ge ksVal
                                  have hWsAfter : ksAfterWs.st.cur.i =
                                      (tinyContainerSkipWs ksVal).st.cur.i := rfl
                                  omega
                                have hbaseIAfterWs : base.st.cur.i ≤
                                    ksAfterWs.st.cur.i := by omega
                                by_cases hendAfterWs :
                                    ksAfterWs.st.cur.i ≥ ksAfterWs.st.cur.n
                                · rw [if_pos hendAfterWs]
                                  try dsimp only
                                  exact tinyContainerFallbackPost
                                    (tinyContainerFallbackErrPost (S := S)
                                      (m0 := m0) (base := base)
                                      (ksE := ksAfterWs) hkeyAfterWs
                                      hmemAfterWs hdocAfterWs hcurNAfterWs
                                      hcurBAfterWs hcodesAfterWs hresAfterWs
                                      herrAfterWs)
                                · rw [if_neg hendAfterWs]
                                  try dsimp only
                                  have hiAfterWs : ksAfterWs.st.cur.i <
                                      ksAfterWs.st.cur.n := by omega
                                  by_cases hbrace :
                                      tinyContainerByte ksAfterWs = 0x7D
                                  · rw [if_pos hbrace]
                                    try dsimp only
                                    let ksClose := tinyContainerAdvance ksAfterWs 1
                                    have hkeyClose : TinyKeyInvariant S m0 ksClose :=
                                      tinyContainerAdvance_invariant (k := 1)
                                        hkeyAfterWs (by omega)
                                    have hmemClose : ksClose.st.mem =
                                        base.st.mem := by
                                      have h1 : ksClose.st.mem =
                                          ksAfterWs.st.mem := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      exact hmemAfterWs
                                    have hdocClose : ksClose.st.doc =
                                        base.st.doc := by
                                      have h1 : ksClose.st.doc =
                                          ksAfterWs.st.doc := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      exact hdocAfterWs
                                    have hcurNClose : ksClose.st.cur.n =
                                        base.st.cur.n := by
                                      have h1 : ksClose.st.cur.n =
                                          ksAfterWs.st.cur.n := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      exact hcurNAfterWs
                                    have hcurBClose : ksClose.st.cur.bytes =
                                        base.st.cur.bytes := by
                                      have h1 : ksClose.st.cur.bytes =
                                          ksAfterWs.st.cur.bytes := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      exact hcurBAfterWs
                                    have hcodesClose : ksClose.st.codes =
                                        base.st.codes := by
                                      have h1 : ksClose.st.codes =
                                          ksAfterWs.st.codes := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      exact hcodesAfterWs
                                    have herrClose : ksClose.st.inv.err = none := by
                                      have h1 : ksClose.st.inv =
                                          ksAfterWs.st.inv := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      exact herrAfterWs
                                    have hresClose : ∀ x,
                                        tinyResidualOwned ksClose x =
                                          tinyResidualOwned base x +
                                            (slotIds ksClose.st.items).occurs x := by
                                      intro x
                                      have h1 : tinyResidualOwned ksClose x =
                                          tinyResidualOwned ksAfterWs x := by
                                        simp [tinyResidualOwned, ksClose,
                                          tinyContainerAdvance]
                                      rw [h1]
                                      simpa [ksClose, tinyContainerAdvance]
                                        using hresAfterWs x
                                    have hitemsClose : ksClose.st.items =
                                        (cur.st.items ++ [some keyObj]) ++
                                          [some valObj] := by
                                      have h1 : ksClose.st.items =
                                          ksAfterWs.st.items := by
                                        simp [ksClose, tinyContainerAdvance]
                                      have h2 : ksAfterWs.st.items =
                                          ksVal.st.items := by
                                        simp [ksAfterWs, tinyContainerSkipWs,
                                          tinySkipWsStep]
                                      rw [h1, h2, hitemsVal]
                                    have hevenClose : ∃ m,
                                        ksClose.st.items.length = 2 * m := by
                                      rcases heven with ⟨m, hm⟩
                                      refine ⟨m + 1, ?_⟩
                                      rw [hitemsClose]
                                      simp only [List.length_append,
                                        List.length_cons, List.length_nil]
                                      try omega
                                    have hbaseIClose : base.st.cur.i <
                                        ksClose.st.cur.i := by
                                      have h1 : ksClose.st.cur.i =
                                          ksAfterWs.st.cur.i + 1 := by
                                        simp [ksClose, tinyContainerAdvance]
                                      rw [h1]
                                      omega
                                    cases hnew : ops.newDict ksClose
                                        ksClose.st.items with
                                    | mk r ksL =>
                                        cases r with
                                        | ok k =>
                                            try dsimp only
                                            simp only [tinyContainerFinishResult]
                                            obtain ⟨outSlots, hcall, hden⟩ :=
                                              hspec.newDict_ok
                                                (m0 := m0) (ks := ksClose)
                                                (ks' := ksL)
                                                (slots := ksClose.st.items)
                                                (k := k) hkeyClose rfl hnew
                                            rcases hcall with ⟨hKF, hitemsLOut,
                                              hoccCont⟩
                                            rcases hKF with ⟨hkeyL, hmemL, hdocL,
                                              hcurL, hcodesL, hkcL⟩
                                            let ksFin :=
                                              tinyContainerClearItems ksL
                                            have hkeyFin : TinyKeyInvariant S m0
                                                ksFin :=
                                              tinyContainerClearItems_invariant
                                                hkeyL
                                            have hmemFin : ksFin.st.mem =
                                                base.st.mem := by
                                              simpa [ksFin,
                                                tinyContainerClearItems] using
                                                (hmemL.trans hmemClose)
                                            have hdocFin : ksFin.st.doc =
                                                base.st.doc := by
                                              simpa [ksFin,
                                                tinyContainerClearItems] using
                                                (hdocL.trans hdocClose)
                                            have hcurNFin : ksFin.st.cur.n =
                                                base.st.cur.n := by
                                              have h1 : ksFin.st.cur.n =
                                                  ksClose.st.cur.n := by
                                                refine congrArg TinyCursor.n ?_
                                                simpa [ksFin,
                                                  tinyContainerClearItems] using
                                                  hcurL
                                              rw [h1]
                                              exact hcurNClose
                                            have hcurBFin : ksFin.st.cur.bytes =
                                                base.st.cur.bytes := by
                                              have h1 : ksFin.st.cur.bytes =
                                                  ksClose.st.cur.bytes := by
                                                refine congrArg TinyCursor.bytes ?_
                                                simpa [ksFin,
                                                  tinyContainerClearItems] using
                                                  hcurL
                                              rw [h1]
                                              exact hcurBClose
                                            have hcodesFin : ksFin.st.codes =
                                                base.st.codes := by
                                              simpa [ksFin,
                                                tinyContainerClearItems] using
                                                (hcodesL.trans hcodesClose)
                                            have hitemsFin : ksFin.st.items = [] := by
                                              simp [ksFin,
                                                tinyContainerClearItems]
                                            have herrEqL : ksL.st.inv.err =
                                                ksClose.st.inv.err :=
                                              tinyDictFromRefsDenotes_newRef_err
                                                (S := S) (E := E)
                                                (s := ksClose.st.inv)
                                                (t := ksL.st.inv)
                                                (slots := ksClose.st.items)
                                                (outSlots := outSlots)
                                                (k := k) hden
                                            have herrFin : ksFin.st.inv.err =
                                                none := by
                                              have h1 : ksFin.st.inv.err =
                                                  ksL.st.inv.err := by
                                                simp [ksFin,
                                                  tinyContainerClearItems]
                                              rw [h1, herrEqL, herrClose]
                                            obtain ⟨sp, houtSlots⟩ :=
                                              tinyDictFromRefsDenotes_newRef_split
                                                (S := S) (E := E) hden
                                            have htailNil : sp.tail = [] :=
                                              dictSlotSplit_tail_nil_of_even sp
                                                hevenClose
                                            have hslotIdsOut : slotIds outSlots = [] := by
                                              rw [houtSlots]
                                              rw [slotIds_clearedSlots_local]
                                              rw [htailNil]
                                              rfl
                                            have hresFin : ∀ x,
                                                tinyResidualOwned ksFin x =
                                                  tinyResidualOwned base x +
                                                    (if x = k then 1 else 0) := by
                                              intro x
                                              have hresL : tinyResidualOwned
                                                  ksFin x = tinyResidualOwned
                                                    ksL x := by
                                                simp [tinyResidualOwned, ksFin,
                                                  tinyContainerClearItems]
                                              rw [hresL]
                                              have hT : (slotIds outSlots).occurs x =
                                                  0 := by
                                                rw [hslotIdsOut]
                                                rfl
                                              have hocc := hoccCont x
                                              rw [hT, Nat.add_zero] at hocc
                                              have hkcX : ksL.kc = ksClose.kc :=
                                                hkcL
                                              have hresC := hresClose x
                                              have hresCU := hresC
                                              unfold tinyResidualOwned at hresCU
                                              unfold tinyResidualOwned
                                              rw [hocc, hkcX]
                                              exact tinyResidual_container_arith
                                                (tinyResidualOwned base x)
                                                (ksClose.st.inv.owned.occurs x)
                                                (ksClose.kc.ids.occurs x)
                                                ((slotIds ksClose.st.items).occurs x)
                                                (if x = k then 1 else 0)
                                                (hkeyClose.cache.owned_bound x)
                                                hresCU
                                            have hkOcc : 0 <
                                                ksL.st.inv.owned.occurs k := by
                                              have hk := hoccCont k
                                              have hT : (slotIds outSlots).occurs k =
                                                  0 := by
                                                rw [hslotIdsOut]
                                                rfl
                                              rw [hT, Nat.add_zero] at hk
                                              have hif :
                                                  (if k = k then (1 : Nat) else 0) = 1 := by
                                                simp
                                              rw [hif] at hk
                                              omega
                                            have hkMemL : k ∈
                                                ksL.st.inv.owned :=
                                              mem_of_occurs_pos_local hkOcc
                                            have hkMemFin : k ∈ ksFin.st.inv.owned := by
                                              simpa [ksFin,
                                                tinyContainerClearItems] using
                                                hkMemL
                                            have hiFin : base.st.cur.i <
                                                ksFin.st.cur.i := by
                                              have hcurFin : ksFin.st.cur =
                                                  ksClose.st.cur := by
                                                simpa [ksFin,
                                                  tinyContainerClearItems] using
                                                  hcurL
                                              rw [hcurFin]
                                              exact hbaseIClose
                                            refine ⟨?_, ?_⟩
                                            · intro oo hoo
                                              have hoEq : oo = k := by
                                                injection hoo with h
                                                exact h.symm
                                              subst oo
                                              exact tinyOkPost_assemble hkeyFin
                                                hmemFin hdocFin hcurNFin
                                                hcurBFin hitemsFin hcodesFin
                                                herrFin hkMemFin hiFin
                                                hkeyFin.tiny.posLe hresFin
                                            · intro e he
                                              cases he
                                        | error f =>
                                            try dsimp only
                                            simp only [tinyContainerFinishResult]
                                            obtain ⟨hf, hKF, outSlots,
                                              hitemsLO, hden⟩ :=
                                              hspec.newDict_err
                                                (m0 := m0) (ks := ksClose)
                                                (ks' := ksL)
                                                (slots := ksClose.st.items)
                                                (f := f) hkeyClose rfl hnew
                                            rcases hKF with ⟨hkeyL, hmemL, hdocL,
                                              hcurL, hcodesL, hkcL⟩
                                            have hsub :=
                                              tinyDictFromRefsDenotes_null_sub_slots
                                                (S := S) (E := E)
                                                (m0 := m0) (ksC := ksClose)
                                                hkeyClose rfl rfl hden
                                            have hmemK : ksL.st.mem =
                                                base.st.mem :=
                                              hmemL.trans hmemClose
                                            have hdocK : ksL.st.doc =
                                                base.st.doc :=
                                              hdocL.trans hdocClose
                                            have hcurNK : ksL.st.cur.n =
                                                base.st.cur.n := by
                                              have h1 : ksL.st.cur.n =
                                                  ksClose.st.cur.n := by
                                                rw [← hcurL]
                                              rw [h1]
                                              exact hcurNClose
                                            have hcurBK : ksL.st.cur.bytes =
                                                base.st.cur.bytes := by
                                              have h1 : ksL.st.cur.bytes =
                                                  ksClose.st.cur.bytes := by
                                                rw [← hcurL]
                                              rw [h1]
                                              exact hcurBClose
                                            have hcodesK : ksL.st.codes =
                                                base.st.codes :=
                                              hcodesL.trans hcodesClose
                                            have hresL : ∀ x,
                                                tinyResidualOwned ksL x =
                                                  tinyResidualOwned base x +
                                                    (slotIds ksL.st.items).occurs x := by
                                              intro x
                                              have hsubX := hsub x
                                              have hcombL := hkeyL.combined x
                                              rw [hitemsLO] at hcombL
                                              have hOLeq :
                                                  ksL.st.inv.owned.occurs x =
                                                    ksClose.st.inv.owned.occurs x -
                                                      (slotIds ksClose.st.items).occurs x +
                                                      (slotIds outSlots).occurs x := by
                                                omega
                                              have hresC := hresClose x
                                              have hresCU := hresC
                                              unfold tinyResidualOwned at hresCU
                                              unfold tinyResidualOwned
                                              rw [hOLeq, hkcL, hitemsLO]
                                              exact tinyResidual_container_arith
                                                (tinyResidualOwned base x)
                                                (ksClose.st.inv.owned.occurs x)
                                                (ksClose.kc.ids.occurs x)
                                                ((slotIds ksClose.st.items).occurs x)
                                                ((slotIds outSlots).occurs x)
                                                (hkeyClose.cache.owned_bound x)
                                                hresCU
                                            have herrRefsL : ksL.st.inv.errRefs = [] :=
                                              tinyDictFromRefsDenotes_null_errRefs_nil
                                                (S := S) (E := E)
                                                (s := ksClose.st.inv)
                                                (t := ksL.st.inv)
                                                (slots := ksClose.st.items)
                                                (outSlots := outSlots) hden
                                            have hshape : (TinySourceError.fail f) =
                                                .fallback ∨ ∃ ff : Fail,
                                                  TinySourceError.fail f = .fail ff :=
                                              Or.inr ⟨f, rfl⟩
                                            refine ⟨?_, ?_⟩
                                            · intro oo hoo
                                              cases hoo
                                            · intro e he
                                              have heq : e = .fail f := by
                                                injection he with h
                                                exact h.symm
                                              subst e
                                              exact tinyContainerErrdefer_errPost
                                                (S := S) (m0 := m0)
                                                (ksB := base) (ksE := ksL)
                                                (e := .fail f) hkeyL hmemK
                                                hdocK hcurNK hcurBK hcodesK
                                                hresL herrRefsL hshape
                                  · rw [if_neg hbrace]
                                    try dsimp only
                                    by_cases hcommaBad :
                                        tinyContainerByte ksAfterWs ≠ 0x2C
                                    · rw [if_pos hcommaBad]
                                      try dsimp only
                                      exact tinyContainerFallbackPost
                                        (tinyContainerFallbackErrPost (S := S)
                                          (m0 := m0) (base := base)
                                          (ksE := ksAfterWs) hkeyAfterWs
                                          hmemAfterWs hdocAfterWs
                                          hcurNAfterWs hcurBAfterWs
                                          hcodesAfterWs hresAfterWs
                                          herrAfterWs)
                                    · rw [if_neg hcommaBad]
                                      try dsimp only
                                      have hleCommaAfter :
                                          ksAfterWs.st.cur.i + 1 ≤
                                            ksAfterWs.st.cur.n := by omega
                                      let ksComma :=
                                        tinyContainerAdvance ksAfterWs 1
                                      let ksNext :=
                                        tinyContainerSkipWs ksComma
                                      have hkeyComma : TinyKeyInvariant S m0
                                          ksComma :=
                                        tinyContainerAdvance_invariant (k := 1)
                                          hkeyAfterWs hleCommaAfter
                                      have hkeyNext : TinyKeyInvariant S m0
                                          ksNext :=
                                        tinyContainerSkipWs_invariant hkeyComma
                                      have hmemComma : ksComma.st.mem =
                                          base.st.mem := by
                                        have h1 : ksComma.st.mem =
                                            ksAfterWs.st.mem := by
                                          simp [ksComma, tinyContainerAdvance]
                                        rw [h1]
                                        exact hmemAfterWs
                                      have hdocComma : ksComma.st.doc =
                                          base.st.doc := by
                                        have h1 : ksComma.st.doc =
                                            ksAfterWs.st.doc := by
                                          simp [ksComma, tinyContainerAdvance]
                                        rw [h1]
                                        exact hdocAfterWs
                                      have hcurNComma : ksComma.st.cur.n =
                                          base.st.cur.n := by
                                        have h1 : ksComma.st.cur.n =
                                            ksAfterWs.st.cur.n := by
                                          simp [ksComma, tinyContainerAdvance]
                                        rw [h1]
                                        exact hcurNAfterWs
                                      have hcurBComma : ksComma.st.cur.bytes =
                                          base.st.cur.bytes := by
                                        have h1 : ksComma.st.cur.bytes =
                                            ksAfterWs.st.cur.bytes := by
                                          simp [ksComma, tinyContainerAdvance]
                                        rw [h1]
                                        exact hcurBAfterWs
                                      have hcodesComma : ksComma.st.codes =
                                          base.st.codes := by
                                        have h1 : ksComma.st.codes =
                                            ksAfterWs.st.codes := by
                                          simp [ksComma, tinyContainerAdvance]
                                        rw [h1]
                                        exact hcodesAfterWs
                                      have herrComma : ksComma.st.inv.err =
                                          none := by
                                        have h1 : ksComma.st.inv =
                                            ksAfterWs.st.inv := by
                                          simp [ksComma, tinyContainerAdvance]
                                        rw [h1]
                                        exact herrAfterWs
                                      have hresComma : ∀ x,
                                          tinyResidualOwned ksComma x =
                                            tinyResidualOwned base x +
                                              (slotIds ksComma.st.items).occurs x := by
                                        intro x
                                        have h1 : tinyResidualOwned ksComma x =
                                            tinyResidualOwned ksAfterWs x := by
                                          simp [tinyResidualOwned, ksComma,
                                            tinyContainerAdvance]
                                        rw [h1]
                                        simpa [ksComma, tinyContainerAdvance]
                                          using hresAfterWs x
                                      have hmemNext : ksNext.st.mem =
                                          base.st.mem := by
                                        have h1 : ksNext.st.mem =
                                            ksComma.st.mem := by
                                          simp [ksNext, tinyContainerSkipWs,
                                            tinySkipWsStep]
                                        rw [h1]
                                        exact hmemComma
                                      have hdocNext : ksNext.st.doc =
                                          base.st.doc := by
                                        have h1 : ksNext.st.doc =
                                            ksComma.st.doc := by
                                          simp [ksNext, tinyContainerSkipWs,
                                            tinySkipWsStep]
                                        rw [h1]
                                        exact hdocComma
                                      have hcurNNext : ksNext.st.cur.n =
                                          base.st.cur.n := by
                                        have h1 : ksNext.st.cur.n =
                                            ksComma.st.cur.n := by
                                          simp [ksNext, tinyContainerSkipWs,
                                            tinySkipWsStep]
                                        rw [h1]
                                        exact hcurNComma
                                      have hcurBNext : ksNext.st.cur.bytes =
                                          base.st.cur.bytes := by
                                        have h1 : ksNext.st.cur.bytes =
                                            ksComma.st.cur.bytes := by
                                          simp [ksNext, tinyContainerSkipWs,
                                            tinySkipWsStep]
                                        rw [h1]
                                        exact hcurBComma
                                      have hcodesNext : ksNext.st.codes =
                                          base.st.codes := by
                                        have h1 : ksNext.st.codes =
                                            ksComma.st.codes := by
                                          simp [ksNext, tinyContainerSkipWs,
                                            tinySkipWsStep]
                                        rw [h1]
                                        exact hcodesComma
                                      have herrNext : ksNext.st.inv.err =
                                          none := by
                                        have h1 : ksNext.st.inv =
                                            ksComma.st.inv := by
                                          simp [ksNext, tinyContainerSkipWs,
                                            tinySkipWsStep]
                                        rw [h1]
                                        exact herrComma
                                      have hresNext : ∀ x,
                                          tinyResidualOwned ksNext x =
                                            tinyResidualOwned base x +
                                              (slotIds ksNext.st.items).occurs x := by
                                        intro x
                                        have h1 : tinyResidualOwned ksNext x =
                                            tinyResidualOwned ksComma x := by
                                          simp [tinyResidualOwned, ksNext,
                                            tinyContainerSkipWs, tinySkipWsStep]
                                        rw [h1]
                                        simpa [ksNext, tinyContainerSkipWs,
                                          tinySkipWsStep, ksComma,
                                          tinyContainerAdvance] using
                                          hresComma x
                                      have hbaseINext : base.st.cur.i ≤
                                          ksNext.st.cur.i := by
                                        have hskip1 :=
                                          tinyContainerSkipWs_i_ge ksComma
                                        have hadv : ksComma.st.cur.i =
                                            ksAfterWs.st.cur.i + 1 := by
                                          simp [ksComma, tinyContainerAdvance]
                                        have hWsNext : ksNext.st.cur.i =
                                            (tinyContainerSkipWs ksComma).st.cur.i := rfl
                                        have hbaseIAfterWs' : base.st.cur.i ≤
                                            ksAfterWs.st.cur.i := hbaseIAfterWs
                                        omega
                                      have hileNext : ksNext.st.cur.i ≤
                                          ksNext.st.cur.n := hkeyNext.tiny.posLe
                                      have hevenNext : ∃ m,
                                          ksNext.st.items.length = 2 * m := by
                                        rcases heven with ⟨m, hm⟩
                                        refine ⟨m + 1, ?_⟩
                                        have hitemsNext : ksNext.st.items =
                                            (cur.st.items ++ [some keyObj]) ++
                                              [some valObj] := by
                                          simp [ksNext, ksComma, ksAfterWs, ksVal,
                                            ksValueWs, ksColon, ksColonWs, ksKey,
                                            tinyContainerAdvance,
                                            tinyContainerSkipWs, tinySkipWsStep,
                                            tinyContainerRestorePush]
                                        rw [hitemsNext]
                                        simp only [List.length_append,
                                          List.length_cons, List.length_nil]
                                        try omega
                                      have hcapNext : 2 * ksNext.st.items.length ≤
                                          ksNext.st.cur.i - base.st.cur.i := by
                                        have hitemsLen : ksNext.st.items.length =
                                            cur.st.items.length + 2 := by
                                          have hitemsNext : ksNext.st.items =
                                              (cur.st.items ++ [some keyObj]) ++
                                                [some valObj] := by
                                            simp [ksNext, ksComma, ksAfterWs,
                                              ksVal, ksValueWs, ksColon,
                                              ksColonWs, ksKey,
                                              tinyContainerAdvance,
                                              tinyContainerSkipWs, tinySkipWsStep,
                                              tinyContainerRestorePush]
                                          rw [hitemsNext]
                                          simp only [List.length_append,
                                            List.length_cons, List.length_nil]
                                          try omega
                                        have hnextIge : cur.st.cur.i + 4 ≤
                                            ksNext.st.cur.i := by
                                          have hkeyAdv : cur.st.cur.i + 1 ≤
                                              ksKey.st.cur.i := by
                                            have h1 : ksKey.st.cur.i =
                                                ksKeyOut.st.cur.i := by
                                              simp [ksKey,
                                                tinyContainerRestorePush]
                                            omega
                                          have hskipKey :=
                                            tinyContainerSkipWs_i_ge ksKey
                                          have hadvColon : ksColon.st.cur.i =
                                              ksColonWs.st.cur.i + 1 := by
                                            simp [ksColon, tinyContainerAdvance]
                                          have hskipVal :=
                                            tinyContainerSkipWs_i_ge ksColon
                                          have hvalAdv : ksValueWs.st.cur.i + 1 ≤
                                              ksVal.st.cur.i := by
                                            have h1 : ksVal.st.cur.i =
                                                ksValOut.st.cur.i := by
                                              simp [ksVal,
                                                tinyContainerRestorePush]
                                            omega
                                          have hWsKey : ksKey.st.cur.i =
                                              ksKey.st.cur.i := rfl
                                          have hWsColon : ksColonWs.st.cur.i =
                                              (tinyContainerSkipWs ksKey).st.cur.i := rfl
                                          have hWsValue : ksValueWs.st.cur.i =
                                              (tinyContainerSkipWs ksColon).st.cur.i := rfl
                                          have hWsAfter : ksAfterWs.st.cur.i =
                                              (tinyContainerSkipWs ksVal).st.cur.i := rfl
                                          have hskipAfter :=
                                            tinyContainerSkipWs_i_ge ksVal
                                          have hadvComma : ksComma.st.cur.i =
                                              ksAfterWs.st.cur.i + 1 := by
                                            simp [ksComma, tinyContainerAdvance]
                                          have hskipNext :=
                                            tinyContainerSkipWs_i_ge ksComma
                                          have hWsNext : ksNext.st.cur.i =
                                              (tinyContainerSkipWs ksComma).st.cur.i := rfl
                                          omega
                                        rw [hitemsLen]
                                        omega
                                      have hfus : ksNext.st.cur.n -
                                          ksNext.st.cur.i + 1 ≤ fuel := by
                                        have hnNext : ksNext.st.cur.n =
                                            cur.st.cur.n := by
                                          have h1 : ksNext.st.cur.n =
                                              ksAfterWs.st.cur.n := by
                                            simp [ksNext, ksComma,
                                              tinyContainerAdvance,
                                              tinyContainerSkipWs, tinySkipWsStep]
                                          rw [h1]
                                          have h2 : ksAfterWs.st.cur.n =
                                              ksVal.st.cur.n := by
                                            simp [ksAfterWs, tinyContainerSkipWs,
                                              tinySkipWsStep]
                                          rw [h2]
                                          have h3 : ksVal.st.cur.n =
                                              ksValOut.st.cur.n := by
                                            simp [ksVal, tinyContainerRestorePush]
                                          rw [h3, hcurNValOut]
                                          have h4 : ksValueWs.st.cur.n =
                                              cur.st.cur.n :=
                                            hcurNValueWs.trans hcurN.symm
                                          exact h4
                                        have hskipNext :=
                                          tinyContainerSkipWs_i_ge ksComma
                                        have hadv : ksComma.st.cur.i =
                                            ksAfterWs.st.cur.i + 1 := by
                                          simp [ksComma, tinyContainerAdvance]
                                        have hWsNext : ksNext.st.cur.i =
                                            (tinyContainerSkipWs ksComma).st.cur.i := rfl
                                        have h1 : cur.st.cur.i + 2 ≤
                                            ksNext.st.cur.i := by omega
                                        omega
                                      exact ih ksNext hkeyNext hmemNext hdocNext
                                        hcurNNext hcurBNext hcodesNext herrNext
                                        hbaseINext hileNext hresNext hevenNext
                                        hcapNext hfus

/-- Complete `Tiny.object` source method contract. -/
theorem tinyObjectStep_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    (value stringKey : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    (hvalue : ∀ m0 : Mem, TinyFullMethodSpec S m0 value)
    (hstring : ∀ m0 : Mem, TinyFullMethodSpec S m0 stringKey)
    (m0 : Mem) :
    TinyFullMethodSpec S m0 (tinyObjectStep S E ops value stringKey) := by
  intro ks hinv hitems herr hi hn
  unfold tinyObjectStep
  try dsimp only
  let ksOpen := tinyContainerAdvance ks 1
  let ksWs := tinyContainerSkipWs ksOpen
  have hkeyOpen : TinyKeyInvariant S m0 ksOpen := by
    refine tinyContainerAdvance_invariant (k := 1) hinv ?_
    omega
  have hkeyWs : TinyKeyInvariant S m0 ksWs :=
    tinyContainerSkipWs_invariant hkeyOpen
  obtain ⟨hOmem, hOdoc, hOn, hOb, hOi, hOitems, hOcodes, hOinv,
    hOkc⟩ := tinyContainerAdvance_frame ks 1
  obtain ⟨hWmem, hWdoc, hWn, hWb, hWi, hWitemsEq, hWcodes, hWinv,
    hWkc⟩ := tinyContainerSkipWs_frame ksOpen
  have hWmemBase : ksWs.st.mem = ks.st.mem := hWmem.trans hOmem
  have hWdocBase : ksWs.st.doc = ks.st.doc := hWdoc.trans hOdoc
  have hWcurNBase : ksWs.st.cur.n = ks.st.cur.n := hWn.trans hOn
  have hWcurBBase : ksWs.st.cur.bytes = ks.st.cur.bytes := hWb.trans hOb
  have hWcodesBase : ksWs.st.codes = ks.st.codes := hWcodes.trans hOcodes
  have hWErr : ksWs.st.inv.err = none := by
    have h1 : ksWs.st.inv = ksOpen.st.inv := hWinv
    have h2 : ksOpen.st.inv = ks.st.inv := hOinv
    rw [h1, h2]
    exact herr
  have hWitemsNil : ksWs.st.items = [] := by
    rw [hWitemsEq, hOitems, hitems]
  have hbaseleWs : ks.st.cur.i ≤ ksWs.st.cur.i := by
    have hskip := tinyContainerSkipWs_i_ge ksOpen
    have hOi' : ksOpen.st.cur.i = ks.st.cur.i + 1 := hOi
    have hWsI : ksWs.st.cur.i = (tinyContainerSkipWs ksOpen).st.cur.i := rfl
    omega
  have hresEqWs : ∀ x, tinyResidualOwned ksWs x = tinyResidualOwned ks x := by
    intro x
    unfold tinyResidualOwned
    rw [hWinv, hOinv, hWkc, hOkc]
  have hresWs : ∀ x, tinyResidualOwned ksWs x =
      tinyResidualOwned ks x + (slotIds ksWs.st.items).occurs x := by
    intro x
    rw [hresEqWs x, hWitemsNil]
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    rw [hz, Nat.add_zero]
  have hcapWs : 2 * ksWs.st.items.length ≤ ksWs.st.cur.i - ks.st.cur.i := by
    rw [hWitemsNil]
    simp
  have hevenWs : ∃ m, ksWs.st.items.length = 2 * m := by
    rw [hWitemsNil]
    exact ⟨0, rfl⟩
  have hfuelWs : ksWs.st.cur.n - ksWs.st.cur.i + 1 ≤ ksWs.st.cur.n + 1 := by
    have hpos := hkeyWs.tiny.posLe
    omega
  by_cases hempty : ksWs.st.cur.i < ksWs.st.cur.n ∧
      tinyContainerByte ksWs = 0x7D
  · rw [if_pos hempty]
    try dsimp only
    let ksClose := tinyContainerAdvance ksWs 1
    have hleClose : ksWs.st.cur.i + 1 ≤ ksWs.st.cur.n := by omega
    have hkeyClose : TinyKeyInvariant S m0 ksClose :=
      tinyContainerAdvance_invariant (k := 1) hkeyWs hleClose
    obtain ⟨hCmem, hCdoc, hCn, hCb, hCi, hCitems, hCcodes, hCinv,
      hCkc⟩ := tinyContainerAdvance_frame ksWs 1
    have hmemCloseBase : ksClose.st.mem = ks.st.mem :=
      hCmem.trans hWmemBase
    have hdocCloseBase : ksClose.st.doc = ks.st.doc :=
      hCdoc.trans hWdocBase
    have hcurNCloseBase : ksClose.st.cur.n = ks.st.cur.n :=
      hCn.trans hWcurNBase
    have hcurBCloseBase : ksClose.st.cur.bytes = ks.st.cur.bytes :=
      hCb.trans hWcurBBase
    have hcodesCloseBase : ksClose.st.codes = ks.st.codes :=
      hCcodes.trans hWcodesBase
    have herrClose : ksClose.st.inv.err = none := by
      have h1 : ksClose.st.inv = ksWs.st.inv := hCinv
      rw [h1]
      exact hWErr
    have hitemsClose : ksClose.st.items = [] := by
      rw [hCitems, hWitemsNil]
    have hresClose : ∀ x, tinyResidualOwned ksClose x =
        tinyResidualOwned ks x + (slotIds ksClose.st.items).occurs x := by
      intro x
      have h1 : tinyResidualOwned ksClose x = tinyResidualOwned ksWs x := by
        unfold tinyResidualOwned
        rw [hCinv, hCkc]
      rw [h1, hresWs x, hitemsClose, hWitemsNil]
    have hbaseIClose : ks.st.cur.i < ksClose.st.cur.i := by
      have hskip := tinyContainerSkipWs_i_ge ksOpen
      have hOi' : ksOpen.st.cur.i = ks.st.cur.i + 1 := hOi
      have hCi' : ksClose.st.cur.i = ksWs.st.cur.i + 1 := hCi
      omega
    cases hnew : ops.newDict ksClose [] with
    | mk r ksL =>
        cases r with
        | ok k =>
            try dsimp only
            simp only [tinyContainerEmptyResult]
            obtain ⟨outSlots, hcall, hden⟩ := hspec.newDict_ok
              (m0 := m0) (ks := ksClose) (ks' := ksL)
              (slots := []) (k := k) hkeyClose hitemsClose.symm hnew
            rcases hcall with ⟨hKF, hitemsLOut, hoccCont⟩
            rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL, hcodesL, hkcL⟩
            let ksFin := tinyContainerClearItems ksL
            have hkeyFin : TinyKeyInvariant S m0 ksFin :=
              tinyContainerClearItems_invariant hkeyL
            have hmemFinBase : ksFin.st.mem = ks.st.mem := by
              simpa [ksFin, tinyContainerClearItems] using
                (hmemL.trans hmemCloseBase)
            have hdocFinBase : ksFin.st.doc = ks.st.doc := by
              simpa [ksFin, tinyContainerClearItems] using
                (hdocL.trans hdocCloseBase)
            have hcurNFinBase : ksFin.st.cur.n = ks.st.cur.n := by
              have h1 : ksFin.st.cur.n = ksClose.st.cur.n := by
                refine congrArg TinyCursor.n ?_
                simpa [ksFin, tinyContainerClearItems] using hcurL
              rw [h1]
              exact hcurNCloseBase
            have hcurBFinBase : ksFin.st.cur.bytes = ks.st.cur.bytes := by
              have h1 : ksFin.st.cur.bytes = ksClose.st.cur.bytes := by
                refine congrArg TinyCursor.bytes ?_
                simpa [ksFin, tinyContainerClearItems] using hcurL
              rw [h1]
              exact hcurBCloseBase
            have hcodesFinBase : ksFin.st.codes = ks.st.codes := by
              simpa [ksFin, tinyContainerClearItems] using
                (hcodesL.trans hcodesCloseBase)
            have hitemsFin : ksFin.st.items = [] := by
              simp [ksFin, tinyContainerClearItems]
            have herrEqL : ksL.st.inv.err = ksClose.st.inv.err :=
              tinyDictFromRefsDenotes_newRef_err (S := S) (E := E)
                (s := ksClose.st.inv) (t := ksL.st.inv)
                (slots := []) (outSlots := outSlots) (k := k) hden
            have herrFin : ksFin.st.inv.err = none := by
              have h1 : ksFin.st.inv.err = ksL.st.inv.err := by
                simp [ksFin, tinyContainerClearItems]
              rw [h1, herrEqL, herrClose]
            obtain ⟨sp, houtSlots⟩ :=
              tinyDictFromRefsDenotes_newRef_split (S := S) (E := E) hden
            have htailNil : sp.tail = [] :=
              dictSlotSplit_tail_nil_of_even sp ⟨0, rfl⟩
            have hslotIdsOut : slotIds outSlots = [] := by
              rw [houtSlots]
              rw [slotIds_clearedSlots_local]
              rw [htailNil]
              rfl
            have hslot0 : ∀ x,
                (slotIds ([] : List (Option ObjId))).occurs x = 0 :=
              fun x => rfl
            have hkOcc : 0 < ksL.st.inv.owned.occurs k := by
              have hk := hoccCont k
              have hT : (slotIds outSlots).occurs k = 0 := by
                rw [hslotIdsOut]
                rfl
              rw [hslot0 k, hT] at hk
              have hif : (if k = k then (1 : Nat) else 0) = 1 := by simp
              rw [hif] at hk
              simp only [Nat.sub_zero, Nat.add_zero] at hk
              rw [hk]
              exact Nat.succ_pos _
            have hkMemL : k ∈ ksL.st.inv.owned :=
              mem_of_occurs_pos_local hkOcc
            have hkMemFin : k ∈ ksFin.st.inv.owned := by
              simpa [ksFin, tinyContainerClearItems] using hkMemL
            have hiFin : ks.st.cur.i < ksFin.st.cur.i := by
              have hcurFin : ksFin.st.cur = ksClose.st.cur := by
                simpa [ksFin, tinyContainerClearItems] using hcurL
              rw [hcurFin]
              exact hbaseIClose
            have hresFin : ∀ x, tinyResidualOwned ksFin x =
                tinyResidualOwned ks x + (if x = k then 1 else 0) := by
              intro x
              have hresL : tinyResidualOwned ksFin x =
                  tinyResidualOwned ksL x := by
                simp [tinyResidualOwned, ksFin, tinyContainerClearItems]
              rw [hresL]
              have hrc : ksClose.st.inv.owned.occurs x -
                  ksClose.kc.ids.occurs x =
                  tinyResidualOwned ks x + 0 := by
                have h := hresClose x
                unfold tinyResidualOwned at h
                have h0 : (slotIds ksClose.st.items).occurs x = 0 := by
                  rw [hitemsClose]
                  rfl
                rw [h0, Nat.add_zero] at h
                exact h
              have hT : (slotIds outSlots).occurs x = 0 := by
                rw [hslotIdsOut]
                rfl
              have hocc := hoccCont x
              rw [hslot0 x, hT] at hocc
              simp only [Nat.sub_zero, Nat.add_zero] at hocc
              have harith := tinyResidual_container_arith
                (tinyResidualOwned ks x)
                (ksClose.st.inv.owned.occurs x)
                (ksClose.kc.ids.occurs x) 0
                (if x = k then 1 else 0)
                (hkeyClose.cache.owned_bound x) hrc
              change (ksL.st.inv.owned.occurs x - ksL.kc.ids.occurs x) =
                tinyResidualOwned ks x + (if x = k then 1 else 0)
              rw [hocc, hkcL]
              simpa only [Nat.sub_zero] using harith
            refine ⟨?_, ?_⟩
            · intro oo hoo
              have hoEq : oo = k := by
                injection hoo with h
                exact h.symm
              subst oo
              exact tinyOkPost_assemble hkeyFin hmemFinBase hdocFinBase
                hcurNFinBase hcurBFinBase hitemsFin hcodesFinBase herrFin
                hkMemFin hiFin hkeyFin.tiny.posLe hresFin
            · intro e he
              cases he
        | error f =>
            try dsimp only
            simp only [tinyContainerEmptyResult]
            obtain ⟨hf, hKF, outSlots, hitemsLO, hden⟩ :=
              hspec.newDict_err (m0 := m0) (ks := ksClose)
                (ks' := ksL) (slots := []) (f := f)
                hkeyClose hitemsClose.symm hnew
            rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL, hcodesL, hkcL⟩
            have hmemKBase : ksL.st.mem = ks.st.mem :=
              hmemL.trans hmemCloseBase
            have hdocKBase : ksL.st.doc = ks.st.doc :=
              hdocL.trans hdocCloseBase
            have hcurNKBase : ksL.st.cur.n = ks.st.cur.n := by
              have h1 : ksL.st.cur.n = ksClose.st.cur.n := by
                rw [← hcurL]
              rw [h1]
              exact hcurNCloseBase
            have hcurBKBase : ksL.st.cur.bytes = ks.st.cur.bytes := by
              have h1 : ksL.st.cur.bytes = ksClose.st.cur.bytes := by
                rw [← hcurL]
              rw [h1]
              exact hcurBCloseBase
            have hcodesKBase : ksL.st.codes = ks.st.codes :=
              hcodesL.trans hcodesCloseBase
            have hsub := tinyDictFromRefsDenotes_null_sub_slots
              (S := S) (E := E) (m0 := m0) (ksC := ksClose)
              hkeyClose rfl hitemsClose hden
            have hresK : ∀ x, tinyResidualOwned ksL x =
                tinyResidualOwned ks x +
                  (slotIds ksL.st.items).occurs x := by
              intro x
              have hsubX := hsub x
              have hcombL := hkeyL.combined x
              rw [hitemsLO] at hcombL
              have h0 : (slotIds ([] : List (Option ObjId))).occurs x = 0 :=
                rfl
              have h0close : (slotIds ksClose.st.items).occurs x = 0 := by
                rw [hitemsClose]
                rfl
              have hresCU : tinyResidualOwned ksClose x =
                  tinyResidualOwned ks x := by
                have h := hresClose x
                rw [h0close, Nat.add_zero] at h
                exact h
              have hOLeq : ksL.st.inv.owned.occurs x =
                  ksClose.st.inv.owned.occurs x +
                    (slotIds outSlots).occurs x := by
                rw [h0, Nat.sub_zero] at hsubX
                omega
              have hR : ksClose.st.inv.owned.occurs x -
                  ksClose.kc.ids.occurs x =
                  tinyResidualOwned ks x + 0 := by
                change tinyResidualOwned ksClose x =
                  tinyResidualOwned ks x + 0
                rw [hresCU, Nat.add_zero]
              have harith := tinyResidual_container_arith
                (tinyResidualOwned ks x)
                (ksClose.st.inv.owned.occurs x)
                (ksClose.kc.ids.occurs x) 0
                ((slotIds outSlots).occurs x)
                (hkeyClose.cache.owned_bound x) hR
              change (ksL.st.inv.owned.occurs x - ksL.kc.ids.occurs x) =
                tinyResidualOwned ks x + (slotIds ksL.st.items).occurs x
              rw [hOLeq, hkcL, hitemsLO]
              simpa only [Nat.sub_zero] using harith
            have herrRefsL : ksL.st.inv.errRefs = [] :=
              tinyDictFromRefsDenotes_null_errRefs_nil
                (S := S) (E := E) (s := ksClose.st.inv)
                (t := ksL.st.inv) (slots := [])
                (outSlots := outSlots) hden
            have houtNil : outSlots = [] :=
              tinyDictFromRefsDenotes_null_empty (S := S) (E := E) hden
            have hitemsK : ksL.st.items = [] := hitemsLO.trans houtNil
            have hresKEq : ∀ x, tinyResidualOwned ksL x =
                tinyResidualOwned ks x := by
              intro x
              have h := hresK x
              have hz : (slotIds ksL.st.items).occurs x = 0 := by
                rw [hitemsK]
                rfl
              rw [hz, Nat.add_zero] at h
              exact h
            have hshape : (TinySourceError.fail f) = .fallback ∨
                ∃ ff : Fail, TinySourceError.fail f = .fail ff :=
              Or.inr ⟨f, rfl⟩
            refine ⟨?_, ?_⟩
            · intro oo hoo
              cases hoo
            · intro e he
              have heq : e = .fail f := by
                injection he with h
                exact h.symm
              subst e
              exact tinyErrPost_assemble hkeyL hmemKBase hdocKBase
                hcurNKBase hcurBKBase hitemsK hcodesKBase hresKEq
                herrRefsL hshape
  · rw [if_neg hempty]
    try dsimp only
    have hloop := tinyObjectLoop_contract (S := S) (m0 := m0) (E := E)
      (ops := ops) hspec value stringKey hvalue hstring ks hn
    exact hloop (ksWs.st.cur.n + 1) ksWs hkeyWs hWmemBase hWdocBase
      hWcurNBase hWcurBBase hWcodesBase hWErr hbaseleWs hkeyWs.tiny.posLe
      hresWs hevenWs hcapWs hfuelWs

#print axioms tinyRecursiveFrame_contract
#print axioms tinyArrayStep_contract
#print axioms tinyObjectStep_contract

end Zjson.MemoryBridge
