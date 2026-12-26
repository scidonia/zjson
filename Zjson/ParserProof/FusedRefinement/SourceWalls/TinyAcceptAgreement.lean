/-
# Source tiny-builder value agreement

The shipped bounded tiny builder (`TinyRunClosure`) constructs CPython objects
through `shippedTinyConstructorOps`.  This module gives those constructed
objects a value denotation over the CPython heap (`TinyValueDenotes`, typed
through the parser's `ParserValueDenotes`), records the accepted-value grammar
of `ModelFused.tinyAccept` (`TinyAcceptGrammar`), and reduces universal
agreement over `ModelFused.tinyAccept`'s accepting domain to the per-method
value contract `TinyValueFuelValueSpec`.

The reduction is exact and sorry-free.  The literal, string and number branches
(`tinyValueFuel_literal_branch`, `tinyValueFuel_string_branch`,
`tinyValueFuel_number_branch`) are discharged for the shipped `Tiny.literal`,
`Tiny.string` and `Tiny.number` method bodies, including the singleton, string
and signed/unsigned/float number object denotations and their concrete
witnesses; the empty-array and empty-object container bodies are discharged
(`tinyValueFuel_array_empty_branch`, `tinyValueFuel_object_empty_branch`), and
the general array branch is discharged (`tinyValueFuel_array_branch`) over
general nonempty `TinyElemsAt` derivations, including recursive child
value/fuel contracts, heap-cell preservation, list-cell denotation and concrete
nonempty array witnesses.  The keyed `Tiny.string(true)` cache hit/miss branch
is discharged (`tinyStringStep_keyed_branch`) with cache-content and
eviction-aware heap preservation, including concrete ASCII and Unicode keyed
string witnesses and `TinyHeapPreserved` for cache stores and fresh-alloc-plus-
store (`TinyHeapPreserved.of_keyCacheStore`,
`TinyHeapPreserved.of_allocFreshAndKeyCacheStore`).  The general object branch
is discharged (`tinyValueFuel_object_branch`) over general `TinyMembersAt`
induction, dict dedup/upsert denotation and outer-loop heap preservation,
including concrete nonempty object accepting witnesses; all five shipped
`Tiny` method branches are therefore discharged, so `TinyValueFuelValueSpec`
holds at every fuel (`tinyValueFuelValueSpec`) and the unconditional shipped
tiny-builder agreement (`shippedTiny_tinyAccept_agreement`) follows over
`ModelFused.tinyAccept`'s accepting domain without a Z0 `Program` claim.  The
branch obligations carry the source document
bound (`bs.length ≤ tinyBoundBytes`) needed by the shipped method contracts and
the predecessor-fuel adequacy `fuel + i ≥ bs.length` needed by container
recursion.  The model grammar derivation, the grammar span bounds,
and the source run/skip composition are proved here.  The shipped number digit,
fraction and exponent loops are bridged to the model scans
(`tinyNumberDigitLoop_scanMantGo`, `tinyNumberDigitLoop_scanFracGo`,
`tinyNumberExpLoop_scanExpGo`), and the finish/step connection aligns the model
`tinyNumber` result with the shipped signed, unsigned and float constructors.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinyRunClosure
import Zjson.MemoryBridge.BuilderSourceWalls.TinyAcceptGrammar
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserNumberSource
import Zjson.ParserProof.ModelFused.StringLaws

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.ModelFused

/-! ## The synthetic receiver for tiny-builder objects -/

/-- A parser receiver state carrying the tiny builder's invocation heap.  The
tiny builder constructs its value graph in the invocation heap; the synthetic
receiver state only supplies the `ParserValueDenotes` interface, with no stack,
frames, pending failure, or key cache. -/
def tinyInvState (inv : Invocation) : FusedDomState :=
  { base :=
      { refs := { inv := inv, cache := [], stack := [], root := none }
        stackCap := 0
        onHeap := false
        frames := []
        pending := none
        scratch := ScratchState.empty
        keyCache := none
        cacheEnabled := false }
    stackPtr := none
    cachePtr := none
    cacheElemSize := 0 }

/-- The value denotation of a CPython object id in a tiny-builder invocation
heap: the exact parser value relation over the synthetic receiver state. -/
def TinyValueDenotes (S : Singletons) (inv : Invocation) (o : ObjId)
    (v : Value) : Prop :=
  ParserValueDenotes S Mem.empty (tinyInvState inv) (some o) v

/-- Transport a `TinyValueDenotes` fact across an invocation whose lookup keeps
every already-present cell's object image. -/
theorem TinyValueDenotes.transport {S : Singletons} {inv inv' : Invocation}
    {o : ObjId} {v : Value}
    (hlook : ∀ (x : ObjId) (c : HeapObject),
      inv.heap.lookup x = some c →
        ∃ c' : HeapObject, inv'.heap.lookup x = some c' ∧ c'.obj = c.obj)
    (h : TinyValueDenotes S inv o v) :
    TinyValueDenotes S inv' o v := by
  unfold TinyValueDenotes at h ⊢
  exact ParserValueDenotes.transport_heap_some
    (S := S) (m := Mem.empty) (m' := Mem.empty)
    (st := tinyInvState inv) (st' := tinyInvState inv')
    (slot := some o) (v := v)
    (by intro x c hc; exact hlook x c hc)
    (by intro h; cases h) h
/-- The total modelled references a cell holds in a tiny-builder state: heap
child edges plus owned occurrences. -/
def TinyCellRefs (ks : TinyKeyClientState) (x : ObjId) : Nat :=
  ks.st.inv.heap.edgeCount x + ks.st.inv.owned.occurs x

/-- A cell already has at least two modelled references, so no single release
or cache eviction can drop it from the heap. -/
def TinyCellProtected (ks : TinyKeyClientState) (x : ObjId) : Prop :=
  x ∉ ks.kc.ids ∨ 2 ≤ TinyCellRefs ks x

private theorem slotIds_map_some (l : List ObjId) :
    slotIds (List.map some l) = l := by
  unfold slotIds
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.filterMap_cons, id]
      rw [ih]

/-- Strong all-cell preservation: every pre-existing heap cell survives with
the same payload object. -/
def TinyHeapCellPreserved (inv inv' : Invocation) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    inv.heap.lookup x = some c →
      ∃ c' : HeapObject, inv'.heap.lookup x = some c' ∧ c'.obj = c.obj

theorem TinyHeapCellPreserved.refl (inv : Invocation) :
    TinyHeapCellPreserved inv inv := by
  intro x c h
  exact ⟨c, h, rfl⟩

theorem TinyHeapCellPreserved.trans {inv₁ inv₂ inv₃ : Invocation}
    (h₁₂ : TinyHeapCellPreserved inv₁ inv₂)
    (h₂₃ : TinyHeapCellPreserved inv₂ inv₃) :
    TinyHeapCellPreserved inv₁ inv₃ := by
  intro x c h
  rcases h₁₂ x c h with ⟨c₂, h₂, ho₂⟩
  rcases h₂₃ x c₂ h₂ with ⟨c₃, h₃, ho₃⟩
  exact ⟨c₃, h₃, ho₃.trans ho₂⟩

/-- Eviction-aware heap preservation: every pre-existing heap cell survives
with the same payload object unless it was a cache-only cell with at most one
modelled reference; cache additions are fresh, cached cells keep their
reference strength, and old heap ids below the fresh-object frontier cannot be
resurrected.  The extra invariants make preservation transitive. -/
structure TinyHeapPreserved (ks ks' : TinyKeyClientState) : Prop where
  cell : ∀ (x : ObjId) (c : HeapObject),
    ks.st.inv.heap.lookup x = some c →
      ks'.st.inv.heap.lookup x = none ∨
      (∃ c' : HeapObject,
        ks'.st.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
  del_cache : ∀ (x : ObjId) (c : HeapObject),
    ks.st.inv.heap.lookup x = some c →
      ks'.st.inv.heap.lookup x = none →
      x ∈ ks.kc.ids ∧ TinyCellRefs ks x ≤ 1
  cacheFresh : ∀ x : ObjId,
    x ∈ ks'.kc.ids → x ∈ ks.kc.ids ∨ ks.st.inv.heap.lookup x = none
  cacheRefs : ∀ x : ObjId,
    x ∈ ks.kc.ids → 2 ≤ TinyCellRefs ks x → x ∈ ks'.kc.ids →
      2 ≤ TinyCellRefs ks' x
  freshMono : freshObjId ks.st.inv ≤ freshObjId ks'.st.inv
  absentBelow : ∀ x : ObjId,
    x < freshObjId ks.st.inv → ks.st.inv.heap.lookup x = none →
      ks'.st.inv.heap.lookup x = none

theorem TinyHeapPreserved.refl (ks : TinyKeyClientState) :
    TinyHeapPreserved ks ks where
  cell := fun x c h => Or.inr ⟨c, h, rfl⟩
  del_cache := fun x c h hnone => by
    rw [h] at hnone
    cases hnone
  cacheFresh := fun x h => Or.inl h
  cacheRefs := fun x _ h _ => h
  freshMono := Nat.le_refl _
  absentBelow := fun x _ h => h

theorem TinyHeapPreserved.of_cells {ks ks' : TinyKeyClientState}
    (h : TinyHeapCellPreserved ks.st.inv ks'.st.inv)
    (hkc : ks'.kc = ks.kc)
    (hrefs : ∀ x : ObjId, TinyCellRefs ks x ≤ TinyCellRefs ks' x)
    (hfresh : freshObjId ks.st.inv ≤ freshObjId ks'.st.inv)
    (habsent : ∀ x : ObjId,
      x < freshObjId ks.st.inv → ks.st.inv.heap.lookup x = none →
        ks'.st.inv.heap.lookup x = none) :
    TinyHeapPreserved ks ks' where
  cell := fun x c hc => Or.inr (h x c hc)
  del_cache := fun x c hc hnone => by
    rcases h x c hc with ⟨c', h', -⟩
    rw [hnone] at h'
    cases h'
  cacheFresh := fun x hx => Or.inl (by rw [hkc] at hx; exact hx)
  cacheRefs := fun x hx1 hge hx2 => by
    have hle := hrefs x
    omega
  freshMono := hfresh
  absentBelow := habsent

theorem TinyHeapPreserved.congr_input {ks₁ ks₂ ks' : TinyKeyClientState}
    (hinv : ks₁.st.inv = ks₂.st.inv) (hkc : ks₁.kc = ks₂.kc)
    (h : TinyHeapPreserved ks₁ ks') :
    TinyHeapPreserved ks₂ ks' where
  cell := fun x c hc => h.cell x c (by simpa [hinv] using hc)
  del_cache := fun x c hc hnone => by
    have hc1 : ks₁.st.inv.heap.lookup x = some c := by simpa [hinv] using hc
    have hdel := h.del_cache x c hc1 hnone
    exact ⟨by simpa [← hkc] using hdel.1,
      by simpa [TinyCellRefs, hinv] using hdel.2⟩
  cacheFresh := fun x hx => by
    rcases h.cacheFresh x hx with hx₁ | hnone
    · exact Or.inl (by simpa [hkc] using hx₁)
    · exact Or.inr (by simpa [hinv] using hnone)
  cacheRefs := fun x hx₁ hge hx₂ => by
    have hx₁' : x ∈ ks₁.kc.ids := by simpa [← hkc] using hx₁
    have hge' : 2 ≤ TinyCellRefs ks₁ x := by
      simpa [TinyCellRefs, ← hinv] using hge
    exact h.cacheRefs x hx₁' hge' hx₂
  freshMono := by
    have h := h.freshMono
    simpa [← hinv] using h
  absentBelow := fun x hlt hnone => by
    have hlt₁ : x < freshObjId ks₁.st.inv := by simpa [← hinv] using hlt
    have hnone₁ : ks₁.st.inv.heap.lookup x = none := by
      simpa [← hinv] using hnone
    exact h.absentBelow x hlt₁ hnone₁

theorem TinyHeapPreserved.congr_output {ks ks₁' ks₂' : TinyKeyClientState}
    (hinv : ks₁'.st.inv = ks₂'.st.inv) (hids : ks₁'.kc.ids = ks₂'.kc.ids)
    (h : TinyHeapPreserved ks ks₁') :
    TinyHeapPreserved ks ks₂' where
  cell := fun x c hc => by
    rcases h.cell x c hc with hnone | hsame
    · exact Or.inl (by rw [← hinv]; exact hnone)
    · rcases hsame with ⟨c', h', ho⟩
      exact Or.inr ⟨c', by rw [← hinv]; exact h', ho⟩
  del_cache := fun x c hc hnone =>
    h.del_cache x c hc (by rw [hinv]; exact hnone)
  cacheFresh := fun x hx => by
    have hx' : x ∈ ks₁'.kc.ids := by rw [hids]; exact hx
    rcases h.cacheFresh x hx' with hx₁ | hnone
    · exact Or.inl hx₁
    · exact Or.inr hnone
  cacheRefs := fun x hx₁ hge hx₂ => by
    have hx₂' : x ∈ ks₁'.kc.ids := by rw [hids]; exact hx₂
    have h := h.cacheRefs x hx₁ hge hx₂'
    simpa [TinyCellRefs, hinv] using h
  freshMono := by
    have h := h.freshMono
    simpa [hinv] using h
  absentBelow := fun x hlt hnone => by
    have h := h.absentBelow x hlt hnone
    simpa [hinv] using h

theorem TinyHeapPreserved.trans {ks₁ ks₂ ks₃ : TinyKeyClientState}
    (h₁₂ : TinyHeapPreserved ks₁ ks₂)
    (h₂₃ : TinyHeapPreserved ks₂ ks₃)
    (hcacheLive : ∀ x : ObjId, x ∈ ks₁.kc.ids →
      ks₁.st.inv.heap.lookup x ≠ none) :
    TinyHeapPreserved ks₁ ks₃ where
  cell := by
    intro x c hc
    rcases h₁₂.cell x c hc with hnone | ⟨c₂, h₂, ho₂⟩
    · have hlt : x < freshObjId ks₁.st.inv :=
        tinyFreshObjId_gt (List.mem_map_of_mem (f := fun p => p.1)
          (Heap.mem_of_lookup hc))
      have hlt₂ : x < freshObjId ks₂.st.inv :=
        Nat.lt_of_lt_of_le hlt h₁₂.freshMono
      exact Or.inl (h₂₃.absentBelow x hlt₂ hnone)
    · rcases h₂₃.cell x c₂ h₂ with hnone₂ | ⟨c₃, h₃, ho₃⟩
      · exact Or.inl hnone₂
      · exact Or.inr ⟨c₃, h₃, ho₃.trans ho₂⟩
  del_cache := by
    intro x c hc hnone₃
    rcases h₁₂.cell x c hc with hnone₁ | ⟨c₂, h₂, -⟩
    · exact h₁₂.del_cache x c hc hnone₁
    · have hdel₂ := h₂₃.del_cache x c₂ h₂ hnone₃
      rcases h₁₂.cacheFresh x hdel₂.1 with hx₁ | hnone₁'
      · have href1 : TinyCellRefs ks₁ x ≤ 1 := by
          by_cases hle : TinyCellRefs ks₁ x ≤ 1
          · exact hle
          · exfalso
            have hge : 2 ≤ TinyCellRefs ks₁ x := by omega
            have hge₂ := h₁₂.cacheRefs x hx₁ hge hdel₂.1
            omega
        exact ⟨hx₁, href1⟩
      · rw [hc] at hnone₁'
        cases hnone₁'
  cacheFresh := by
    intro x hx₃
    by_cases hnone₁ : ks₁.st.inv.heap.lookup x = none
    · exact Or.inr hnone₁
    · cases h₁ : ks₁.st.inv.heap.lookup x with
      | none => exact Or.inr rfl
      | some c =>
          rcases h₁₂.cell x c h₁ with hnone₂ | ⟨c₂, h₂, -⟩
          · exact Or.inl (h₁₂.del_cache x c h₁ hnone₂).1
          · rcases h₂₃.cacheFresh x hx₃ with hx₂ | hnone₂'
            · rcases h₁₂.cacheFresh x hx₂ with hx₁ | hnone₁'
              · exact Or.inl hx₁
              · rw [h₁] at hnone₁'
                cases hnone₁'
            · rw [h₂] at hnone₂'
              cases hnone₂'
  cacheRefs := by
    intro x hx₁ hge₁ hx₃
    have hpre : ∃ c, ks₁.st.inv.heap.lookup x = some c := by
      cases h : ks₁.st.inv.heap.lookup x with
      | some c => exact ⟨c, rfl⟩
      | none => exact absurd h (hcacheLive x hx₁)
    rcases hpre with ⟨c₁, h₁⟩
    rcases h₁₂.cell x c₁ h₁ with hnone₂ | ⟨c₂, h₂, -⟩
    · have hdel := h₁₂.del_cache x c₁ h₁ hnone₂
      omega
    · have hx₂ : x ∈ ks₂.kc.ids := by
        rcases h₂₃.cacheFresh x hx₃ with hx₂ | hnone₂'
        · exact hx₂
        · rw [h₂] at hnone₂'
          cases hnone₂'
      have hge₂ := h₁₂.cacheRefs x hx₁ hge₁ hx₂
      exact h₂₃.cacheRefs x hx₂ hge₂ hx₃
  freshMono := Nat.le_trans h₁₂.freshMono h₂₃.freshMono
  absentBelow := by
    intro x hlt₁ hnone₁
    have hnone₂ := h₁₂.absentBelow x hlt₁ hnone₁
    have hlt₂ : x < freshObjId ks₂.st.inv :=
      Nat.lt_of_lt_of_le hlt₁ h₁₂.freshMono
    exact h₂₃.absentBelow x hlt₂ hnone₂

theorem TinyHeapPreserved.cell_preserved {ks ks' : TinyKeyClientState}
    (hpres : TinyHeapPreserved ks ks') {x : ObjId} {c : HeapObject}
    (hlook : ks.st.inv.heap.lookup x = some c)
    (hprot : TinyCellProtected ks x) :
    ∃ c' : HeapObject, ks'.st.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  rcases hpres.cell x c hlook with hnone | hsame
  · have hdel := hpres.del_cache x c hlook hnone
    rcases hprot with hnot | hge
    · exact absurd hdel.1 hnot
    · omega
  · exact hsame

theorem TinyHeapPreserved.live_cell {ks ks' : TinyKeyClientState}
    (hpres : TinyHeapPreserved ks ks') {x : ObjId} {c : HeapObject}
    (hlook : ks.st.inv.heap.lookup x = some c)
    (hlive : ks'.st.inv.heap.live x = true) :
    ∃ c' : HeapObject, ks'.st.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  rcases hpres.cell x c hlook with hnone | hsame
  · unfold Heap.live at hlive
    rw [hnone] at hlive
    cases hlive
  · exact hsame

/-- A value result cell is either fresh in the input heap or one of the pinned
immortal singletons. -/
def TinyResultRoot (ks : TinyKeyClientState) (o : ObjId) : Prop :=
  ks.st.inv.heap.lookup o = none ∨
    o = tinySingletons.none ∨ o = tinySingletons.true ∨
    o = tinySingletons.false

/-- A keyed-string result cell is a value-rooted cell or an existing cached key
cell. -/
def TinyKeyRoot (ks : TinyKeyClientState) (o : ObjId) : Prop :=
  TinyResultRoot ks o ∨ o ∈ ks.kc.ids

/-- The keyed `Tiny.string(true)` postcondition: method shape, eviction-aware
heap preservation, cache-content preservation, and key-root provenance. -/
def TinyKeyedStringPost (S : Singletons) (m0 : Mem)
    (ks : TinyKeyClientState) (o : ObjId) (ks' : TinyKeyClientState) : Prop :=
  TinyMethodOkPost S m0 ks o ks' ∧
    TinyHeapPreserved ks ks' ∧
    (TinyKeyCacheContent ks.kc ks.st.inv →
      TinyKeyCacheContent ks'.kc ks'.st.inv) ∧
    TinyKeyRoot ks o

/-- The strengthened per-value postcondition: the source recursion leaves the
key-cache client state in the shipped method post shape, preserves pre-existing
value cells under eviction-aware heap preservation, preserves the key-cache
bytes-to-code-points content relation whenever it holds on the input, and roots
the result cell in the input heap/cache/singletons. -/
def TinyValuePost (S : Singletons) (m0 : Mem) (ks : TinyKeyClientState)
    (o : ObjId) (ks' : TinyKeyClientState) : Prop :=
  TinyMethodOkPost S m0 ks o ks' ∧
    TinyHeapPreserved ks ks' ∧
    (TinyKeyCacheContent ks.kc ks.st.inv →
      TinyKeyCacheContent ks'.kc ks'.st.inv) ∧
    TinyResultRoot ks o

private theorem Heap.lookup_modify_of_none (h : Heap) (o : ObjId)
    (f : HeapObject → HeapObject) (x : ObjId) (hn : h.lookup x = none) :
    (h.modify o f).lookup x = none := by
  by_cases hx : x = o
  · subst hx
    rw [Heap.lookup_modify_self, hn]
    rfl
  · rw [Heap.lookup_modify_of_ne _ _ _ hx, hn]

private theorem Heap.lookup_dropEdge_of_none (h : Heap) (o x : ObjId)
    (hn : h.lookup x = none) : (h.dropEdge o).lookup x = none := by
  unfold Heap.dropEdge
  cases hl : h.lookup o with
  | none => exact hn
  | some e =>
      simp only [hl]
      by_cases himm : e.immortal = true
      · simp only [himm, if_true]
        exact hn
      · simp only [himm, Bool.false_eq_true, if_false]
        by_cases hle : e.refcnt ≤ 1
        · simp only [hle, if_true]
          have hne : x ≠ o := by
            intro hxo
            subst hxo
            rw [hl] at hn
            cases hn
          rw [Heap.lookup_eraseId_of_ne _ hne, hn]
        · simp only [hle, if_false]
          unfold Heap.decRef
          exact Heap.lookup_modify_of_none _ _ _ _ hn

private theorem foldlMax_append_singleton (l : List Nat) (acc y : Nat) :
    (l ++ [y]).foldl (fun a b => Nat.max a b) acc =
      Nat.max (l.foldl (fun a b => Nat.max a b) acc) y := by
  simp [List.foldl_append]

private theorem freshObjId_alloc_fresh_eq (s : Invocation) (obj : PyObject) :
    freshObjId (s.alloc (freshObjId s) obj) = freshObjId s + 1 := by
  unfold freshObjId Invocation.alloc Heap.objects
  dsimp only
  simp only [List.map_append, List.map_cons, List.map_nil,
    List.foldl_append, List.foldl_cons, List.foldl_nil, Prod.fst]
  let M := List.foldl (fun a b => Nat.max a b) 0
    (List.map (fun e => e.1) s.heap)
  change Nat.max M (Nat.succ M) + 1 = M + 1 + 1
  have hmax : M.max (Nat.succ M) = Nat.succ M :=
    Nat.max_eq_right (Nat.le_succ M)
  rw [hmax]

private theorem freshObjId_eq_of_heap_eq {s t : Invocation}
    (h : s.heap = t.heap) : freshObjId s = freshObjId t := by
  simp [freshObjId, h]

private theorem freshObjId_eq_of_objects_eq {s t : Invocation}
    (h : s.heap.objects = t.heap.objects) : freshObjId s = freshObjId t := by
  simp [freshObjId, h]

private theorem retainCachedModel_objects_eq (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).heap.objects = s.heap.objects := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => rfl
  | some e =>
      simp only [hl]
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp [himm, Invocation.acquire, Heap.incRef, Heap.objects_modify]

private theorem retainCachedModel_lookup_none (s : Invocation) (o x : ObjId)
    (hn : s.heap.lookup x = none) :
    (s.retainCachedModel o).heap.lookup x = none := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => exact hn
  | some e =>
      simp only [hl]
      by_cases himm : e.immortal = true
      · rw [if_pos himm]; exact hn
      · rw [if_neg himm]
        unfold Invocation.acquire Heap.incRef
        exact Heap.lookup_modify_of_none _ _ _ _ hn

private theorem retainCachedModel_refs (s : Invocation) (o x : ObjId) :
    s.heap.edgeCount x + s.owned.occurs x ≤
      (s.retainCachedModel o).heap.edgeCount x +
        (s.retainCachedModel o).owned.occurs x := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => exact Nat.le_refl _
  | some e =>
      simp only [hl]
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        change s.heap.edgeCount x + s.owned.occurs x ≤
          s.heap.edgeCount x + (o :: s.owned).occurs x
        rw [List.occurs_cons]
        omega
      · rw [if_neg himm]
        change s.heap.edgeCount x + s.owned.occurs x ≤
          (s.acquire o).heap.edgeCount x + (s.acquire o).owned.occurs x
        unfold Invocation.acquire Heap.incRef
        rw [Heap.edgeCount_modify_of_obj
          (f := fun e => { e with refcnt := e.refcnt + 1 }) (fun e => rfl)]
        change _ ≤ s.heap.edgeCount x + (o :: s.owned).occurs x
        rw [List.occurs_cons]
        omega

private theorem alloc_fresh_refs (s : Invocation) (obj : PyObject)
    (hch : obj.children = []) (x : ObjId) :
    s.heap.edgeCount x + s.owned.occurs x ≤
      (s.alloc (freshObjId s) obj).heap.edgeCount x +
        (s.alloc (freshObjId s) obj).owned.occurs x := by
  unfold Invocation.alloc
  have hedge : (s.heap ++
      [(freshObjId s, ({ obj := obj, refcnt := 1, immortal := false } : HeapObject))]).edgeCount x =
      s.heap.edgeCount x := by
    unfold Heap.edgeCount
    rw [List.map_append]
    simp [hch]
  change s.heap.edgeCount x + s.owned.occurs x ≤
    (s.heap ++ _).edgeCount x + (freshObjId s :: s.owned).occurs x
  rw [hedge, List.occurs_cons]
  omega

theorem TinyHeapPreserved.of_same_heap {ks ks' : TinyKeyClientState}
    (hheap : ks'.st.inv.heap = ks.st.inv.heap)
    (hown : ks'.st.inv.owned = ks.st.inv.owned)
    (hids : ks'.kc.ids = ks.kc.ids) :
    TinyHeapPreserved ks ks' where
  cell := by
    intro x c h
    exact Or.inr ⟨c, by rw [hheap]; exact h, rfl⟩
  del_cache := by
    intro x c h hnone
    rw [hheap] at hnone
    rw [h] at hnone
    cases hnone
  cacheFresh := by
    intro x hx
    exact Or.inl (by rw [← hids]; exact hx)
  cacheRefs := by
    intro x hx₁ hge hx₂
    unfold TinyCellRefs at hge ⊢
    rw [hheap, hown]
    exact hge
  freshMono := by
    unfold freshObjId
    rw [hheap]
    exact Nat.le_refl _
  absentBelow := by
    intro x _ hnone
    rw [hheap]
    exact hnone

theorem TinyHeapPreserved.of_same_inv {ks ks' : TinyKeyClientState}
    (hinv : ks'.st.inv = ks.st.inv)
    (hids : ks'.kc.ids = ks.kc.ids) :
    TinyHeapPreserved ks ks' :=
  TinyHeapPreserved.of_same_heap
    (by rw [hinv]) (by rw [hinv]) hids

private theorem heap_lookup_ne_none_of_live {h : Heap} {x : ObjId}
    (hlive : h.live x = true) : h.lookup x ≠ none := by
  unfold Heap.live at hlive
  cases hl : h.lookup x with
  | none => rw [hl] at hlive; cases hlive
  | some c => simp [hl]

private theorem TinyCellProtected.of_edge {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {parent child : ObjId} {c : HeapObject}
    (hlook : ks.st.inv.heap.lookup parent = some c)
    (hchild : child ∈ c.obj.children) : TinyCellProtected ks child := by
  by_cases hkc : child ∈ ks.kc.ids
  · right
    have howned : 1 ≤ ks.st.inv.owned.occurs child := by
      have hc := hinv.combined child
      have hpos := List.occurs_pos_of_mem hkc
      omega
    have hedge : 1 ≤ ks.st.inv.heap.edgeCount child :=
      Heap.edgeCount_pos_of_mem_child (Heap.mem_of_lookup hlook) hchild
    unfold TinyCellRefs
    omega
  · exact Or.inl hkc

private theorem ParserValueDenotes.transport_tinyHeap
    {S : Singletons} {m0 : Mem} {m : Mem}
    {ks ks' : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hpres : TinyHeapPreserved ks ks')
    {slot : Option ObjId} {v : Value}
    (hprot : ∀ o : ObjId, slot = some o → TinyCellProtected ks o)
    (h : ParserValueDenotes S m (tinyInvState ks.st.inv) slot v) :
    ParserValueDenotes S m (tinyInvState ks'.st.inv) slot v :=
  ParserValueDenotes.transport_heap_on
    (S := S) (m := m) (m' := m)
    (st := tinyInvState ks.st.inv) (st' := tinyInvState ks'.st.inv)
    (P := fun x => TinyCellProtected ks x)
    (fun x c hc hx =>
      TinyHeapPreserved.cell_preserved hpres hc hx)
    (fun x c y hc hx hy =>
      TinyCellProtected.of_edge hinv hc hy)
    rfl hprot h

private theorem ParserValuesDenote.transport_tinyHeap
    {S : Singletons} {m0 : Mem} {m : Mem}
    {ks ks' : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hpres : TinyHeapPreserved ks ks')
    {ids : List ObjId} {vs : List Value}
    (hprot : ∀ id ∈ ids, TinyCellProtected ks id)
    (h : ParserValuesDenote S m (tinyInvState ks.st.inv) ids vs) :
    ParserValuesDenote S m (tinyInvState ks'.st.inv) ids vs :=
  ParserValuesDenote.transport_heap_on
    (S := S) (m := m) (m' := m)
    (st := tinyInvState ks.st.inv) (st' := tinyInvState ks'.st.inv)
    (P := fun x => TinyCellProtected ks x)
    (fun x c hc hx =>
      TinyHeapPreserved.cell_preserved hpres hc hx)
    (fun x c y hc hx hy =>
      TinyCellProtected.of_edge hinv hc hy)
    rfl hprot h

private theorem ParserObjectEntriesDenote.transport_tinyHeap
    {S : Singletons} {m0 : Mem} {m : Mem}
    {ks ks' : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hpres : TinyHeapPreserved ks ks')
    {entries : List (ObjId × ObjId)}
    {members : List (List Nat × Value)}
    (hprot : ∀ p ∈ entries,
      TinyCellProtected ks p.1 ∧ TinyCellProtected ks p.2)
    (h : ParserObjectEntriesDenote S m (tinyInvState ks.st.inv) entries members) :
    ParserObjectEntriesDenote S m (tinyInvState ks'.st.inv) entries members :=
  ParserObjectEntriesDenote.transport_heap_on
    (S := S) (m := m) (m' := m)
    (st := tinyInvState ks.st.inv) (st' := tinyInvState ks'.st.inv)
    (P := fun x => TinyCellProtected ks x)
    (fun x c hc hx =>
      TinyHeapPreserved.cell_preserved hpres hc hx)
    (fun x c y hc hx hy =>
      TinyCellProtected.of_edge hinv hc hy)
    rfl hprot h

private theorem mem_kc_ids_of_single {kc : GlobalKeyCache} {b : Nat} {obj : ObjId}
    (hlen : kc.single.length = keyCacheSingleLen) (hb : b < keyCacheSingleLen)
    (hget : kc.single.getD b none = some obj) : obj ∈ kc.ids := by
  have hbi : b < kc.single.length := by rw [hlen]; exact hb
  have hget' := hget
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi] at hget'
  simp only [Option.getD_some] at hget'
  have hmem : some obj ∈ kc.single := by
    rw [← hget']
    exact List.getElem_mem hbi
  unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
  exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr
    ⟨some obj, hmem, rfl⟩))

private theorem mem_kc_ids_of_table {kc : GlobalKeyCache}
    {slot : KeyCacheSlot} {obj : ObjId}
    (hmem : slot ∈ kc.table) (hobj : slot.obj = some obj) : obj ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
  exact List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr
    ⟨slot, hmem, by simpa [KeyCacheSlot.objId] using hobj⟩))

private theorem TinyKeyCacheContent.transport_inv {S : Singletons} {m0 : Mem}
    {kc : GlobalKeyCache} {ks ks' : TinyKeyClientState}
    (hpre : TinyKeyInvariant S m0 ks) (hpost : TinyKeyInvariant S m0 ks')
    (hkc : kc = ks.kc) (hkc' : kc = ks'.kc)
    (hc : TinyKeyCacheContent kc ks.st.inv)
    (hpres : TinyHeapPreserved ks ks') :
    TinyKeyCacheContent kc ks'.st.inv := by
  refine ⟨?_, ?_, ?_⟩
  · intro b obj hb hget
    obtain ⟨ps, hcell, hcp⟩ := hc.1 b obj hb hget
    rcases hcell with ⟨c, hlook, hobj⟩
    have hmem : obj ∈ kc.ids :=
      mem_kc_ids_of_single (by rw [hkc]; exact hpre.cache.single_len) hb hget
    have hlive : ks'.st.inv.heap.live obj = true := by
      have hpostMem : obj ∈ ks'.kc.ids := by rw [← hkc']; exact hmem
      exact hpost.cache.live obj hpostMem
    rcases TinyHeapPreserved.live_cell hpres hlook hlive with
      ⟨c', hlook', hobj'⟩
    exact ⟨ps, ⟨c', hlook', by rw [hobj']; exact hobj⟩, hcp⟩
  · intro slot hm obj hobj
    obtain ⟨ps, hcell, hcp⟩ := hc.2.1 slot hm obj hobj
    rcases hcell with ⟨c, hlook, hobjc⟩
    have hmem : obj ∈ kc.ids := mem_kc_ids_of_table hm hobj
    have hlive : ks'.st.inv.heap.live obj = true := by
      have hpostMem : obj ∈ ks'.kc.ids := by rw [← hkc']; exact hmem
      exact hpost.cache.live obj hpostMem
    rcases TinyHeapPreserved.live_cell hpres hlook hlive with
      ⟨c', hlook', hobj'⟩
    exact ⟨ps, ⟨c', hlook', by rw [hobj']; exact hobjc⟩, hcp⟩
  · exact hc.2.2

private theorem TinyKeyCacheContent.transport_eq {S : Singletons} {m0 : Mem}
    {kc kc' : GlobalKeyCache} {ks ks' : TinyKeyClientState}
    (hpre : TinyKeyInvariant S m0 ks) (hpost : TinyKeyInvariant S m0 ks')
    (hkc : kc = ks.kc) (hkc' : kc = ks'.kc)
    (hc : TinyKeyCacheContent kc ks.st.inv)
    (hs : kc'.single = kc.single) (ht : kc'.table = kc.table)
    (hpres : TinyHeapPreserved ks ks') :
    TinyKeyCacheContent kc' ks'.st.inv := by
  have hbase := TinyKeyCacheContent.transport_inv hpre hpost hkc hkc' hc hpres
  exact TinyKeyCacheContent.of_single_table_eq hbase hs ht

private theorem keyCacheBegin_content (kc : GlobalKeyCache) (inv : Invocation)
    (n : Nat) (hc : TinyKeyCacheContent kc inv) :
    TinyKeyCacheContent (keyCacheBegin kc n) inv := by
  apply TinyKeyCacheContent.of_single_table_eq hc
  · unfold keyCacheBegin
    split <;> rfl
  · unfold keyCacheBegin
    split <;> rfl

private theorem tinyFullStart_content {S : Singletons} (inv0 : Invocation)
    (m : Mem) (doc : Ptr) (n : Nat) :
    TinyKeyCacheContent (tinyFullStart S inv0 m doc n).kc
      (tinyFullStart S inv0 m doc n).st.inv := by
  unfold tinyFullStart tinyKeyBeginState tinyKeyInitialState
  exact keyCacheBegin_content initialKeyCache _ n (initialKeyCache_content _)

/-! ## Shipped tiny-builder operation bundle -/

abbrev shippedTinyValueOps : TinyConstructorOps tinySingletons dictEnv :=
  shippedTinyConstructorOps tinySingletons dictEnv

/-- The document byte at index `k`, zero past the end. -/
def tinyByteAt (bs : Bytes) (k : Nat) : UInt8 :=
  (bs[k]?).getD 0

/-! ## Whitespace and literal-byte plumbing -/

private theorem uint8_beq_nat_beq (c : UInt8) (n : Nat) (hn : n < 256) :
    (c == UInt8.ofNat n) = (c.toNat == n) := by
  by_cases h : c = UInt8.ofNat n
  · subst c
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hbeq : (UInt8.ofNat n == UInt8.ofNat n) = true :=
      beq_iff_eq.mpr rfl
    have hnat : (n == n) = true := beq_iff_eq.mpr rfl
    rw [hbeq, hnat]
  · have hcn : c.toNat ≠ n := by
      intro hh
      apply h
      apply UInt8.toNat_inj.mp
      rw [hh, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hbc : (c == UInt8.ofNat n) = false := by
      cases hb : (c == UInt8.ofNat n) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) h
    have hbn : (c.toNat == n) = false := by
      cases hb : (c.toNat == n) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hcn
    rw [hbc, hbn]

private theorem decide_uint8_eq_nat_beq (c : UInt8) (n : Nat) (hn : n < 256) :
    decide (c = UInt8.ofNat n) = (c.toNat == n) := by
  by_cases h : c = UInt8.ofNat n
  · subst c
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hb : (n == n) = true := beq_iff_eq.mpr rfl
    rw [hb]
    simp
  · have hcn : c.toNat ≠ n := by
      intro hh
      apply h
      apply UInt8.toNat_inj.mp
      rw [hh, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have hdf : decide (c = UInt8.ofNat n) = false := by
      cases hd : decide (c = UInt8.ofNat n) with
      | false => rfl
      | true => exact absurd (of_decide_eq_true hd) h
    have hbn : (c.toNat == n) = false := by
      cases hb : (c.toNat == n) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hcn
    rw [hdf, hbn]

theorem tinyIsWs_eq_IsSpaceB (c : UInt8) : tinyIsWs c = IsSpaceB c := by
  have hc : c.toNat < 256 := by have := c.toNat_lt; omega
  have hof : UInt8.ofNat c.toNat = c := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hc]
  have h20 : (c == 0x20) = (c.toNat == 32) := by
    have h : UInt8.ofNat 32 = 0x20 := by decide
    simpa [h] using uint8_beq_nat_beq c 32 (by decide)
  have h0A : (c == 0x0A) = (c.toNat == 10) := by
    have h : UInt8.ofNat 10 = 0x0A := by decide
    simpa [h] using uint8_beq_nat_beq c 10 (by decide)
  have h0D : (c == 0x0D) = (c.toNat == 13) := by
    have h : UInt8.ofNat 13 = 0x0D := by decide
    simpa [h] using uint8_beq_nat_beq c 13 (by decide)
  have h09 : (c == 0x09) = (c.toNat == 9) := by
    have h : UInt8.ofNat 9 = 0x09 := by decide
    simpa [h] using uint8_beq_nat_beq c 9 (by decide)
  have h20d : decide (c = (0x20 : UInt8)) = (c.toNat == 32) := by
    have h : (0x20 : UInt8) = UInt8.ofNat 32 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 32 (by decide)
  have h09d : decide (c = (0x09 : UInt8)) = (c.toNat == 9) := by
    have h : (0x09 : UInt8) = UInt8.ofNat 9 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 9 (by decide)
  have h0Ad : decide (c = (0x0A : UInt8)) = (c.toNat == 10) := by
    have h : (0x0A : UInt8) = UInt8.ofNat 10 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 10 (by decide)
  have h0Dd : decide (c = (0x0D : UInt8)) = (c.toNat == 13) := by
    have h : (0x0D : UInt8) = UInt8.ofNat 13 := by decide
    simpa [h] using decide_uint8_eq_nat_beq c 13 (by decide)
  have his : tinyIsWs c = Zjson.ParserProof.Core.isWsSpace c.toNat := by
    unfold tinyIsWs Zjson.ParserProof.Core.isWsSpace
    rw [h20, h0A, h0D, h09]
  rw [his]
  unfold Zjson.ParserProof.Core.isWsSpace IsSpaceB
  rw [h20d, h09d, h0Ad, h0Dd]
  simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

private theorem tinySpaceRun_le_length (bs : Bytes) : spaceRun bs ≤ bs.length := by
  refine ByteString.induction_on
    (C := fun bs => spaceRun bs ≤ bs.length) bs ?_ ?_
  · rw [spaceRun_empty, ByteString.length_empty]
    exact Nat.zero_le _
  · intro b rest ih
    rw [spaceRun_cons]
    split
    · rw [ByteString.length_cons]
      omega
    · exact Nat.zero_le _

private theorem tinySkipFrom_ge (bs : Bytes) (i : Nat) : i ≤ skipFrom bs i := by
  rw [skipFrom_def]
  omega

private theorem tinySkipFrom_le_length (bs : Bytes) (i : Nat)
    (h : i ≤ bs.length) : skipFrom bs i ≤ bs.length := by
  rw [skipFrom_def]
  have hs := tinySpaceRun_le_length (bs.drop i)
  have hd : (bs.drop i).length = bs.length - i := ByteString.length_drop bs i
  omega

private theorem skipFrom_step (bs : Bytes) (i : Nat) {b : UInt8}
    (hb : bs[i]? = some b) :
    skipFrom bs i = if IsSpaceB b then skipFrom bs (i + 1) else i := by
  have hdrop := ByteString.drop_eq_getElem_cons hb
  rw [skipFrom_def, hdrop]
  cases hsp : IsSpaceB b with
  | true =>
      simp only [spaceRun_cons, hsp, if_true]
      rw [skipFrom_def]
      omega
  | false =>
      simp [spaceRun_cons, hsp]

/-- The source `skipWs` scan agrees with the model's `skipFrom` when the cursor
byte function reads the document. -/
theorem tinySkipWsModel_eq_skipFrom (bytes : Nat → UInt8) (bs : Bytes)
    (hbytes : bytes = tinyByteAt bs) (n i : Nat)
    (hn : n = bs.length) (hi : i ≤ n) :
    tinySkipWsModel bytes n i = skipFrom bs i := by
  subst hn
  subst hbytes
  have hmain : ∀ d i, bs.length - i = d → i ≤ bs.length →
      tinySkipWsModel (tinyByteAt bs) bs.length i = skipFrom bs i := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        intro i hd hi
        by_cases hlt : i < bs.length
        · have hb : bs[i]? = some bs[i] :=
            ByteString.getElem?_eq_getElem (by simpa [ByteString.length_eq_size] using hlt)
          have hbytei : tinyByteAt bs i = bs[i] := by
            unfold tinyByteAt
            rw [hb]
            rfl
          have hsp : tinyIsWs (bs[i]) = IsSpaceB (bs[i]) :=
            tinyIsWs_eq_IsSpaceB (bs[i])
          have hstep := skipFrom_step bs i hb
          have hfuel : bs.length - i + 1 =
              (bs.length - (i + 1) + 1) + 1 := by omega
          cases hspb : IsSpaceB (bs[i]) with
          | true =>
              have htiny : tinyIsWs (tinyByteAt bs i) = true := by
                rw [hbytei, hsp, hspb]
              have hrec : tinySkipWsModel (tinyByteAt bs) bs.length
                  (i + 1) = skipFrom bs (i + 1) :=
                ih (bs.length - (i + 1)) (by omega) (i + 1) rfl (by omega)
              unfold tinySkipWsModel
              rw [hfuel]
              change (if i < bs.length ∧ tinyIsWs (tinyByteAt bs i) = true then
                  tinySkipWsAux (tinyByteAt bs) bs.length
                    (bs.length - (i + 1) + 1) (i + 1) else i) = _
              rw [if_pos ⟨hlt, htiny⟩]
              have hrec' : tinySkipWsAux (tinyByteAt bs) bs.length
                  (bs.length - (i + 1) + 1) (i + 1) = skipFrom bs (i + 1) := by
                simpa [tinySkipWsModel] using hrec
              rw [hrec', hstep, if_pos hspb]
          | false =>
              have htiny : tinyIsWs (tinyByteAt bs i) = false := by
                rw [hbytei, hsp, hspb]
              unfold tinySkipWsModel
              rw [hfuel]
              change (if i < bs.length ∧ tinyIsWs (tinyByteAt bs i) = true then
                  tinySkipWsAux (tinyByteAt bs) bs.length
                    (bs.length - (i + 1) + 1) (i + 1) else i) = _
              rw [if_neg (by simp [htiny])]
              rw [hstep, if_neg (by simp [hspb])]
        · have hieq : i = bs.length := by omega
          have hmodel0 : tinySkipWsModel (tinyByteAt bs) bs.length bs.length =
              bs.length := by
            unfold tinySkipWsModel
            have hfuel0 : bs.length - bs.length + 1 = 1 := by omega
            rw [hfuel0]
            change (if bs.length < bs.length ∧
                tinyIsWs (tinyByteAt bs bs.length) = true then
                tinySkipWsAux (tinyByteAt bs) bs.length 0 (bs.length + 1)
                else bs.length) = bs.length
            simp
          rw [hieq, hmodel0]
          have hge : bs.length ≤ skipFrom bs bs.length :=
            tinySkipFrom_ge bs bs.length
          have hle : skipFrom bs bs.length ≤ bs.length :=
            tinySkipFrom_le_length bs bs.length (Nat.le_refl _)
          exact (Nat.le_antisymm hle hge).symm
  exact hmain (bs.length - i) i rfl hi

/-- The concrete document arena's byte view is the document's byte getter. -/
theorem tinyDocArena_utf8MemByte (bytes : List UInt8) (k : Nat) :
    utf8MemByte (tinyDocArena bytes).1 (tinyDocArena bytes).2 k = bytes.getD k 0 := by
  unfold tinyDocArena
  let a := Mem.empty.alloc bytes.length .borrowed
  let p := a.1
  let c : Cell :=
    { gen := p.prov.gen
      extent := bytes.length
      bytes := fun j => bytes.getD j 0
      init := fun j => decide (j < bytes.length)
      refs := 0
      borrows := 0
      owner := .borrowed }
  have hoff : p.offset = 0 := Mem.alloc_ptr_offset Mem.empty bytes.length .borrowed
  have hwid : p.width = 1 := Mem.alloc_ptr_width Mem.empty bytes.length .borrowed
  have hcell : (a.2.setCell p.prov.id c).cells p.prov.id = some c := by
    simp [Mem.setCell]
  unfold utf8MemByte
  rw [hcell]
  dsimp only
  change c.bytes (p.offset + k * p.width) = bytes.getD k 0
  have hidx : p.offset + k * p.width = k := by
    rw [hoff, hwid]
    omega
  rw [hidx]

/-- The literal byte string's length is the list's length. -/
theorem literal_length (l : List UInt8) :
    (ByteString.literal l).length = l.length := by
  rw [ByteString.length_eq_size]
  change (ByteString.literal l).data.size = l.length
  rw [show (ByteString.literal l).data = Array.mk l by rfl]
  rfl

/-! ## The per-value source contract -/

/-- The exact semantic obligation for one source `Tiny.value` body on an
accepted-value derivation: on the document byte view, with an empty active item
frame, the source recursion returns an object in the invocation heap denoting
the accepted value, advances the cursor to the model's next index, and leaves
the document view unchanged. -/
def TinyValueFuelValueSpec (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs.length ≤ tinyBoundBytes →
    TinyKeyCacheContent ks.kc ks.st.inv →
    fuel + i ≥ bs.length + 1 →
    TinyValueAt bs i v j →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v ∧
      TinyValuePost tinySingletons m0 ks o ks'

/-! ## Composition with the accepted model grammar -/

/-- Conditional reduction: if every source `Tiny.value` body satisfies
`TinyValueFuelValueSpec`, then the shipped source `Tiny.run` accepts every
document in `ModelFused.tinyAccept`'s accepting domain and returns an object
denoting the model value. -/
theorem shippedTiny_tinyAccept_agreement_of_valueFuel
    (hfuel : ∀ fuel : Nat, TinyValueFuelValueSpec fuel)
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v := by
  let b : Bytes := ByteString.literal bs
  let a := tinyDocArena bs
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
  have hbnd := ModelFused.tinyAccept_bounds hacc
  have hlenB : b.length = bs.length := by
    simp [b, literal_length]
  have hbnd64 : b.length ≤ 64 := by
    have htb : ModelFused.tinyBound = 64 := rfl
    rw [hlenB]
    simpa [b, htb] using hbnd.2
  have hbnd64' : bs.length ≤ 64 := by
    rw [← hlenB]
    exact hbnd64
  obtain ⟨i, j, hskip0, hval, hskipj⟩ :=
    ModelFused.tinyAccept_accepted hacc
  have hskip0b : skipFrom b 0 = i := by simpa [b] using hskip0
  have hvalb : TinyValueAt b i v j := by simpa [b] using hval
  have hskipjL : skipFrom b j = b.length := by
    simpa [b, literal_length] using hskipj
  have hlt : i < b.length := hvalb.lt_length
  have hbytesA : ∀ k, utf8MemByte a.1 a.2 k = bs.getD k 0 :=
    fun k => tinyDocArena_utf8MemByte bs k
  have hbytesB : ∀ k, utf8MemByte a.1 a.2 k = tinyByteAt b k := by
    intro k
    rw [hbytesA k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl
    (tinyDocArena_wf bs)
    (fun k hk => tinyDocArena_readable bs k hk) hbnd64'
  dsimp only at hstart
  obtain ⟨hksInv, hdocStart, hmemStart, hitemsStart, herrStart, _⟩ := hstart
  have hKsn : ks.st.cur.n = bs.length := rfl
  have hKsi : ks.st.cur.i = 0 := rfl
  have hKsbytes : ks.st.cur.bytes = fun k => utf8MemByte a.1 a.2 k := rfl
  have hKsbytesB : ks.st.cur.bytes = tinyByteAt b := by
    rw [hKsbytes]
    funext k
    exact hbytesB k
  let ks0 := tinyKeySkipWsStep ks
  have hks0Inv : TinyKeyInvariant tinySingletons a.2 ks0 :=
    tinyKeySkipWsStep_invariant hksInv
  have hcontFull : TinyKeyCacheContent ks.kc ks.st.inv :=
    tinyFullStart_content tinyInitialInvocation a.2 a.1 bs.length
  have hcontKs0 : TinyKeyCacheContent ks0.kc ks0.st.inv := by
    simpa [ks0, tinyKeySkipWsStep, tinySkipWsStep] using hcontFull
  have hks0i : ks0.st.cur.i = i := by
    have hmodel : tinySkipWsModel ks.st.cur.bytes ks.st.cur.n 0 =
        skipFrom b 0 := by
      have h := tinySkipWsModel_eq_skipFrom ks.st.cur.bytes b hKsbytesB
        ks.st.cur.n 0 (by simpa [b, literal_length] using hKsn) (by omega)
      exact h
    change tinySkipWsModel ks.st.cur.bytes ks.st.cur.n ks.st.cur.i = i
    rw [hKsi, hmodel]
    exact hskip0b
  have hks0n : ks0.st.cur.n = b.length := by
    change ks.st.cur.n = b.length
    rw [hKsn, hlenB]
  have hks0bytes : ks0.st.cur.bytes = tinyByteAt b := by
    change ks.st.cur.bytes = tinyByteAt b
    exact hKsbytesB
  have hks0items : ks0.st.items = [] := hitemsStart
  have hks0err : ks0.st.inv.err = none := herrStart
  have hguard : ¬ ks0.st.cur.i ≥ ks0.st.cur.n := by
    rw [hks0i, hks0n]
    exact Nat.not_le.mpr hlt
  have hstep : tinyFullValueStep tinySingletons dictEnv shippedTinyValueOps ks0 =
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps
        (b.length - i + 1) ks0 := by
    unfold tinyFullValueStep
    rw [if_neg hguard]
    rw [hks0n, hks0i]
  have hfuelcond : (b.length - i + 1) + i ≥ b.length + 1 := by omega
  have hspec : TinyValueFuelValueSpec (b.length - i + 1) :=
    @hfuel (b.length - i + 1)
  dsimp only [TinyValueFuelValueSpec] at hspec
  have hboundB : bs.length ≤ tinyBoundBytes := by
    have hle : bs.length ≤ ModelFused.tinyBound := by
      rw [← hlenB]
      exact hbnd.2
    simpa [tinyBoundBytes_eq, ModelFused.tinyBound] using hle
  obtain ⟨o, ksv, hrun, hcurj, hcurN, hcurB, hden, -⟩ :=
    hspec hks0Inv hks0items hks0err hks0n hks0bytes hks0i hboundB
      hcontKs0 hfuelcond hvalb
  have hrun' : tinyFullValueStep tinySingletons dictEnv shippedTinyValueOps ks0 =
      (.ok o, ksv) := by
    rw [hstep]
    exact hrun
  let ks1 := tinyKeySkipWsStep ksv
  have hks1i : ks1.st.cur.i = b.length := by
    have hle_j : j ≤ b.length := by
      rw [← hskipjL]
      exact tinySkipFrom_ge b j
    have h := tinySkipWsModel_eq_skipFrom ksv.st.cur.bytes b hcurB
      ksv.st.cur.n ksv.st.cur.i (by rw [hcurN])
      (by rw [hcurj, hcurN]; exact hle_j)
    change tinySkipWsModel ksv.st.cur.bytes ksv.st.cur.n ksv.st.cur.i = b.length
    rw [show ksv.st.cur.i = j from hcurj]
    rw [hcurj] at h
    rw [h]
    exact hskipjL
  have hks1n : ks1.st.cur.n = b.length := by
    change ksv.st.cur.n = b.length
    exact hcurN
  have heq : ks1.st.cur.i = ks1.st.cur.n := by
    rw [hks1i, hks1n]
  have hden1 : TinyValueDenotes tinySingletons ks1.st.inv o v := by
    change TinyValueDenotes tinySingletons ksv.st.inv o v
    exact hden
  unfold tinyFullRunStep
  dsimp only
  rw [hrun']
  dsimp only
  rw [if_pos heq]
  exact ⟨o, rfl, hden1⟩

/-! ## Non-vacuity witnesses -/

/-- The accepted-value grammar is non-vacuous: `[]` is accepted by the model
tiny builder and yields a derivation. -/
theorem witness_TinyValueAt_empty :
    ∃ i j : Nat,
      TinyValueAt (ByteString.literal [0x5B, 0x5D]) i (.array []) j := by
  have h : tinyAccept (ByteString.literal [0x5B, 0x5D]) = some (.array []) := by
    decide +kernel
  obtain ⟨i, j, _, hval, _⟩ := ModelFused.tinyAccept_accepted h
  exact ⟨i, j, hval⟩

/-- `TinyValueDenotes` is non-vacuous at the static `null` singleton. -/
theorem witness_TinyValueDenotes_null :
    TinyValueDenotes tinySingletons tinyInitialInvocation tinySingletons.none .null := by
  unfold TinyValueDenotes
  refine ParserValueDenotes.nullObject (o := tinySingletons.none) rfl ?_
  unfold CellIs
  refine ⟨{ obj := .none, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [tinyInvState, tinyInitialInvocation, tinyInitialHeap, Heap.lookup,
    tinySingletons]

/-- `TinyValueDenotes` is non-vacuous at the static `true` singleton. -/
theorem witness_TinyValueDenotes_true :
    TinyValueDenotes tinySingletons tinyInitialInvocation
      tinySingletons.true (.bool true) := by
  unfold TinyValueDenotes
  refine ParserValueDenotes.bool (o := tinySingletons.true) (b := true) rfl ?_
  unfold CellIs
  refine ⟨{ obj := .bool true, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [tinyInvState, tinyInitialInvocation, tinyInitialHeap, Heap.lookup,
    tinySingletons]

/-- `TinyValueDenotes` is non-vacuous at the static `false` singleton. -/
theorem witness_TinyValueDenotes_false :
    TinyValueDenotes tinySingletons tinyInitialInvocation
      tinySingletons.false (.bool false) := by
  unfold TinyValueDenotes
  refine ParserValueDenotes.bool (o := tinySingletons.false) (b := false) rfl ?_
  unfold CellIs
  refine ⟨{ obj := .bool false, refcnt := 1, immortal := true }, ?_, rfl⟩
  simp [tinyInvState, tinyInitialInvocation, tinyInitialHeap, Heap.lookup,
    tinySingletons]

/-- The source-start state-side value denotation is non-vacuous for the null
singleton, and the model accepted grammar is non-vacuous on `[]`. -/
theorem shippedTinyValue_witnesses :
    (∃ i j : Nat,
      TinyValueAt (ByteString.literal [0x5B, 0x5D]) i (.array []) j) ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.none .null ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.true (.bool true) ∧
      TinyValueDenotes tinySingletons tinyInitialInvocation
        tinySingletons.false (.bool false) :=
  ⟨witness_TinyValueAt_empty, witness_TinyValueDenotes_null,
    witness_TinyValueDenotes_true, witness_TinyValueDenotes_false⟩


/-! ## Number scan bridges to the model scans -/

private theorem tinyIsDigit_eq_isDigit (c : UInt8) :
    tinyIsDigit c = isDigit c := by
  unfold tinyIsDigit isDigit
  by_cases h1 : (0x30 : UInt8) ≤ c <;> by_cases h2 : c ≤ (0x39 : UInt8) <;>
    simp [h1, h2]

private theorem tinyNumberDigitAccum_eq_stepMant (mant nd dg : Nat) (ov : Bool) :
    let a := tinyNumberDigitAccum mant nd dg ov
    let m := stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 } dg
    a.1 = m.mant ∧ a.2 = m.overflow ∧ m.nd = nd + 1 ∧ m.frac = 0 := by
  unfold tinyNumberDigitAccum stepMant tinyU64Max
  by_cases h19 : nd < 19
  · simp [h19]
  · simp only [h19, ↓reduceIte]
    cases ov
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : (2 ^ 64 - 1 - dg) / 10 < mant
      · simp [h]
      · simp [h]
    · simp

private theorem stepMant_frac_set (st : NumState) (f : Nat) (dg : Nat) :
    stepMant { st with frac := f } dg = { stepMant st dg with frac := f } := by
  unfold stepMant
  by_cases h19 : st.nd < 19
  · simp [h19]
  · simp only [h19, ↓reduceIte]
    cases hv : st.overflow
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : st.mant > (18446744073709551615 - dg) / 10
      · simp [h]
      · simp [h]
    · simp

private theorem toList_drop_length_eq (bs : Bytes) (i : Nat) (hi : i ≤ bs.length) :
    (bs.drop i).toList.length = bs.length - i := by
  rw [ByteString.toList_drop, List.length_drop, ByteString.toList_length,
    ← ByteString.length_eq_size]

private theorem toList_drop_length_any (bs : Bytes) (i : Nat) :
    (bs.drop i).toList.length = bs.length - i := by
  rw [ByteString.toList_drop, List.length_drop, ByteString.toList_length,
    ← ByteString.length_eq_size]

private theorem tinyByteAt_eq_head {bs : Bytes} {i : Nat} {b : UInt8} {rest : List UInt8}
    (h : (bs.drop i).toList = b :: rest) :
    i < bs.length ∧ tinyByteAt bs i = b := by
  have hb : bs[i]? = some b := by
    rw [← ByteString.head?_drop, ByteString.head?_toList, h]
    rfl
  exact ⟨(ByteString.getElem?_eq_some_iff.mp hb).1, by simp [tinyByteAt, hb]⟩

private theorem tinyNumberDigitLoop_scanMantGo (bs : Bytes) :
    ∀ (fuel i mant nd : Nat) (ov : Bool) (rest : List UInt8),
      i ≤ bs.length → bs.length ≤ fuel + i →
      rest = (bs.drop i).toList →
      let out := tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov
      let ms := scanMantGo i { mant := mant, nd := nd, overflow := ov, frac := 0 } rest
      out.1 = ms.2 ∧ out.1 = i + out.2.2.2.2 ∧
      out.2.1 = ms.1.mant ∧ out.2.2.1 = ms.1.nd ∧ out.2.2.2.1 = ms.1.overflow := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov rest hi hfuel hrest
      have hlen : rest.length ≤ 0 := by
        rw [hrest, toList_drop_length_eq bs i hi]
        omega
      have hrestNil : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hrestNil
      have hdrop : (bs.drop i).toList = [] := hrest.symm
      rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
        ← ByteString.length_eq_size] at hdrop
      have hiEq : i = bs.length := by omega
      have hinlt : ¬ i < bs.length := by omega
      dsimp only
      simp [tinyNumberDigitLoop, scanMantGo, hinlt, ByteString.length_eq_size, hiEq]
  | succ f ih =>
      intro i mant nd ov rest hi hfuel hrest
      dsimp only
      by_cases hnil : rest = []
      · subst hnil
        have hdrop : (bs.drop i).toList = [] := hrest.symm
        rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
          ← ByteString.length_eq_size] at hdrop
        have hiEq : i = bs.length := by omega
        have hinlt : ¬ i < bs.length := by omega
        simp [tinyNumberDigitLoop, scanMantGo, hinlt, ByteString.length_eq_size, hiEq]
      · obtain ⟨b, rest1, hcons⟩ : ∃ b rest1, rest = b :: rest1 := by
          cases rest with
          | nil => contradiction
          | cons b rest1 => exact ⟨b, rest1, rfl⟩
        rw [hcons] at hrest ⊢
        have hlist : (bs.drop i).toList = b :: rest1 := by rw [← hrest]
        have hb := tinyByteAt_eq_head hlist
        obtain ⟨hilt, hbyte⟩ := hb
        have htail : rest1 = (bs.drop (i + 1)).toList := toList_drop_inv hlist
        have hi1le : i + 1 ≤ bs.length := Nat.succ_le_of_lt hilt
        have hfuel1 : bs.length ≤ f + (i + 1) := by omega
        by_cases hdig : isDigit b = true
        · have hdigSrc : tinyIsDigit b = true := by
            rw [tinyIsDigit_eq_isDigit, hdig]
          have hcondStd : i < bs.length ∧ tinyIsDigit b = true := ⟨hilt, hdigSrc⟩
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (let r := tinyNumberDigitLoop (tinyByteAt bs) bs.length f (i + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).1 (nd + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).2;
               (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 + 1)) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_pos hcondStd]
          have hMdl : scanMantGo i { mant := mant, nd := nd, overflow := ov, frac := 0 }
                (b :: rest1) =
              (let st1 := stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 }
                  (b.toNat - 0x30);
               scanMantGo (i + 1) st1 rest1) := by
            simp only [scanMantGo]
            rw [if_pos hdig]
          rw [hSrc, hMdl]
          dsimp only
          generalize hm1 : stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 }
            (b.toNat - 0x30) = m1
          rcases m1 with ⟨mm, mnd, mov, mfr⟩
          have hstep := tinyNumberDigitAccum_eq_stepMant mant nd (b.toNat - 0x30) ov
          dsimp only at hstep
          rw [hm1] at hstep
          dsimp only at hstep
          obtain ⟨hsm, hsov, hnd, hfr⟩ := hstep
          subst mfr
          have hrec := ih (i + 1) mm mnd mov rest1
            hi1le hfuel1 htail
          dsimp only at hrec
          rw [hsm, ← hnd, hsov]
          exact ⟨hrec.1, by rw [hrec.2.1]; omega,
            hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
        · have hdigFalse : isDigit b = false := by
            cases h : isDigit b <;> simp_all
          have hdigSrcB : tinyIsDigit b = false := by
            rw [tinyIsDigit_eq_isDigit]; exact hdigFalse
          have hcondStd : ¬ (i < bs.length ∧ tinyIsDigit b = true) := by
            intro hh; rw [hdigSrcB] at hh; simp at hh
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (i, mant, nd, ov, 0) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_neg hcondStd]
          have hMdl : scanMantGo i { mant := mant, nd := nd, overflow := ov, frac := 0 }
                (b :: rest1) =
              ({ mant := mant, nd := nd, overflow := ov, frac := 0 }, i) := by
            simp only [scanMantGo]
            rw [if_neg (by simp [hdigFalse])]
          rw [hSrc, hMdl]
          simp

private theorem tinyNumberDigitLoop_scanFracGo (bs : Bytes) :
    ∀ (fuel i mant nd : Nat) (ov : Bool) (frac : Nat) (rest : List UInt8),
      i ≤ bs.length → bs.length ≤ fuel + i →
      rest = (bs.drop i).toList →
      let out := tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov
      let ms := scanFracGo i { mant := mant, nd := nd, overflow := ov, frac := frac } rest
      out.1 = ms.2 ∧ out.1 = i + out.2.2.2.2 ∧
      out.2.1 = ms.1.mant ∧ out.2.2.1 = ms.1.nd ∧
      out.2.2.2.1 = ms.1.overflow ∧ ms.1.frac = frac + out.2.2.2.2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov frac rest hi hfuel hrest
      have hlen : rest.length ≤ 0 := by
        rw [hrest, toList_drop_length_eq bs i hi]
        omega
      have hrestNil : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hrestNil
      have hdrop : (bs.drop i).toList = [] := hrest.symm
      rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
        ← ByteString.length_eq_size] at hdrop
      have hiEq : i = bs.length := by omega
      have hinlt : ¬ i < bs.length := by omega
      dsimp only
      simp [tinyNumberDigitLoop, scanFracGo, hinlt, ByteString.length_eq_size, hiEq]
  | succ f ih =>
      intro i mant nd ov frac rest hi hfuel hrest
      dsimp only
      by_cases hnil : rest = []
      · subst hnil
        have hdrop : (bs.drop i).toList = [] := hrest.symm
        rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
          ← ByteString.length_eq_size] at hdrop
        have hiEq : i = bs.length := by omega
        have hinlt : ¬ i < bs.length := by omega
        simp [tinyNumberDigitLoop, scanFracGo, hinlt, ByteString.length_eq_size, hiEq]
      · obtain ⟨b, rest1, hcons⟩ : ∃ b rest1, rest = b :: rest1 := by
          cases rest with
          | nil => contradiction
          | cons b rest1 => exact ⟨b, rest1, rfl⟩
        rw [hcons] at hrest ⊢
        have hlist : (bs.drop i).toList = b :: rest1 := by rw [← hrest]
        have hb := tinyByteAt_eq_head hlist
        obtain ⟨hilt, hbyte⟩ := hb
        have htail : rest1 = (bs.drop (i + 1)).toList := toList_drop_inv hlist
        have hi1le : i + 1 ≤ bs.length := Nat.succ_le_of_lt hilt
        have hfuel1 : bs.length ≤ f + (i + 1) := by omega
        by_cases hdig : isDigit b = true
        · have hdigSrc : tinyIsDigit b = true := by
            rw [tinyIsDigit_eq_isDigit, hdig]
          have hcondStd : i < bs.length ∧ tinyIsDigit b = true := ⟨hilt, hdigSrc⟩
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (let r := tinyNumberDigitLoop (tinyByteAt bs) bs.length f (i + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).1 (nd + 1)
                  (tinyNumberDigitAccum mant nd (b.toNat - 0x30) ov).2;
               (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 + 1)) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_pos hcondStd]
          have hMdl : scanFracGo i { mant := mant, nd := nd, overflow := ov, frac := frac }
                (b :: rest1) =
              (let st1 := stepFrac { mant := mant, nd := nd, overflow := ov, frac := frac }
                  (b.toNat - 0x30);
               scanFracGo (i + 1) st1 rest1) := by
            simp only [scanFracGo]
            rw [if_pos hdig]
          rw [hSrc, hMdl]
          dsimp only
          generalize hm1 : stepMant { mant := mant, nd := nd, overflow := ov, frac := 0 }
            (b.toNat - 0x30) = m1
          rcases m1 with ⟨mm, mnd, mov, mfr⟩
          generalize hsf : stepFrac { mant := mant, nd := nd, overflow := ov, frac := frac }
            (b.toNat - 0x30) = sf
          have hstep := tinyNumberDigitAccum_eq_stepMant mant nd (b.toNat - 0x30) ov
          dsimp only at hstep
          rw [hm1] at hstep
          dsimp only at hstep
          obtain ⟨hsm, hsov, hnd, hfr⟩ := hstep
          subst mfr
          have hsfEq : sf = { mant := mm, nd := mnd, overflow := mov, frac := frac + 1 } := by
            rw [← hsf]
            unfold stepFrac
            rw [show ({ mant := mant, nd := nd, overflow := ov, frac := frac } : NumState) =
                { ({ mant := mant, nd := nd, overflow := ov, frac := 0 } : NumState)
                  with frac := frac } by rfl]
            rw [stepMant_frac_set, hm1]
          subst hsfEq
          have hrec := ih (i + 1) mm mnd mov (frac + 1) rest1
            hi1le hfuel1 htail
          dsimp only at hrec
          rw [hsm, ← hnd, hsov]
          refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, ?_⟩
          · rw [hrec.2.1]; omega
          · rw [hrec.2.2.2.2.2]; omega
        · have hdigFalse : isDigit b = false := by
            cases h : isDigit b <;> simp_all
          have hdigSrcB : tinyIsDigit b = false := by
            rw [tinyIsDigit_eq_isDigit]; exact hdigFalse
          have hcondStd : ¬ (i < bs.length ∧ tinyIsDigit b = true) := by
            intro hh; rw [hdigSrcB] at hh; simp at hh
          have hSrc : tinyNumberDigitLoop (tinyByteAt bs) bs.length (f + 1) i mant nd ov =
              (i, mant, nd, ov, 0) := by
            simp only [tinyNumberDigitLoop, hbyte]
            rw [if_neg hcondStd]
          have hMdl : scanFracGo i { mant := mant, nd := nd, overflow := ov, frac := frac }
                (b :: rest1) =
              ({ mant := mant, nd := nd, overflow := ov, frac := frac }, i) := by
            simp only [scanFracGo]
            rw [if_neg (by simp [hdigFalse])]
          rw [hSrc, hMdl]
          simp

private theorem tinyNumberExpLoop_scanExpGo (bs : Bytes) :
    ∀ (fuel i e : Nat) (big : Bool) (rest : List UInt8),
      i ≤ bs.length → bs.length ≤ fuel + i →
      (big = true → 100000 ≤ e) →
      rest = (bs.drop i).toList →
      let out := tinyNumberExpLoop (tinyByteAt bs) bs.length fuel i e big
      let ms := scanExpGo i e big rest
      out.1 = ms.2.2 ∧ out.2.1 = ms.1 ∧ out.2.2 = ms.2.1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i e big rest hi hfuel hinv hrest
      have hlen : rest.length ≤ 0 := by
        rw [hrest, toList_drop_length_eq bs i hi]
        omega
      have hrestNil : rest = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hrestNil
      have hdrop : (bs.drop i).toList = [] := hrest.symm
      rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
        ← ByteString.length_eq_size] at hdrop
      have hiEq : i = bs.length := by omega
      dsimp only
      simp [tinyNumberExpLoop, scanExpGo, ByteString.length_eq_size, hiEq]
  | succ f ih =>
      intro i e big rest hi hfuel hinv hrest
      dsimp only
      by_cases hnil : rest = []
      · subst hnil
        have hdrop : (bs.drop i).toList = [] := hrest.symm
        rw [ByteString.toList_drop, List.drop_eq_nil_iff, ByteString.toList_length,
          ← ByteString.length_eq_size] at hdrop
        have hiEq : i = bs.length := by omega
        simp [tinyNumberExpLoop, scanExpGo, ByteString.length_eq_size, hiEq]
      · obtain ⟨b, rest1, hcons⟩ : ∃ b rest1, rest = b :: rest1 := by
          cases rest with
          | nil => contradiction
          | cons b rest1 => exact ⟨b, rest1, rfl⟩
        rw [hcons] at hrest ⊢
        have hlist : (bs.drop i).toList = b :: rest1 := by rw [← hrest]
        have hb := tinyByteAt_eq_head hlist
        obtain ⟨hilt, hbyte⟩ := hb
        have htail : rest1 = (bs.drop (i + 1)).toList := toList_drop_inv hlist
        have hi1le : i + 1 ≤ bs.length := Nat.succ_le_of_lt hilt
        have hfuel1 : bs.length ≤ f + (i + 1) := by omega
        by_cases hdig : isDigit b = true
        · have hdigSrc : tinyIsDigit b = true := by
            rw [tinyIsDigit_eq_isDigit, hdig]
          have hcondStd : i < bs.length ∧ tinyIsDigit b = true := ⟨hilt, hdigSrc⟩
          by_cases hbig : big = true
          · have hege : 100000 ≤ e := hinv hbig
            have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
                tinyNumberExpLoop (tinyByteAt bs) bs.length f (i + 1) e true := by
              simp only [tinyNumberExpLoop, hbyte]
              rw [if_pos hcondStd]
              rw [if_neg (show ¬ e < 100000 by omega)]
            have hMdl : scanExpGo i e big (b :: rest1) =
                scanExpGo (i + 1) e true rest1 := by
              simp only [scanExpGo]
              rw [if_pos hdig, if_pos hbig]
            rw [hSrc, hMdl]
            exact ih (i + 1) e true rest1 hi1le hfuel1 (by intro _; exact hege) htail
          · have hbigFalse : big = false := by cases big <;> simp_all
            by_cases hlt : e < 100000
            · have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
                  tinyNumberExpLoop (tinyByteAt bs) bs.length f (i + 1)
                    (e * 10 + (b.toNat - 0x30)) big := by
                simp only [tinyNumberExpLoop, hbyte]
                rw [if_pos hcondStd, if_pos hlt]
              have hMdl : scanExpGo i e big (b :: rest1) =
                  scanExpGo (i + 1) (e * 10 + (b.toNat - 0x30)) false rest1 := by
                simp only [scanExpGo]
                rw [if_pos hdig, if_neg (by simp [hbigFalse]), if_pos hlt]
              rw [hSrc, hMdl, hbigFalse]
              exact ih (i + 1) (e * 10 + (b.toNat - 0x30)) false rest1
                hi1le hfuel1 (by intro hh; cases hh) htail
            · have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
                  tinyNumberExpLoop (tinyByteAt bs) bs.length f (i + 1) e true := by
                simp only [tinyNumberExpLoop, hbyte]
                rw [if_pos hcondStd, if_neg (show ¬ e < 100000 from hlt)]
              have hMdl : scanExpGo i e big (b :: rest1) =
                  scanExpGo (i + 1) e true rest1 := by
                simp only [scanExpGo]
                rw [if_pos hdig, if_neg (by simp [hbigFalse]),
                  if_neg (show ¬ e < 100000 from hlt)]
              rw [hSrc, hMdl]
              exact ih (i + 1) e true rest1 hi1le hfuel1
                (by intro _; omega) htail
        · have hdigFalse : isDigit b = false := by
            cases h : isDigit b <;> simp_all
          have hdigSrcB : tinyIsDigit b = false := by
            rw [tinyIsDigit_eq_isDigit]; exact hdigFalse
          have hcondStd : ¬ (i < bs.length ∧ tinyIsDigit b = true) := by
            intro hh; rw [hdigSrcB] at hh; simp at hh
          have hSrc : tinyNumberExpLoop (tinyByteAt bs) bs.length (f + 1) i e big =
              (i, e, big) := by
            simp only [tinyNumberExpLoop, hbyte]
            rw [if_neg hcondStd]
          have hMdl : scanExpGo i e big (b :: rest1) = (e, big, i) := by
            simp only [scanExpGo]
            rw [if_neg (by simp [hdigFalse])]
          rw [hSrc, hMdl]
          simp

private theorem decimalDigitsValueAux_eq_foldl (acc : Nat) (ds : List UInt8) :
    decimalDigitsValueAux acc ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons b rest ih =>
      change decimalDigitsValueAux (acc * 10 + (b.toNat - 0x30)) rest =
        List.foldl (fun a b => a * 10 + (b.toNat - 0x30))
          (acc * 10 + (b.toNat - 0x30)) rest
      exact ih (acc * 10 + (b.toNat - 0x30))

private theorem decimalDigitsValue_eq_foldl (ds : List UInt8) :
    decimalDigitsValue ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 := by
  simpa [decimalDigitsValue] using decimalDigitsValueAux_eq_foldl 0 ds

private theorem scanMantGo_eq_takeWhile (rest : List UInt8) (i : Nat) (st : NumState) :
    scanMantGo i st rest =
      ((rest.takeWhile isDigit).foldl
        (fun st b => stepMant st (b.toNat - 0x30)) st,
       i + (rest.takeWhile isDigit).length) := by
  induction rest generalizing i st with
  | nil => simp [scanMantGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanMantGo, hd, List.takeWhile_cons, ↓reduceIte, List.length_cons]
        rw [ih (i + 1) (stepMant st (b.toNat - 0x30))]
        ac_rfl
      · have hd' : isDigit b = false := by cases h : isDigit b <;> simp_all
        simp [scanMantGo, hd', List.takeWhile_cons, hd']

private theorem scanFracGo_eq_takeWhile (rest : List UInt8) (i : Nat) (st : NumState) :
    scanFracGo i st rest =
      ((rest.takeWhile isDigit).foldl
        (fun st b => stepFrac st (b.toNat - 0x30)) st,
       i + (rest.takeWhile isDigit).length) := by
  induction rest generalizing i st with
  | nil => simp [scanFracGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanFracGo, hd, List.takeWhile_cons, ↓reduceIte, List.length_cons]
        rw [ih (i + 1) (stepFrac st (b.toNat - 0x30))]
        ac_rfl
      · have hd' : isDigit b = false := by cases h : isDigit b <;> simp_all
        simp [scanFracGo, hd', List.takeWhile_cons, hd']

private theorem scanExpGo_big_mono (rest : List UInt8) (i e : Nat) :
    (scanExpGo i e true rest).2.1 = true := by
  induction rest generalizing i e with
  | nil => rfl
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanExpGo]
        rw [if_pos hd]
        exact ih (i + 1) e
      · have hdn : ¬ (isDigit b = true) := hd
        simp only [scanExpGo]
        rw [if_neg hdn]

/-! ## Per-method value obligations and literal discharge -/

/-- The literal branch obligation at predecessor fuel `fuel`: a model literal
at the cursor is constructed by the shipped source `Tiny.literal` body at the
model's next index, with the singleton denotation. -/
def TinyLiteralBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs.length ≤ tinyBoundBytes →
    tinyLiteral bs i = some (v, j) →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v ∧
      TinyValuePost tinySingletons m0 ks o ks'

/-- The string branch obligation at predecessor fuel `fuel`. -/
def TinyStringBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs.length ≤ tinyBoundBytes →
    bs[i]? = some 0x22 →
    tinyString bs i = some (v, j) →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v ∧
      TinyValuePost tinySingletons m0 ks o ks'

/-- The number branch obligation at predecessor fuel `fuel`. -/
def TinyNumberBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs.length ≤ tinyBoundBytes →
    TinyNumberStart bs i →
    tinyNumber bs i = some (v, j) →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v ∧
      TinyValuePost tinySingletons m0 ks o ks'

/-- The array branch obligation at predecessor fuel `fuel`, given the child
value contract at `fuel`. -/
def TinyArrayBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {vs : List Value} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs.length ≤ tinyBoundBytes →
    TinyKeyCacheContent ks.kc ks.st.inv →
    fuel + i ≥ bs.length →
    bs[i]? = some 0x5B →
    TinyArrBodyAt bs (i + 1) vs j →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array vs) ∧
      TinyValuePost tinySingletons m0 ks o ks'

/-- The object branch obligation at predecessor fuel `fuel`, given the child
value contract at `fuel`. -/
def TinyObjectBranch (fuel : Nat) : Prop :=
  ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {j : Nat},
    TinyKeyInvariant tinySingletons m0 ks →
    ks.st.items = [] →
    ks.st.inv.err = none →
    ks.st.cur.n = bs.length →
    ks.st.cur.bytes = tinyByteAt bs →
    ks.st.cur.i = i →
    bs.length ≤ tinyBoundBytes →
    TinyKeyCacheContent ks.kc ks.st.inv →
    fuel + i ≥ bs.length →
    bs[i]? = some 0x7B →
    TinyObjBodyAt bs (i + 1) ms j →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.object ms) ∧
      TinyValuePost tinySingletons m0 ks o ks'

/-- The conditional reduction expressed at the level of the five shipped
`Tiny` method bodies: if the literal/string/number branches hold at every fuel
and the array/object branches hold from the child contract at the preceding
fuel, then `TinyValueFuelValueSpec` holds at every fuel. -/
theorem TinyValueFuelValueSpec_of_branches
    (hlit : ∀ fuel : Nat, TinyLiteralBranch fuel)
    (hstr : ∀ fuel : Nat, TinyStringBranch fuel)
    (hnum : ∀ fuel : Nat, TinyNumberBranch fuel)
    (harr : ∀ fuel : Nat, TinyValueFuelValueSpec fuel → TinyArrayBranch fuel)
    (hobj : ∀ fuel : Nat, TinyValueFuelValueSpec fuel → TinyObjectBranch fuel) :
    ∀ fuel : Nat, TinyValueFuelValueSpec fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hcont hfuel hval
      have hlt := hval.lt_length
      omega
  | succ fuel ih =>
      intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hcont hfuel hval
      cases hval with
      | literal hlitbm =>
          exact hlit fuel hinv hitems herr hn hbytes hi hbound hlitbm
      | string hquote hstrbm =>
          exact hstr fuel hinv hitems herr hn hbytes hi hbound hquote hstrbm
      | number hstart hnumbm =>
          exact hnum fuel hinv hitems herr hn hbytes hi hbound hstart hnumbm
      | array hbrack hbody =>
          exact harr fuel ih hinv hitems herr hn hbytes hi hbound hcont
            (by omega) hbrack hbody
      | object hbrace hbody =>
          exact hobj fuel ih hinv hitems herr hn hbytes hi hbound hcont
            (by omega) hbrace hbody

private theorem tinyConstructorEnv_dictEnv : tinyConstructorEnv dictEnv := by
  have hl : dictEnv.layout.Assumptions := by
    simpa [dictEnv] using witness_pinnedLayout
  rcases hl with ⟨_, _, hfloat, hlong, huni, hseq, hdict, _, _, _⟩
  exact ⟨hseq, hdict, huni, hlong, hfloat⟩

theorem shippedTinyValueOps_spec :
    TinyConstructorOps.Spec tinySingletons dictEnv shippedTinyValueOps :=
  shippedTinyConstructorOps_spec (S := tinySingletons) (E := dictEnv)
    tinyConstructorEnv_dictEnv

private theorem heap_incRef_obj {h : Heap} {o x : ObjId} {c : HeapObject}
    (hl : h.lookup x = some c) :
    ∃ c' : HeapObject, (h.incRef o).lookup x = some c' ∧ c'.obj = c.obj := by
  unfold Heap.incRef
  by_cases hx : x = o
  · subst x
    refine ⟨{ c with refcnt := c.refcnt + 1 }, ?_, rfl⟩
    rw [Heap.lookup_modify_map_some h o _ hl]
    simp
  · refine ⟨c, ?_, rfl⟩
    rw [Heap.lookup_modify_map_some h o _ hl]
    simp [hx]

private theorem retainCachedModel_heapPreserved (s : Invocation) (o : ObjId) :
    TinyHeapCellPreserved s (s.retainCachedModel o) := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      simp only [hl]
      exact TinyHeapCellPreserved.refl s
  | some e =>
      by_cases himm : e.immortal = true
      · simp only [hl, himm, if_true]
        exact TinyHeapCellPreserved.refl s
      · simp only [hl, himm, if_false]
        intro x c h
        change ∃ c', (s.acquire o).heap.lookup x = some c' ∧ c'.obj = c.obj
        unfold Invocation.acquire
        exact heap_incRef_obj h

theorem TinyHeapPreserved.of_retain_ids {ks ks' : TinyKeyClientState} {o : ObjId}
    (hinv : ks'.st.inv = ks.st.inv.retainCachedModel o)
    (hids : ks'.kc.ids = ks.kc.ids) :
    TinyHeapPreserved ks ks' where
  cell := by
    intro x c h
    refine Or.inr ?_
    rw [hinv]
    exact retainCachedModel_heapPreserved ks.st.inv o x c h
  del_cache := by
    intro x c h hnone
    rw [hinv] at hnone
    rcases retainCachedModel_heapPreserved ks.st.inv o x c h with ⟨c', h', _⟩
    rw [h'] at hnone
    cases hnone
  cacheFresh := fun x hx => Or.inl (by rw [← hids]; exact hx)
  cacheRefs := by
    intro x hx₁ hge hx₂
    exact Nat.le_trans (by simpa [TinyCellRefs] using hge)
      (by simpa [TinyCellRefs, hinv] using
        (retainCachedModel_refs ks.st.inv o x))
  freshMono := by
    rw [hinv]
    have hobj := retainCachedModel_objects_eq ks.st.inv o
    simp [freshObjId, hobj]
  absentBelow := by
    intro x _ hnone
    rw [hinv]
    exact retainCachedModel_lookup_none ks.st.inv o x hnone

theorem TinyHeapPreserved.of_retain {ks ks' : TinyKeyClientState} {o : ObjId}
    (hinv : ks'.st.inv = ks.st.inv.retainCachedModel o)
    (hkc : ks'.kc = ks.kc) :
    TinyHeapPreserved ks ks' where
  cell := by
    intro x c h
    refine Or.inr ?_
    rw [hinv]
    exact retainCachedModel_heapPreserved ks.st.inv o x c h
  del_cache := by
    intro x c h hnone
    rw [hinv] at hnone
    rcases retainCachedModel_heapPreserved ks.st.inv o x c h with ⟨c', h', _⟩
    rw [h'] at hnone
    cases hnone
  cacheFresh := fun x hx => Or.inl (by rw [hkc] at hx; exact hx)
  cacheRefs := by
    intro x hx₁ hge hx₂
    exact Nat.le_trans (by simpa [TinyCellRefs] using hge)
      (by simpa [TinyCellRefs, hinv] using
        (retainCachedModel_refs ks.st.inv o x))
  freshMono := by
    rw [hinv]
    have hobj := retainCachedModel_objects_eq ks.st.inv o
    simp [freshObjId, hobj]
  absentBelow := by
    intro x _ hnone
    rw [hinv]
    exact retainCachedModel_lookup_none ks.st.inv o x hnone

private theorem hasPrefix_getElem?_literal {bs : Bytes} {i : Nat}
    {text : List UInt8}
    (h : HasPrefix bs i (ByteString.literal text)) {k : Nat}
    (hk : k < text.length) :
    bs[i + k]? = some (text[k]'hk) := by
  unfold HasPrefix at h
  rw [literal_length] at h
  have htake : ((bs.drop i).take text.length)[k]? = (bs.drop i)[k]? := by
    rw [ByteString.getElem?_take, if_pos hk]
  have hlit : ((bs.drop i).take text.length)[k]? = some (text[k]'hk) := by
    rw [h, ByteString.getElem?_literal, List.getElem?_eq_getElem hk]
  have hdrop : (bs.drop i)[k]? = some (text[k]'hk) := by
    rw [← htake, hlit]
  rwa [ByteString.getElem?_drop] at hdrop

private theorem hasPrefix_length_le {bs : Bytes} {i : Nat} {p : Bytes}
    (h : HasPrefix bs i p) (hne : 0 < p.length) :
    i + p.length ≤ bs.length := by
  unfold HasPrefix at h
  have h1 : ((bs.drop i).take p.length).length = p.length := by
    rw [h]
  have h2 : ((bs.drop i).take p.length).length ≤ (bs.drop i).length := by
    rw [ByteString.length_take]
    exact Nat.min_le_right _ _
  have h3 : p.length ≤ (bs.drop i).length := by
    rw [← h1]
    exact h2
  rw [ByteString.length_drop] at h3
  omega

private theorem tinyMatchBytesFrom_of_hasPrefix {bs : Bytes} {i : Nat}
    {text : List UInt8} (h : HasPrefix bs i (ByteString.literal text)) :
    tinyMatchBytesFrom (tinyByteAt bs) i text = true := by
  rw [tinyMatchBytesFrom_iff]
  intro k hk
  have hget := hasPrefix_getElem?_literal h hk
  unfold tinyByteAt
  rw [hget]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem tinyLit_runEnd {bs : Bytes} {start : Nat}
    {text : List UInt8} {v0 v : Value} {next : Nat}
    (h : tinyLit bs start text v0 = some (v, next)) {c : UInt8}
    (hc : bs[start + text.length]? = some c) : isRunEnd c = true := by
  unfold tinyLit at h
  by_cases hp : literalPrefixOk bs start 0 text = true
  · rw [if_pos hp] at h
    cases ha : bs[start + text.length]? with
    | none => rw [ha] at hc; cases hc
    | some c' =>
        simp only [ha] at h
        by_cases hr : isRunEnd c' = true
        · rw [if_pos hr] at h
          rw [ha] at hc
          injection hc with hcc
          subst c'
          exact hr
        · rw [if_neg hr] at h
          simp at h
  · rw [if_neg hp] at h
    simp at h

private theorem tinyKeyInvariant_cursorPos {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) {i' : Nat}
    (hle : i' ≤ ks.st.cur.n) :
    TinyKeyInvariant S m0
      { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } } := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hinv.tiny.cursorPos (i' := i') hle
  · simpa using hinv.cache
  · intro x
    simpa using hinv.combined x

private theorem cellIs_true_of_multiSafe {S : Singletons} {s : Invocation}
    (hm : Invocation.MultiSafe S s) : CellIs s S.true (.bool true) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_true
  exact ⟨e, hl, hk⟩

private theorem cellIs_false_of_multiSafe {S : Singletons} {s : Invocation}
    (hm : Invocation.MultiSafe S s) : CellIs s S.false (.bool false) := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_false
  exact ⟨e, hl, hk⟩

private theorem cellIs_none_of_multiSafe {S : Singletons} {s : Invocation}
    (hm : Invocation.MultiSafe S s) : CellIs s S.none .none := by
  obtain ⟨e, hl, hk, -⟩ := Heap.singletonShape_some hm.1.singleton_none
  exact ⟨e, hl, hk⟩

private theorem tinyValueFuel_literal_dispatch
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {fuel : Nat} {ks : TinyKeyClientState} {c : UInt8}
    (hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n)
    (hbyte : ks.st.cur.bytes ks.st.cur.i = c)
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) :
    tinyValueFuel S E ops (fuel + 1) ks = tinyLiteralStepKey S E ops ks := by
  unfold tinyValueFuel
  rw [if_neg hguard]
  rw [hbyte]
  rcases hc with rfl | rfl | rfl <;> simp

private theorem tinyLiteralStepKey_true_of
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState}
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x74)
    (hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
      [0x74, 0x72, 0x75, 0x65] = true)
    (hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n)
    (hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false))
    {o : ObjId} {ks' : TinyKeyClientState}
    (hok : ops.newTrue
      { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + 4 } } } =
        (.ok o, ks')) :
    tinyLiteralStepKey S E ops ks = (.ok o, ks') := by
  unfold tinyLiteralStepKey
  dsimp only
  rw [if_neg (by omega : ¬ ks.st.cur.i ≥ ks.st.cur.n)]
  have htext : tinyLiteralTextFor (ks.st.cur.bytes ks.st.cur.i) =
      [0x74, 0x72, 0x75, 0x65] := by
    rw [hbyte]
    decide
  rw [htext]
  simp only [List.length_cons, List.length_nil]
  rw [if_neg (by omega : ¬ ks.st.cur.i + 4 > ks.st.cur.n)]
  rw [if_neg (by simp [hmatch])]
  rw [if_neg hrun]
  rw [hbyte]
  rw [if_pos (by decide : (0x74 : UInt8) = 0x74)]
  rw [hok]
  rfl

private theorem tinyLiteralStepKey_false_of
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState}
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x66)
    (hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
      [0x66, 0x61, 0x6C, 0x73, 0x65] = true)
    (hlen : ks.st.cur.i + 5 ≤ ks.st.cur.n)
    (hrun : ¬ (ks.st.cur.i + 5 < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 5)) = false))
    {o : ObjId} {ks' : TinyKeyClientState}
    (hok : ops.newFalse
      { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + 5 } } } =
        (.ok o, ks')) :
    tinyLiteralStepKey S E ops ks = (.ok o, ks') := by
  unfold tinyLiteralStepKey
  dsimp only
  rw [if_neg (by omega : ¬ ks.st.cur.i ≥ ks.st.cur.n)]
  have htext : tinyLiteralTextFor (ks.st.cur.bytes ks.st.cur.i) =
      [0x66, 0x61, 0x6C, 0x73, 0x65] := by
    rw [hbyte]
    decide
  rw [htext]
  simp only [List.length_cons, List.length_nil]
  rw [if_neg (by omega : ¬ ks.st.cur.i + 5 > ks.st.cur.n)]
  rw [if_neg (by simp [hmatch])]
  rw [if_neg hrun]
  rw [hbyte]
  rw [if_neg (by decide : ¬ (0x66 : UInt8) = 0x74)]
  rw [if_pos (by decide : (0x66 : UInt8) = 0x66)]
  rw [hok]
  rfl

private theorem tinyLiteralStepKey_null_of
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState}
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x6E)
    (hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
      [0x6E, 0x75, 0x6C, 0x6C] = true)
    (hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n)
    (hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false))
    {o : ObjId} {ks' : TinyKeyClientState}
    (hok : ops.newNone
      { ks with st := { ks.st with cur := { ks.st.cur with i := ks.st.cur.i + 4 } } } =
        (.ok o, ks')) :
    tinyLiteralStepKey S E ops ks = (.ok o, ks') := by
  unfold tinyLiteralStepKey
  dsimp only
  rw [if_neg (by omega : ¬ ks.st.cur.i ≥ ks.st.cur.n)]
  have htext : tinyLiteralTextFor (ks.st.cur.bytes ks.st.cur.i) =
      [0x6E, 0x75, 0x6C, 0x6C] := by
    rw [hbyte]
    decide
  rw [htext]
  simp only [List.length_cons, List.length_nil]
  rw [if_neg (by omega : ¬ ks.st.cur.i + 4 > ks.st.cur.n)]
  rw [if_neg (by simp [hmatch])]
  rw [if_neg hrun]
  rw [hbyte]
  rw [if_neg (by decide : ¬ (0x6E : UInt8) = 0x74)]
  rw [if_neg (by decide : ¬ (0x6E : UInt8) = 0x66)]
  rw [hok]
  rfl

theorem tinyValueFuel_literal_branch (fuel : Nat) :
    TinyLiteralBranch fuel := by
  intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hlit
  have hi_lt : i < bs.length := by
    have h : i < bs.length := by
      cases hb : bs[i]? with
      | none =>
          unfold tinyLiteral at hlit
          rw [hb] at hlit
          simp at hlit
      | some c =>
          exact (ByteString.getElem?_eq_some_iff.mp hb).1
    exact h
  have hcur_lt : ks.st.cur.i < ks.st.cur.n := by omega
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by omega
  have hlitOrig := hlit
  cases hb : bs[i]? with
  | none => simp [tinyLiteral, hb] at hlit
  | some c =>
    by_cases hc74 : c = 0x74
    · subst c
      have hlit0 : tinyLit bs i [0x74, 0x72, 0x75, 0x65] (.bool true) =
          some (v, j) := by
        simpa [tinyLiteral, hb] using hlitOrig
      have hlit := hlit0
      obtain ⟨hv, hp, hj⟩ := tinyLit_spec hlit
      subst hv
      simp only [List.length_cons, List.length_nil] at hj
      subst hj
      have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x74 := by
        rw [hbytes, hi]
        unfold tinyByteAt
        rw [hb]
        rfl
      have hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
          [0x74, 0x72, 0x75, 0x65] = true := by
        have h := tinyMatchBytesFrom_of_hasPrefix (bs := bs) (i := i) hp
        simpa [hbytes, hi] using h
      have hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n := by
        have h := hasPrefix_length_le hp (by rw [literal_length]; decide)
        rw [literal_length] at h
        rw [hi, hn]
        simpa using h
      have hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
          tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false) := by
        rintro ⟨hlt4, hfalse⟩
        have hltb : i + 4 < bs.length := by rw [hi] at hlt4; omega
        have hsome : bs[i + 4]? = some (bs[i + 4]) :=
          ByteString.getElem?_eq_getElem
            (by simpa [ByteString.length_eq_size] using hltb)
        have hr := tinyLit_runEnd hlit0 hsome
        have hbytes4 : ks.st.cur.bytes (ks.st.cur.i + 4) = bs[i + 4] := by
          rw [hbytes, hi]
          unfold tinyByteAt
          rw [hsome]
          rfl
        have htrue : tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = true := by
          simpa [tinyIsRunEnd, hbytes4] using hr
        rw [htrue] at hfalse
        cases hfalse
      let ksPos := { ks with st := { ks.st with
        cur := { ks.st.cur with i := ks.st.cur.i + 4 } } }
      have hkeyPos : TinyKeyInvariant tinySingletons m0 ksPos :=
        tinyKeyInvariant_cursorPos hinv (by omega)
      let ksT : TinyKeyClientState :=
        { ksPos with st := { ksPos.st with
          inv := ksPos.st.inv.retainCachedModel tinySingletons.true } }
      obtain ⟨hokEq, hframe⟩ :=
        shippedTinyValueOps_spec.newTrue_eq (m0 := m0) (ks := ksPos) hkeyPos
      have hokEq' : shippedTinyValueOps.newTrue ksPos =
          (.ok tinySingletons.true, ksT) := hokEq
      have hstep : tinyLiteralStepKey tinySingletons dictEnv shippedTinyValueOps ks =
          (.ok tinySingletons.true, ksT) :=
        tinyLiteralStepKey_true_of (ops := shippedTinyValueOps) (ks := ks)
          hbyte hmatch hlen hrun hokEq'
      have hpostLit : TinyMethodOkPost tinySingletons m0 ks
          tinySingletons.true ksT := by
        have h := (tinyLiteralStepKey_contract (S := tinySingletons) (E := dictEnv)
          (ops := shippedTinyValueOps) shippedTinyValueOps_spec m0 ks
          hinv hitems herr hcur_lt (by rw [hn]; exact hbound)).1
          tinySingletons.true (by rw [hstep])
        simpa [hstep] using h
      have hpresLit : TinyHeapPreserved ks ksT :=
        TinyHeapPreserved.of_retain rfl rfl
      refine ⟨tinySingletons.true, ksT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tinyValueFuel_literal_dispatch hguard hbyte (Or.inl rfl)]
        exact hstep
      · simp [ksT, ksPos, hi]
      · simp [ksT, ksPos, hn]
      · simp [ksT, ksPos, hbytes]
      · unfold TinyValueDenotes
        refine ParserValueDenotes.bool (S := tinySingletons) (m := Mem.empty)
          (st := tinyInvState ksT.st.inv) (o := tinySingletons.true) (b := true)
          rfl ?_
        exact cellIs_true_of_multiSafe hframe.1.tiny.multiSafe
      · exact hpostLit
      · refine ⟨hpresLit, ?_, ?_⟩
        · intro hcont
          simpa [ksT] using
            TinyKeyCacheContent.transport_inv (S := tinySingletons) (m0 := m0)
              hinv hpostLit.1 rfl rfl hcont hpresLit
        · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hc66 : c = 0x66
      · subst c
        have hlit0 : tinyLit bs i [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) =
            some (v, j) := by
          simpa [tinyLiteral, hb, hc74] using hlitOrig
        have hlit := hlit0
        obtain ⟨hv, hp, hj⟩ := tinyLit_spec hlit
        subst hv
        simp only [List.length_cons, List.length_nil] at hj
        subst hj
        have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x66 := by
          rw [hbytes, hi]
          unfold tinyByteAt
          rw [hb]
          rfl
        have hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
            [0x66, 0x61, 0x6C, 0x73, 0x65] = true := by
          have h := tinyMatchBytesFrom_of_hasPrefix (bs := bs) (i := i) hp
          simpa [hbytes, hi] using h
        have hlen : ks.st.cur.i + 5 ≤ ks.st.cur.n := by
          have h := hasPrefix_length_le hp (by rw [literal_length]; decide)
          rw [literal_length] at h
          rw [hi, hn]
          simpa using h
        have hrun : ¬ (ks.st.cur.i + 5 < ks.st.cur.n ∧
            tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 5)) = false) := by
          rintro ⟨hlt5, hfalse⟩
          have hltb : i + 5 < bs.length := by rw [hi] at hlt5; omega
          have hsome : bs[i + 5]? = some (bs[i + 5]) :=
            ByteString.getElem?_eq_getElem
              (by simpa [ByteString.length_eq_size] using hltb)
          have hr := tinyLit_runEnd hlit0 hsome
          have hbytes5 : ks.st.cur.bytes (ks.st.cur.i + 5) = bs[i + 5] := by
            rw [hbytes, hi]
            unfold tinyByteAt
            rw [hsome]
            rfl
          have htrue : tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 5)) = true := by
            simpa [tinyIsRunEnd, hbytes5] using hr
          rw [htrue] at hfalse
          cases hfalse
        let ksPos := { ks with st := { ks.st with
          cur := { ks.st.cur with i := ks.st.cur.i + 5 } } }
        have hkeyPos : TinyKeyInvariant tinySingletons m0 ksPos :=
          tinyKeyInvariant_cursorPos hinv (by omega)
        let ksF : TinyKeyClientState :=
          { ksPos with st := { ksPos.st with
            inv := ksPos.st.inv.retainCachedModel tinySingletons.false } }
        obtain ⟨hokEq, hframe⟩ :=
          shippedTinyValueOps_spec.newFalse_eq (m0 := m0) (ks := ksPos) hkeyPos
        have hokEq' : shippedTinyValueOps.newFalse ksPos =
            (.ok tinySingletons.false, ksF) := hokEq
        have hstep : tinyLiteralStepKey tinySingletons dictEnv shippedTinyValueOps ks =
            (.ok tinySingletons.false, ksF) :=
          tinyLiteralStepKey_false_of (ops := shippedTinyValueOps) (ks := ks)
            hbyte hmatch hlen hrun hokEq'
        have hpostLit : TinyMethodOkPost tinySingletons m0 ks
            tinySingletons.false ksF := by
          have h := (tinyLiteralStepKey_contract (S := tinySingletons) (E := dictEnv)
            (ops := shippedTinyValueOps) shippedTinyValueOps_spec m0 ks
            hinv hitems herr hcur_lt (by rw [hn]; exact hbound)).1
            tinySingletons.false (by rw [hstep])
          simpa [hstep] using h
        have hpresLit : TinyHeapPreserved ks ksF :=
          TinyHeapPreserved.of_retain rfl rfl
        refine ⟨tinySingletons.false, ksF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tinyValueFuel_literal_dispatch hguard hbyte (Or.inr (Or.inl rfl))]
          exact hstep
        · simp [ksF, ksPos, hi]
        · simp [ksF, ksPos, hn]
        · simp [ksF, ksPos, hbytes]
        · unfold TinyValueDenotes
          refine ParserValueDenotes.bool (S := tinySingletons) (m := Mem.empty)
            (st := tinyInvState ksF.st.inv) (o := tinySingletons.false) (b := false)
            rfl ?_
          exact cellIs_false_of_multiSafe hframe.1.tiny.multiSafe
        · exact hpostLit
        · refine ⟨hpresLit, ?_, ?_⟩
          · intro hcont
            simpa [ksF] using
              TinyKeyCacheContent.transport_inv (S := tinySingletons) (m0 := m0)
                hinv hpostLit.1 rfl rfl hcont hpresLit
          · exact Or.inr (Or.inr (Or.inr rfl))
      · by_cases hc6e : c = 0x6E
        · subst c
          have hlit0 : tinyLit bs i [0x6E, 0x75, 0x6C, 0x6C] .null =
              some (v, j) := by
            simpa [tinyLiteral, hb, hc74, hc66] using hlitOrig
          have hlit := hlit0
          obtain ⟨hv, hp, hj⟩ := tinyLit_spec hlit
          subst hv
          simp only [List.length_cons, List.length_nil] at hj
          subst hj
          have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x6E := by
            rw [hbytes, hi]
            unfold tinyByteAt
            rw [hb]
            rfl
          have hmatch : tinyMatchBytesFrom ks.st.cur.bytes ks.st.cur.i
              [0x6E, 0x75, 0x6C, 0x6C] = true := by
            have h := tinyMatchBytesFrom_of_hasPrefix (bs := bs) (i := i) hp
            simpa [hbytes, hi] using h
          have hlen : ks.st.cur.i + 4 ≤ ks.st.cur.n := by
            have h := hasPrefix_length_le hp (by rw [literal_length]; decide)
            rw [literal_length] at h
            rw [hi, hn]
            simpa using h
          have hrun : ¬ (ks.st.cur.i + 4 < ks.st.cur.n ∧
              tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = false) := by
            rintro ⟨hlt4, hfalse⟩
            have hltb : i + 4 < bs.length := by rw [hi] at hlt4; omega
            have hsome : bs[i + 4]? = some (bs[i + 4]) :=
              ByteString.getElem?_eq_getElem
                (by simpa [ByteString.length_eq_size] using hltb)
            have hr := tinyLit_runEnd hlit0 hsome
            have hbytes4 : ks.st.cur.bytes (ks.st.cur.i + 4) = bs[i + 4] := by
              rw [hbytes, hi]
              unfold tinyByteAt
              rw [hsome]
              rfl
            have htrue : tinyIsRunEnd (ks.st.cur.bytes (ks.st.cur.i + 4)) = true := by
              simpa [tinyIsRunEnd, hbytes4] using hr
            rw [htrue] at hfalse
            cases hfalse
          let ksPos := { ks with st := { ks.st with
            cur := { ks.st.cur with i := ks.st.cur.i + 4 } } }
          have hkeyPos : TinyKeyInvariant tinySingletons m0 ksPos :=
            tinyKeyInvariant_cursorPos hinv (by omega)
          let ksN : TinyKeyClientState :=
            { ksPos with st := { ksPos.st with
              inv := ksPos.st.inv.retainCachedModel tinySingletons.none } }
          obtain ⟨hokEq, hframe⟩ :=
            shippedTinyValueOps_spec.newNone_eq (m0 := m0) (ks := ksPos) hkeyPos
          have hokEq' : shippedTinyValueOps.newNone ksPos =
              (.ok tinySingletons.none, ksN) := hokEq
          have hstep : tinyLiteralStepKey tinySingletons dictEnv shippedTinyValueOps ks =
              (.ok tinySingletons.none, ksN) :=
            tinyLiteralStepKey_null_of (ops := shippedTinyValueOps) (ks := ks)
              hbyte hmatch hlen hrun hokEq'
          have hpostLit : TinyMethodOkPost tinySingletons m0 ks
              tinySingletons.none ksN := by
            have h := (tinyLiteralStepKey_contract (S := tinySingletons) (E := dictEnv)
              (ops := shippedTinyValueOps) shippedTinyValueOps_spec m0 ks
              hinv hitems herr hcur_lt (by rw [hn]; exact hbound)).1
              tinySingletons.none (by rw [hstep])
            simpa [hstep] using h
          have hpresLit : TinyHeapPreserved ks ksN :=
            TinyHeapPreserved.of_retain rfl rfl
          refine ⟨tinySingletons.none, ksN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [tinyValueFuel_literal_dispatch hguard hbyte (Or.inr (Or.inr rfl))]
            exact hstep
          · simp [ksN, ksPos, hi]
          · simp [ksN, ksPos, hn]
          · simp [ksN, ksPos, hbytes]
          · unfold TinyValueDenotes
            refine ParserValueDenotes.nullObject (S := tinySingletons) (m := Mem.empty)
              (st := tinyInvState ksN.st.inv) (o := tinySingletons.none) rfl ?_
            exact cellIs_none_of_multiSafe hframe.1.tiny.multiSafe
          · exact hpostLit
          · refine ⟨hpresLit, ?_, ?_⟩
            · intro hcont
              simpa [ksN] using
                TinyKeyCacheContent.transport_inv (S := tinySingletons) (m0 := m0)
                  hinv hpostLit.1 rfl rfl hcont hpresLit
            · exact Or.inr (Or.inl rfl)
        · exfalso
          have hbad := hlitOrig
          simp [tinyLiteral, hb, hc74, hc66, hc6e] at hbad

/-! ## Source-model plumbing for the remaining branches -/

private theorem tinyFoldlMaxAcc_le (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl (fun a b => Nat.max a b) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons a rest ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc a) (ih (Nat.max acc a))

private theorem tinyFoldlMaxMono (l : List Nat) {acc₁ acc₂ : Nat}
    (h : acc₁ ≤ acc₂) :
    l.foldl (fun a b => Nat.max a b) acc₁ ≤
      l.foldl (fun a b => Nat.max a b) acc₂ := by
  induction l generalizing acc₁ acc₂ with
  | nil => exact h
  | cons a rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (Nat.max_le.mpr
        ⟨Nat.le_trans h (Nat.le_max_left acc₂ a), Nat.le_max_right acc₂ a⟩)

private theorem tinyFoldlMaxMem (l : List Nat) (x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl (fun a b => Nat.max a b) 0 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with hxa | hxr
      · rw [hxa]
        exact Nat.le_trans (Nat.le_max_right 0 a)
          (tinyFoldlMaxAcc_le rest (Nat.max 0 a))
      · exact Nat.le_trans (ih hxr)
          (tinyFoldlMaxMono rest (Nat.le_max_left 0 a))

private theorem tinyFreshObjId_gt_local {s : Invocation} {x : ObjId}
    (hx : x ∈ s.heap.objects) : x < freshObjId s := by
  unfold freshObjId
  exact Nat.lt_succ_of_le (tinyFoldlMaxMem s.heap.objects x hx)

private theorem tinyFreshObjId_notMemObjects_local {s : Invocation} :
    freshObjId s ∉ s.heap.objects := by
  intro hx
  exact Nat.lt_irrefl _ (tinyFreshObjId_gt_local hx)

private theorem tinyResultRoot_fresh (ks : TinyKeyClientState) :
    TinyResultRoot ks (freshObjId ks.st.inv) := by
  left
  exact Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local

private theorem heap_lookup_fresh_alloc (s : Invocation) (obj : PyObject) :
    (s.alloc (freshObjId s) obj).heap.lookup (freshObjId s) =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none
    (Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local)]
  simp

private theorem listInstall_fresh_empty_cell (s : Invocation) :
    ∃ c : HeapObject,
      (listInstall (s.alloc (freshObjId s) (.list []))
        (freshObjId s) []).heap.lookup (freshObjId s) = some c ∧
      c.obj = .list [] := by
  have hlook0 := heap_lookup_fresh_alloc s (.list [])
  refine ⟨{ obj := .list [], refcnt := 1, immortal := false }, ?_, rfl⟩
  unfold listInstall
  rw [Heap.lookup_modify_map_some _ _ _ hlook0]
  simp [listSlotChildren]

private theorem alloc_fresh_dict_cell (s : Invocation) :
    ∃ c : HeapObject,
      (s.alloc (freshObjId s) (.dict [])).heap.lookup (freshObjId s) = some c ∧
      c.obj = .dict [] := by
  have hlook0 := heap_lookup_fresh_alloc s (.dict [])
  exact ⟨_, hlook0, rfl⟩

private theorem shipped_newList_eq (ks : TinyKeyClientState)
    (slots : List (Option ObjId)) :
    shippedTinyValueOps.newList ks slots =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
           inv := listInstall
             (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
             (freshObjId ks.st.inv) slots,
           items := [] } }) := by
  rfl

private theorem shipped_newDict_empty_eq (ks : TinyKeyClientState) :
    shippedTinyValueOps.newDict ks [] =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
           inv := ks.st.inv.alloc (freshObjId ks.st.inv) (.dict []),
           items := [] } }) := by
  rfl
private theorem alloc_fresh_heapPreserved (s : Invocation) (obj : PyObject) :
    TinyHeapCellPreserved s (s.alloc (freshObjId s) obj) := by
  intro x c h
  have hx : x ≠ freshObjId s := by
    intro hx
    have hmem : x ∈ s.heap.objects :=
      List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup h)
    exact tinyFreshObjId_notMemObjects_local (hx ▸ hmem)
  refine ⟨c, ?_, rfl⟩
  unfold Invocation.alloc
  exact Heap.lookup_append_of_some h (freshObjId s, _)

private theorem raise_heapPreserved (s : Invocation) (e : PyErr) :
    TinyHeapCellPreserved s (s.raise e) := by
  intro x c h
  exact ⟨c, h, rfl⟩

private theorem listInstall_alloc_fresh_heapPreserved (s : Invocation)
    (slots : List (Option ObjId)) :
    TinyHeapCellPreserved s
      (listInstall (s.alloc (freshObjId s) (.list []))
        (freshObjId s) slots) := by
  intro x c h
  have hxmem : x ∈ s.heap.objects :=
    List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup h)
  have hx : x ≠ freshObjId s := fun heq =>
    tinyFreshObjId_notMemObjects_local (heq ▸ hxmem)
  rcases alloc_fresh_heapPreserved s (.list []) x c h with ⟨c₀, h₀, ho₀⟩
  unfold listInstall
  refine ⟨c₀, ?_, ho₀⟩
  rw [Heap.lookup_modify_of_ne _ _ _ hx]
  exact h₀

private theorem listInstall_fresh_cell (s : Invocation)
    (slots : List (Option ObjId)) :
    ∃ c : HeapObject,
      (listInstall (s.alloc (freshObjId s) (.list []))
        (freshObjId s) slots).heap.lookup (freshObjId s) = some c ∧
      c.obj = .list (listSlotChildren slots) := by
  have hlook0 := heap_lookup_fresh_alloc s (.list [])
  refine ⟨{ obj := .list (listSlotChildren slots), refcnt := 1, immortal := false },
    ?_, rfl⟩
  unfold listInstall
  rw [Heap.lookup_modify_map_some _ _ _ hlook0]
  simp

theorem TinyHeapPreserved.of_alloc_fresh_ids {ks ks' : TinyKeyClientState}
    (obj : PyObject) (hch : obj.children = [])
    (hinv : ks'.st.inv = ks.st.inv.alloc (freshObjId ks.st.inv) obj)
    (hids : ks'.kc.ids = ks.kc.ids) :
    TinyHeapPreserved ks ks' where
  cell := by
    intro x c h
    refine Or.inr ?_
    rw [hinv]
    exact alloc_fresh_heapPreserved ks.st.inv obj x c h
  del_cache := by
    intro x c h hnone
    rw [hinv] at hnone
    rcases alloc_fresh_heapPreserved ks.st.inv obj x c h with ⟨c', h', _⟩
    rw [h'] at hnone
    cases hnone
  cacheFresh := fun x hx => Or.inl (by rw [← hids]; exact hx)
  cacheRefs := by
    intro x _ hge _
    exact Nat.le_trans (by simpa [TinyCellRefs] using hge)
      (by simpa [TinyCellRefs, hinv] using
        (alloc_fresh_refs ks.st.inv obj hch x))
  freshMono := by
    rw [hinv, freshObjId_alloc_fresh_eq]
    exact Nat.le_succ _
  absentBelow := by
    intro x hlt hnone
    rw [hinv]
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none hnone]
    have hne : x ≠ freshObjId ks.st.inv := Nat.ne_of_lt hlt
    simp [hne]

theorem TinyHeapPreserved.of_alloc_fresh {ks ks' : TinyKeyClientState}
    (obj : PyObject) (hch : obj.children = [])
    (hinv : ks'.st.inv = ks.st.inv.alloc (freshObjId ks.st.inv) obj)
    (hkc : ks'.kc = ks.kc) :
    TinyHeapPreserved ks ks' where
  cell := by
    intro x c h
    refine Or.inr ?_
    rw [hinv]
    exact alloc_fresh_heapPreserved ks.st.inv obj x c h
  del_cache := by
    intro x c h hnone
    rw [hinv] at hnone
    rcases alloc_fresh_heapPreserved ks.st.inv obj x c h with ⟨c', h', _⟩
    rw [h'] at hnone
    cases hnone
  cacheFresh := fun x hx => Or.inl (by rw [hkc] at hx; exact hx)
  cacheRefs := by
    intro x _ hge _
    exact Nat.le_trans (by simpa [TinyCellRefs] using hge)
      (by simpa [TinyCellRefs, hinv] using
        (alloc_fresh_refs ks.st.inv obj hch x))
  freshMono := by
    rw [hinv, freshObjId_alloc_fresh_eq]
    exact Nat.le_succ _
  absentBelow := by
    intro x hlt hnone
    rw [hinv]
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none hnone]
    have hne : x ≠ freshObjId ks.st.inv := Nat.ne_of_lt hlt
    simp [hne]

private theorem shipped_newList_heapPreserved (ks : TinyKeyClientState)
    (slots : List (Option ObjId)) :
    TinyHeapCellPreserved ks.st.inv
      (listInstall (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
        (freshObjId ks.st.inv) slots) :=
  listInstall_alloc_fresh_heapPreserved ks.st.inv slots

private theorem shippedNewAscii_heapPreserved (ks : TinyKeyClientState)
    (bytes : List UInt8) (len : Nat) {out : Except Fail ObjId}
    {ks' : TinyKeyClientState}
    (h : shippedNewAscii ks bytes len = (out, ks')) :
    TinyHeapPreserved ks ks' := by
  unfold shippedNewAscii at h
  by_cases hok : tinyAsciiCodePointsOkB bytes len = true
  · rw [if_pos hok] at h
    cases h
    exact TinyHeapPreserved.of_alloc_fresh (.str ⟨.ascii, tinyAsciiCodePoints bytes len⟩)
      (by simp [PyObject.children]) rfl rfl
  · rw [if_neg hok] at h
    cases h
    exact TinyHeapPreserved.of_same_heap rfl rfl rfl

private theorem shippedNewUnicodeKnown_heapPreserved (ks : TinyKeyClientState)
    (bytes : List UInt8) (len nchars maxchar : Nat) {out : Except Fail ObjId}
    {ks' : TinyKeyClientState}
    (h : shippedNewUnicodeKnown ks bytes len nchars maxchar = (out, ks')) :
    TinyHeapPreserved ks ks' := by
  unfold shippedNewUnicodeKnown at h
  by_cases hwide : unicodeWidthC maxchar ≤ 0x7F
  · rw [if_pos hwide] at h
    by_cases hok : tinyAsciiCodePointsOkB bytes len = true
    · rw [if_pos hok] at h
      cases h
      exact TinyHeapPreserved.of_alloc_fresh
        (.str ⟨.ascii, tinyAsciiCodePoints bytes len⟩)
        (by simp [PyObject.children]) rfl rfl
    · rw [if_neg hok] at h
      cases h
      exact TinyHeapPreserved.of_same_heap rfl rfl rfl
  · rw [if_neg hwide] at h
    by_cases hok : tinyKnownCodePointsOkB bytes len nchars maxchar = true
    · rw [if_pos hok] at h
      cases h
      exact TinyHeapPreserved.of_alloc_fresh
        (.str ⟨StrKind.ofMaxChar (unicodeWidthC maxchar),
          tinyKnownCodePoints bytes len maxchar⟩)
        (by simp [PyObject.children]) rfl rfl
    · rw [if_neg hok] at h
      cases h
      exact TinyHeapPreserved.of_same_heap rfl rfl rfl

private theorem shippedNewUnicodeFromCodes_heapPreserved (ks : TinyKeyClientState)
    (codes : List Nat) (nchars maxchar : Nat) {out : Except Fail ObjId}
    {ks' : TinyKeyClientState}
    (h : shippedNewUnicodeFromCodes ks codes nchars maxchar = (out, ks')) :
    TinyHeapPreserved ks ks' := by
  unfold shippedNewUnicodeFromCodes at h
  by_cases hok : tinyFromCodesCodePointsOkB codes nchars maxchar = true
  · rw [if_pos hok] at h
    cases h
    exact TinyHeapPreserved.of_alloc_fresh
      (.str ⟨StrKind.ofMaxChar (unicodeCallMaxchar maxchar),
        tinyFromCodesCodePoints codes nchars maxchar⟩)
      (by simp [PyObject.children]) rfl rfl
  · rw [if_neg hok] at h
    cases h
    exact TinyHeapPreserved.of_same_heap rfl rfl rfl

private theorem shippedNewSigned_heapPreserved (ks : TinyKeyClientState) (v : Int)
    {out : Except Fail ObjId} {ks' : TinyKeyClientState}
    (h : shippedNewSigned ks v = (out, ks')) :
    TinyHeapPreserved ks ks' := by
  unfold shippedNewSigned at h
  cases h
  exact TinyHeapPreserved.of_alloc_fresh (.int (PyLong.ofInt v))
    (by simp [PyObject.children]) rfl rfl

private theorem shippedNewUnsigned_heapPreserved (ks : TinyKeyClientState)
    (v : Nat) {out : Except Fail ObjId} {ks' : TinyKeyClientState}
    (h : shippedNewUnsigned ks v = (out, ks')) :
    TinyHeapPreserved ks ks' := by
  unfold shippedNewUnsigned at h
  cases h
  exact TinyHeapPreserved.of_alloc_fresh (.int (PyLong.ofNat v))
    (by simp [PyObject.children]) rfl rfl

private theorem shippedNewFloat_heapPreserved (ks : TinyKeyClientState) (bits : Int)
    {out : Except Fail ObjId} {ks' : TinyKeyClientState}
    (h : shippedNewFloat ks bits = (out, ks')) :
    TinyHeapPreserved ks ks' := by
  unfold shippedNewFloat at h
  cases h
  exact TinyHeapPreserved.of_alloc_fresh
    (.float (Float.ofBits (UInt64.ofNat bits.toNat)))
    (by simp [PyObject.children]) rfl rfl

private theorem heap_edgeCount_modify_list_set {h : Heap} {l : ObjId}
    {c : HeapObject} {children : List ObjId}
    (hl : h.lookup l = some c) (hc : c.obj = .list []) (x : ObjId) :
    (h.modify l (fun e => { e with obj := .list children })).edgeCount x =
      h.edgeCount x + children.occurs x := by
  have hmod := Heap.edgeCount_modify_of_lookup_add h l
    (fun e => { e with obj := .list children }) hl x
  have hold : (c.obj.children.filter (fun c => decide (c = x))).length = 0 := by
    rw [hc]; simp [PyObject.children]
  have hnew : ((({ c with obj := .list children } : HeapObject).obj.children.filter
      (fun c => decide (c = x))).length) = children.occurs x := by
    simp [PyObject.children, List.occurs]
  rw [hold, hnew] at hmod
  omega

private theorem alloc_edgeCount_eq (s : Invocation) (obj : PyObject)
    (hch : obj.children = []) (x : ObjId) :
    (s.alloc (freshObjId s) obj).heap.edgeCount x = s.heap.edgeCount x := by
  unfold Invocation.alloc Heap.edgeCount
  rw [List.map_append]
  simp [hch]

private theorem listInstall_objects_eq (s : Invocation) (l : ObjId)
    (slots : List (Option ObjId)) :
    (listInstall s l slots).heap.objects = s.heap.objects := by
  unfold listInstall
  exact Heap.objects_modify _ _ _

theorem TinyHeapPreserved.of_newList {ks ks' : TinyKeyClientState}
    (slots : List (Option ObjId))
    (hslotBound : ∀ x : ObjId,
      (listSlotChildren slots).occurs x ≤ ks.st.inv.owned.occurs x)
    (hinv : ks'.st.inv =
      listInstall (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
        (freshObjId ks.st.inv) slots)
    (hkc : ks'.kc = ks.kc) :
    TinyHeapPreserved ks ks' where
  cell := by
    intro x c h
    refine Or.inr ?_
    rw [hinv]
    exact listInstall_alloc_fresh_heapPreserved ks.st.inv slots x c h
  del_cache := by
    intro x c h hnone
    rw [hinv] at hnone
    rcases listInstall_alloc_fresh_heapPreserved ks.st.inv slots x c h with
      ⟨c', h', _⟩
    rw [h'] at hnone
    cases hnone
  cacheFresh := fun x hx => Or.inl (by rw [hkc] at hx; exact hx)
  cacheRefs := by
    intro x _ hge _
    rw [TinyCellRefs] at hge ⊢
    rw [hinv]
    let s := ks.st.inv
    let f := freshObjId s
    have hge' : 2 ≤ s.heap.edgeCount x + s.owned.occurs x := by
      simpa [s] using hge
    have hl0 : (s.alloc f (.list [])).heap.lookup f = some
        { obj := .list [], refcnt := 1, immortal := false } := by
      simpa [f] using heap_lookup_fresh_alloc s (.list [])
    have hEdges := heap_edgeCount_modify_list_set
      (h := (s.alloc f (.list [])).heap) (l := f)
      (c := { obj := .list [], refcnt := 1, immortal := false })
      (children := listSlotChildren slots) hl0 rfl x
    have hAllocEdges := alloc_edgeCount_eq s (.list []) rfl x
    have hOwnBoundAll : ∀ y : ObjId,
        (listSlotChildren slots).occurs y ≤
          (s.alloc f (.list [])).owned.occurs y := by
      intro y
      unfold Invocation.alloc
      change (listSlotChildren slots).occurs y ≤ (f :: s.owned).occurs y
      rw [List.occurs_cons]
      have hb : (listSlotChildren slots).occurs y ≤ s.owned.occurs y :=
        hslotBound y
      omega
    have hOwnBoundX := hOwnBoundAll x
    have hOcc := removeSlots_occurs (owned := (s.alloc f (.list [])).owned)
      (ids := listSlotChildren slots) (x := x) hOwnBoundAll
    have hOwnExpand : ((s.alloc f (.list [])).owned).occurs x =
        s.owned.occurs x + (if x = f then 1 else 0) := by
      unfold Invocation.alloc
      change (f :: s.owned).occurs x = s.owned.occurs x + (if x = f then 1 else 0)
      rw [List.occurs_cons]
      by_cases h : f = x
      · have hx : x = f := h.symm
        rw [if_pos h, if_pos hx]
        omega
      · have hx : ¬ x = f := fun hh => h hh.symm
        rw [if_neg h, if_neg hx]
        omega
    simp only [listInstall]
    change 2 ≤
      ((s.alloc f (.list [])).heap.modify f
        (fun c => { c with obj := .list (listSlotChildren slots) })).edgeCount x +
      (removeSlots (s.alloc f (.list [])).owned (listSlotChildren slots)).occurs x
    rw [hEdges, hAllocEdges, hOcc, hOwnExpand]
    omega
  freshMono := by
    rw [hinv]
    have hObj := listInstall_objects_eq
      (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
      (freshObjId ks.st.inv) slots
    have hEq : freshObjId
        (listInstall (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
          (freshObjId ks.st.inv) slots) =
        freshObjId (ks.st.inv.alloc (freshObjId ks.st.inv) (.list [])) :=
      freshObjId_eq_of_objects_eq hObj
    rw [hEq, freshObjId_alloc_fresh_eq]
    exact Nat.le_succ _
  absentBelow := by
    intro x hlt hnone
    rw [hinv]
    unfold listInstall
    have hne : x ≠ freshObjId ks.st.inv := Nat.ne_of_lt hlt
    rw [Heap.lookup_modify_of_ne _ _ _ hne]
    unfold Invocation.alloc
    rw [Heap.lookup_append_of_none hnone]
    simp [hne]

private theorem heap_edgeCount_eraseId_eq_of_lookup_children_nil {h : Heap}
    {o x : ObjId} {e : HeapObject}
    (hnd : h.objects.Nodup) (hl : h.lookup o = some e)
    (hch : e.obj.children = []) :
    (h.eraseId o).edgeCount x = h.edgeCount x := by
  induction h with
  | nil => simp [Heap.lookup] at hl
  | cons p rest ih =>
      obtain ⟨i, c⟩ := p
      simp only [Heap.lookup] at hl
      rw [Heap.objects] at hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnotmem, hndRest⟩ := hnd
      have hnot : ∀ q ∈ rest, q.1 ≠ i := by
        intro q hq heq
        exact hnotmem (List.mem_map.mpr ⟨q, hq, heq⟩)
      have hrest : rest.filter (fun e => !decide (e.1 = i)) = rest := by
        rw [List.filter_eq_self]
        intro q hq
        simp [hnot q hq]
      by_cases hio : i = o
      · subst hio
        rw [if_pos rfl] at hl
        have hce : c = e := Option.some.inj hl
        subst hce
        simp [Heap.eraseId, Heap.edgeCount, hrest, hch]
      · rw [if_neg hio] at hl
        have hrec := ih hndRest hl
        simpa [Heap.eraseId, Heap.edgeCount, hio, hrec]

private theorem Heap.edgeCount_dropEdge_of_children_nil {h : Heap}
    {o x : ObjId} {e : HeapObject}
    (hnd : h.objects.Nodup) (hl : h.lookup o = some e)
    (hch : e.obj.children = []) :
    (h.dropEdge o).edgeCount x = h.edgeCount x := by
  unfold Heap.dropEdge
  rw [hl]
  dsimp only
  by_cases himm : e.immortal = true
  · rw [if_pos himm]
  · rw [if_neg himm]
    by_cases hle : e.refcnt ≤ 1
    · rw [if_pos hle]
      exact heap_edgeCount_eraseId_eq_of_lookup_children_nil hnd hl hch
    · rw [if_neg hle]
      unfold Heap.decRef
      exact Heap.edgeCount_modify_of_obj
        (f := fun e => { e with refcnt := e.refcnt - 1 })
        (fun _ => rfl) x

private theorem retainCachedModel_edgeCount (s : Invocation) (o x : ObjId) :
    (s.retainCachedModel o).heap.edgeCount x = s.heap.edgeCount x := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none => rfl
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
      · rw [if_neg himm]
        change (s.acquire o).heap.edgeCount x = s.heap.edgeCount x
        unfold Invocation.acquire
        exact Heap.edgeCount_incRef s.heap o x

private theorem retainCachedModel_owned_occurs_of_ne (s : Invocation)
    {o x : ObjId} (hne : x ≠ o) :
    (s.retainCachedModel o).owned.occurs x = s.owned.occurs x := by
  have hlive : s.heap.live o = true ∨ s.heap.lookup o = none := by
    cases hl : s.heap.lookup o with
    | none => exact Or.inr rfl
    | some e => exact Or.inl (by unfold Heap.live; rw [hl]; rfl)
  rcases hlive with hlive | hnone
  · rw [retainCachedModel_owned_occurs_all hlive x]
    rw [if_neg hne, Nat.add_zero]
  · unfold Invocation.retainCachedModel
    rw [hnone]

private theorem retainCachedModel_refs_eq_of_ne (s : Invocation)
    {o x : ObjId} (hne : x ≠ o) :
    (s.retainCachedModel o).heap.edgeCount x +
        (s.retainCachedModel o).owned.occurs x =
      s.heap.edgeCount x + s.owned.occurs x := by
  rw [retainCachedModel_edgeCount, retainCachedModel_owned_occurs_of_ne s hne]

private theorem heap_dropEdge_deleted_refs_le {S : Singletons}
    {s : Invocation} (hs : Invocation.MultiSafe S s)
    {o x : ObjId} {c : HeapObject}
    (hlook : s.heap.lookup x = some c)
    (hnone : (s.heap.dropEdge o).lookup x = none) :
    x = o ∧ s.heap.edgeCount x + s.owned.occurs x ≤ 1 := by
  unfold Heap.dropEdge at hnone
  cases hl : s.heap.lookup o with
  | none =>
      rw [hl] at hnone
      simp only [Option.isNone, reduceCtorEq] at hnone
      rw [hlook] at hnone
      cases hnone
  | some e =>
      rw [hl] at hnone
      dsimp only at hnone
      by_cases himm : e.immortal = true
      · rw [if_pos himm] at hnone
        rw [hlook] at hnone
        cases hnone
      · rw [if_neg himm] at hnone
        by_cases hle : e.refcnt ≤ 1
        · rw [if_pos hle] at hnone
          have hxe : x = o := by
            by_cases hne' : x = o
            · exact hne'
            · rw [Heap.lookup_eraseId_of_ne s.heap hne'] at hnone
              rw [hlook] at hnone
              cases hnone
          refine ⟨hxe, ?_⟩
          rw [hxe]
          have hmem : (o, e) ∈ s.heap := Heap.mem_of_lookup hl
          have hbound := List.all_eq_true.mp hs.2.2.2.2 (o, e) hmem
          have hleRef : s.heap.edgeCount o + s.owned.occurs o ≤ e.refcnt := by
            rw [decide_eq_true_eq] at hbound
            rcases hbound with h | himmE
            · simpa [Invocation.referenceCountMulti, Invocation.multiplicity_eq_occurs]
                using h
            · exact absurd himmE himm
          omega
        · rw [if_neg hle] at hnone
          unfold Heap.decRef at hnone
          by_cases hxo : x = o
          · rw [hxo, Heap.lookup_modify_self, hl] at hnone
            cases hnone
          · rw [Heap.lookup_modify_of_ne s.heap o _ hxo] at hnone
            rw [hlook] at hnone
            cases hnone

private theorem keyCacheStore_deleted {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {bytes : List UInt8}
    {len : Nat} {obj x : ObjId} {c : HeapObject}
    (hv : KeyCacheValid S kc inv) (hlen : len ≤ bytes.length)
    (hfresh : obj ∉ kc.ids)
    (hlive : inv.heap.live obj = true) (herrObj : obj ∉ inv.errRefs)
    (hlook : inv.heap.lookup x = some c)
    (hnone : (keyCacheStore kc inv bytes len obj).2.heap.lookup x = none) :
    x ∈ kc.ids ∧ inv.heap.edgeCount x + inv.owned.occurs x ≤ 1 := by
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · have hout : keyCacheStore kc inv bytes len obj = (kc, inv) := by
      unfold keyCacheStore
      rw [if_pos hgate]
    rw [hout] at hnone
    rw [hlook] at hnone
    cases hnone
  · have hen : kc.enabled = true := by
      cases h : kc.enabled with
      | false => exact absurd (Or.inl h) hgate
      | true => rfl
    have hlenMax : len ≤ keyCacheMaxLen := by
      have hnot : ¬ keyCacheMaxLen < len := fun h => hgate (Or.inr h)
      omega
    have hpost := keyCacheStore_contract (S := S) (kc := kc) (inv := inv)
      (bytes := bytes) (len := len) (obj := obj) hv hlen
      (fun _ _ => hlive) (fun _ _ => herrObj)
    unfold KeyCacheStorePost at hpost
    dsimp only at hpost
    rcases hpost with ⟨-, -, -, -, -, -, -, hgatePost, henabledPost⟩
    rcases henabledPost hen hlenMax with ⟨-, -, hdedup, hnon⟩
    by_cases holdObj : keyCacheStoreOld kc bytes len = some obj
    · have hout := hdedup holdObj
      rw [hout] at hnone
      rw [hlook] at hnone
      cases hnone
    · obtain ⟨hocc, hshape, -⟩ := hnon holdObj
      cases hOld : keyCacheStoreOld kc bytes len with
      | none =>
          rw [hOld] at hshape
          obtain ⟨c', hlookRet, -⟩ :=
            retainCachedModel_heapPreserved inv obj x c hlook
          have hsome : (keyCacheStore kc inv bytes len obj).2.heap.lookup x =
              some c' := by
            rw [hshape]
            exact hlookRet
          rw [hsome] at hnone
          cases hnone
      | some o =>
          rw [hOld] at hshape
          have hneO : o ≠ obj := by
            intro hEq
            apply holdObj
            rw [hOld, hEq]
          obtain ⟨c', hlookRet, -⟩ :=
            retainCachedModel_heapPreserved inv obj x c hlook
          have hdropNone :
              ((inv.retainCachedModel obj).heap.dropEdge o).lookup x = none := by
            have hshape' : (keyCacheStore kc inv bytes len obj).2.heap.lookup x =
                ((inv.retainCachedModel obj).heap.dropEdge o).lookup x := by
              rw [hshape]
              rfl
            rw [hshape'] at hnone
            exact hnone
          have hmsRet : Invocation.MultiSafe S (inv.retainCachedModel obj) :=
            (retainCachedModel_multiSafe hv.multi_safe hlive).1
          obtain ⟨hxo, hrefs⟩ :=
            heap_dropEdge_deleted_refs_le hmsRet hlookRet hdropNone
          refine ⟨?_, ?_⟩
          · rw [hxo]
            exact keyCacheStoreOld_mem_ids hv hOld
          · rw [hxo] at hrefs ⊢
            have hEq := retainCachedModel_refs_eq_of_ne inv (o := obj) (x := o)
              hneO
            omega

private theorem keyCacheStore_edgeCount_eq {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {bytes : List UInt8}
    {len : Nat} {obj x : ObjId}
    (hv : KeyCacheValid S kc inv) (hc : TinyKeyCacheContent kc inv)
    (hlen : len ≤ bytes.length)
    (hlive : inv.heap.live obj = true) (herrObj : obj ∉ inv.errRefs)
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen) :
    (keyCacheStore kc inv bytes len obj).2.heap.edgeCount x =
      inv.heap.edgeCount x := by
  have hpost := keyCacheStore_contract (S := S) (kc := kc) (inv := inv)
    (bytes := bytes) (len := len) (obj := obj) hv hlen
    (fun _ _ => hlive) (fun _ _ => herrObj)
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨-, -, -, -, -, -, -, -, henabledPost⟩
  rcases henabledPost hen hlenMax with ⟨-, -, hdedup, hnon⟩
  by_cases holdObj : keyCacheStoreOld kc bytes len = some obj
  · rw [hdedup holdObj]
  · obtain ⟨-, hshape, -⟩ := hnon holdObj
    have hret := retainCachedModel_edgeCount inv obj x
    cases hOld : keyCacheStoreOld kc bytes len with
    | none =>
        rw [hOld] at hshape
        rw [hshape]
        exact hret
    | some o =>
        rw [hOld] at hshape
        have hOldSome : keyCacheStoreOld kc bytes len = some o := hOld
        obtain ⟨ps, hcell0⟩ := keyCacheStoreOld_cellIs_str hv hc hOldSome
        obtain ⟨c0, hl0, hobj0⟩ := hcell0
        obtain ⟨cR, hlookR, hobjR⟩ :=
          retainCachedModel_heapPreserved inv obj o c0 hl0
        have hch : cR.obj.children = [] := by
          rw [hobjR, hobj0]
          rfl
        have hndRet : (inv.retainCachedModel obj).heap.objects.Nodup := by
          rw [retainCachedModel_objects_eq]
          exact hv.multi_safe.1.objects_nodup
        have hdrop := Heap.edgeCount_dropEdge_of_children_nil
          (x := x) hndRet hlookR hch
        rw [hshape]
        change ((inv.retainCachedModel obj).heap.dropEdge o).edgeCount x =
          inv.heap.edgeCount x
        rw [hdrop, hret]

private theorem keyCacheStore_owned_occurs_kept {S : Singletons}
    {kc : GlobalKeyCache} {inv : Invocation} {bytes : List UInt8}
    {len : Nat} {obj x : ObjId}
    (hv : KeyCacheValid S kc inv) (hc : TinyKeyCacheContent kc inv)
    (hfresh : obj ∉ kc.ids) (hlen : len ≤ bytes.length)
    (hlive : inv.heap.live obj = true) (herrObj : obj ∉ inv.errRefs)
    (hen : kc.enabled = true) (hlenMax : len ≤ keyCacheMaxLen)
    (hxPre : x ∈ kc.ids)
    (hxPost : x ∈ (keyCacheStore kc inv bytes len obj).1.ids) :
    (keyCacheStore kc inv bytes len obj).2.owned.occurs x =
      inv.owned.occurs x := by
  have hpost := keyCacheStore_contract (S := S) (kc := kc) (inv := inv)
    (bytes := bytes) (len := len) (obj := obj) hv hlen
    (fun _ _ => hlive) (fun _ _ => herrObj)
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨-, -, -, -, -, -, -, -, henabledPost⟩
  rcases henabledPost hen hlenMax with ⟨-, -, hdedup, hnon⟩
  by_cases holdObj : keyCacheStoreOld kc bytes len = some obj
  · rw [hdedup holdObj]
  · obtain ⟨hocc, hshape, -⟩ := hnon holdObj
    have hxneObj : x ≠ obj := by
      intro hEq
      apply hfresh
      rw [← hEq]
      exact hxPre
    cases hOld : keyCacheStoreOld kc bytes len with
    | none =>
        have h := hocc x
        rw [hOld] at h
        simp only [if_neg hxneObj, Nat.add_zero, Nat.sub_zero] at h
        exact h
    | some o =>
        have hxo : x ≠ o := by
          intro hEq
          subst x
          have hle : kc.ids.occurs o ≤ 1 := hc.2.2 o
          have hpos : 1 ≤ kc.ids.occurs o := List.occurs_pos_of_mem hxPre
          have hones : kc.ids.occurs o = 1 := by omega
          have hoobj : o ≠ obj := by
            intro h
            exact hxneObj h
          have houtOcc := keyCacheStore_ids_occurs_enabled (S := S)
            (kc := kc) (inv := inv) (bytes := bytes) (len := len)
            (obj := obj) (x := o) hv hen hlenMax
          rw [hOld] at houtOcc
          have hOldOcc : ((some o).toList).occurs o = 1 := by
            change ([o] : List ObjId).occurs o = 1
            rw [List.occurs_cons, List.occurs]
            simp
          rw [hOldOcc] at houtOcc
          have hif : (if o = obj then (1 : Nat) else 0) = 0 := by
            simp [hoobj]
          rw [hif, Nat.add_zero, hones] at houtOcc
          have hpostPos : 0 < (keyCacheStore kc inv bytes len obj).1.ids.occurs o :=
            List.occurs_pos_of_mem hxPost
          omega
        have h := hocc x
        rw [hOld] at h
        simp only [hxo, if_false, if_neg hxneObj] at h
        simpa using h

private theorem alloc_owned_occurs_of_ne (s : Invocation) (obj : PyObject)
    {x : ObjId} (hne : x ≠ freshObjId s) :
    (s.alloc (freshObjId s) obj).owned.occurs x = s.owned.occurs x := by
  unfold Invocation.alloc
  change (freshObjId s :: s.owned).occurs x = s.owned.occurs x
  rw [List.occurs_cons]
  have hnf : ¬ freshObjId s = x := fun h => hne h.symm
  rw [if_neg hnf, Nat.zero_add]

/-- Allocating a fresh object and then storing it in an enabled key cache
preserves the pre-existing heap in the eviction-aware relation: evictions only
drop cache-only cells with one modelled reference. -/
theorem TinyHeapPreserved.of_allocFreshAndKeyCacheStore {S : Singletons}
    {m0 : Mem} {ks ksA ks' : TinyKeyClientState}
    (hinv : TinyKeyInvariant S m0 ks)
    (herr : ks.st.inv.err = none)
    {obj : PyObject} (hch : obj.children = [])
    (hksA : ksA.st.inv = ks.st.inv.alloc (freshObjId ks.st.inv) obj)
    (hkcaIds : ksA.kc.ids = ks.kc.ids)
    (hinvA : TinyKeyInvariant S m0 ksA)
    (hcontA : TinyKeyCacheContent ksA.kc ksA.st.inv)
    {bytes : List UInt8} {len : Nat}
    (hlen : len ≤ bytes.length) (hlenMax : len ≤ keyCacheMaxLen)
    (hen : ksA.kc.enabled = true)
    {ps : PyStr}
    (hcellA : CellIs ksA.st.inv (freshObjId ks.st.inv) (.str ps))
    (hks' : ks' = tinyKeyStoreState ksA bytes len (freshObjId ks.st.inv)) :
    TinyHeapPreserved ks ks' := by
  let fresh := freshObjId ks.st.inv
  let s := ks.st.inv
  let sA := ksA.st.inv
  let out := keyCacheStore ksA.kc sA bytes len fresh
  have hks'inv : ks'.st.inv = out.2 := by rw [hks']; rfl
  have hks'kc : ks'.kc = out.1 := by rw [hks']; rfl
  have hsAeq : sA = s.alloc (freshObjId s) obj := hksA
  have hlookFresh : sA.heap.lookup fresh =
      some { obj := obj, refcnt := 1, immortal := false } := by
    rw [hsAeq]
    exact heap_lookup_fresh_alloc s obj
  have hliveFresh : sA.heap.live fresh = true := by
    unfold Heap.live
    rw [hlookFresh]
    rfl
  have hfreshCached : fresh ∉ ksA.kc.ids := by
    intro hm
    have hmS : fresh ∈ ks.kc.ids := by
      rw [← hkcaIds]
      exact hm
    have hliveS := hinv.cache.live fresh hmS
    unfold Heap.live at hliveS
    rw [Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local]
      at hliveS
    cases hliveS
  have herrA : sA.err = none := by
    rw [hsAeq]
    unfold Invocation.alloc
    exact herr
  have herrFresh : fresh ∉ sA.errRefs := by
    unfold Invocation.errRefs
    rw [herrA]
    simp
  refine
    { cell := ?_
      del_cache := ?_
      cacheFresh := ?_
      cacheRefs := ?_
      freshMono := ?_
      absentBelow := ?_ }
  · intro x c hlook
    obtain ⟨cA, hlookA, hobjA⟩ := alloc_fresh_heapPreserved s obj x c hlook
    have hlookA' : sA.heap.lookup x = some cA := by
      rw [hsAeq]
      exact hlookA
    cases hout : out.2.heap.lookup x with
    | none =>
        exact Or.inl (by rw [hks'inv]; exact hout)
    | some c' =>
        obtain ⟨c0, h0, hobj0⟩ :=
          keyCacheStore_lookup_surviving (kc := ksA.kc) (inv := sA)
            (bytes := bytes) (len := len) (obj := fresh) (x := x)
            (c' := c') hout
        have hEq : c0 = cA := by
          rw [hlookA'] at h0
          exact (Option.some.inj h0).symm
        refine Or.inr ⟨c', by rw [hks'inv]; exact hout, ?_⟩
        rw [hobj0, hEq, hobjA]
  · intro x c hlook hnone
    have hxne : x ≠ fresh := by
      intro hEq
      subst hEq
      exact tinyFreshObjId_notMemObjects_local
        (List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hlook))
    obtain ⟨cA, hlookA, hobjA⟩ := alloc_fresh_heapPreserved s obj x c hlook
    have hlookA' : sA.heap.lookup x = some cA := by
      rw [hsAeq]
      exact hlookA
    have hnoneOut : out.2.heap.lookup x = none := by
      rw [← hks'inv]
      exact hnone
    obtain ⟨hxIdsA, hrefsA⟩ := keyCacheStore_deleted (S := S)
      hinvA.cache hlen hfreshCached hliveFresh herrFresh hlookA' hnoneOut
    have hxIds : x ∈ ks.kc.ids := by
      rw [← hkcaIds]
      exact hxIdsA
    have hownA : sA.owned.occurs x = s.owned.occurs x := by
      rw [hsAeq]
      exact alloc_owned_occurs_of_ne s obj hxne
    have hedgeA : sA.heap.edgeCount x = s.heap.edgeCount x := by
      rw [hsAeq]
      exact alloc_edgeCount_eq s obj hch x
    refine ⟨hxIds, ?_⟩
    unfold TinyCellRefs
    have hedge1 : ks.st.inv.heap.edgeCount x =
        ksA.st.inv.heap.edgeCount x := hedgeA.symm
    have hown1 : ks.st.inv.owned.occurs x =
        ksA.st.inv.owned.occurs x := hownA.symm
    rw [hedge1, hown1]
    exact hrefsA
  · intro x hx
    have hxOut : x ∈ out.1.ids := by
      rw [← hks'kc]
      exact hx
    have hxOut' : x ∈ (keyCacheStore ksA.kc sA bytes len fresh).1.ids := hxOut
    have hsub :=
      keyCacheStore_ids_mem_subset ksA.kc sA bytes len fresh x hxOut'
    rcases hsub with hxA | hxf
    · exact Or.inl (by rw [← hkcaIds]; exact hxA)
    · subst hxf
      refine Or.inr ?_
      exact Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local
  · intro x hxPre hge hxPost
    have hxPreA : x ∈ ksA.kc.ids := by
      rw [hkcaIds]
      exact hxPre
    have hxne : x ≠ fresh := by
      intro hEq
      subst hEq
      exact hfreshCached hxPreA
    have hxPostOut : x ∈ out.1.ids := by
      rw [← hks'kc]
      exact hxPost
    have hxPostOut' : x ∈ (keyCacheStore ksA.kc sA bytes len fresh).1.ids := hxPostOut
    have hownKept := keyCacheStore_owned_occurs_kept (S := S)
      hinvA.cache hcontA hfreshCached hlen hliveFresh herrFresh hen hlenMax
      hxPreA hxPostOut'
    have hownA : sA.owned.occurs x = s.owned.occurs x := by
      rw [hsAeq]
      exact alloc_owned_occurs_of_ne s obj hxne
    have hownPost : out.2.owned.occurs x = s.owned.occurs x := by
      rw [hownKept, hownA]
    have hedgeA : sA.heap.edgeCount x = s.heap.edgeCount x := by
      rw [hsAeq]
      exact alloc_edgeCount_eq s obj hch x
    have hedgePost : out.2.heap.edgeCount x = sA.heap.edgeCount x :=
      keyCacheStore_edgeCount_eq (S := S) hinvA.cache hcontA hlen
        hliveFresh herrFresh hen hlenMax
    unfold TinyCellRefs at hge ⊢
    rw [hks'inv, hedgePost, hedgeA, hownPost]
    exact hge
  · have hlookPost : out.2.heap.lookup fresh = some
        (Classical.choose (keyCacheStore_lookup_self (kc := ksA.kc)
          (inv := sA) (bytes := bytes) (len := len) (obj := fresh)
          hlookFresh)) :=
      (Classical.choose_spec (keyCacheStore_lookup_self (kc := ksA.kc)
        (inv := sA) (bytes := bytes) (len := len) (obj := fresh)
        hlookFresh)).1
    have hmemObj : fresh ∈ out.2.heap.objects :=
      List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hlookPost)
    have hgt : fresh < freshObjId out.2 := tinyFreshObjId_gt hmemObj
    rw [hks'inv]
    exact Nat.le_of_lt hgt
  · intro x hlt hnone
    have hxne : x ≠ fresh := Nat.ne_of_lt hlt
    have hsAlookup : sA.heap.lookup x = none := by
      rw [hsAeq]
      unfold Invocation.alloc
      rw [Heap.lookup_append_of_none hnone]
      have hxne' : x ≠ freshObjId s := hxne
      simp [hxne']
    cases hout : out.2.heap.lookup x with
    | none =>
        rw [hks'inv]
        exact hout
    | some c' =>
        obtain ⟨c0, h0, -⟩ :=
          keyCacheStore_lookup_surviving (kc := ksA.kc) (inv := sA)
            (bytes := bytes) (len := len) (obj := fresh) (x := x)
            (c' := c') hout
        rw [hsAlookup] at h0
        cases h0

/-- A key-cache store preserves the eviction-aware heap relation relative to its
cache-paired input state: surviving cells keep their payloads, evictions drop
only cache ids with one modelled reference, new cache ids were not heap cells,
protected cached cells keep their reference strength, and the fresh frontier is
monotone. -/
theorem TinyHeapPreserved.of_keyCacheStore {S : Singletons} {m0 : Mem}
    {ks ks' : TinyKeyClientState}
    (hinv : TinyKeyInvariant S m0 ks)
    (hcont : TinyKeyCacheContent ks.kc ks.st.inv)
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hlen : len ≤ bytes.length)
    (hfresh : obj ∉ ks.kc.ids)
    (hfreshHeap : ks.st.inv.heap.lookup obj = none)
    (hlive : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      ks.st.inv.heap.live obj = true)
    (herrObj : ks.kc.enabled = true → len ≤ keyCacheMaxLen →
      obj ∉ ks.st.inv.errRefs)
    (hmono : freshObjId ks.st.inv ≤ freshObjId ks'.st.inv)
    (hks' : ks' = tinyKeyStoreState ks bytes len obj) :
    TinyHeapPreserved ks ks' := by
  let out := keyCacheStore ks.kc ks.st.inv bytes len obj
  have hks'inv : ks'.st.inv = out.2 := by rw [hks']; rfl
  have hks'kc : ks'.kc = out.1 := by rw [hks']; rfl
  refine
    { cell := ?_
      del_cache := ?_
      cacheFresh := ?_
      cacheRefs := ?_
      freshMono := hmono
      absentBelow := ?_ }
  · intro x c hlook
    cases hout : out.2.heap.lookup x with
    | none => exact Or.inl (by rw [hks'inv]; exact hout)
    | some c' =>
        obtain ⟨c0, h0, hobj0⟩ :=
          keyCacheStore_lookup_surviving (kc := ks.kc) (inv := ks.st.inv)
            (bytes := bytes) (len := len) (obj := obj) (x := x)
            (c' := c') hout
        have hc0 : c0 = c := by
          rw [hlook] at h0
          exact (Option.some.inj h0).symm
        exact Or.inr ⟨c', by rw [hks'inv]; exact hout, by rw [hobj0, hc0]⟩
  · intro x c hlook hnone
    have hnoneOut : out.2.heap.lookup x = none := by
      rw [← hks'inv]
      exact hnone
    by_cases hgate : ks.kc.enabled = false ∨ keyCacheMaxLen < len
    · have hout : out = (ks.kc, ks.st.inv) := by
        unfold out keyCacheStore
        rw [if_pos hgate]
      have hEq : out.2 = ks.st.inv := by rw [hout]
      rw [hEq, hlook] at hnoneOut
      cases hnoneOut
    · have hen : ks.kc.enabled = true := by
        cases h : ks.kc.enabled with
        | false => exact absurd (Or.inl h) hgate
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hgate (Or.inr hh)
        omega
      obtain ⟨hxIds, hrefs⟩ := keyCacheStore_deleted (S := S)
        hinv.cache hlen hfresh (hlive hen hlenMax) (herrObj hen hlenMax)
        hlook hnoneOut
      exact ⟨hxIds, by simpa [TinyCellRefs] using hrefs⟩
  · intro x hx
    have hxOut : x ∈ out.1.ids := by
      rw [← hks'kc]
      exact hx
    have hsub :=
      keyCacheStore_ids_mem_subset ks.kc ks.st.inv bytes len obj x hxOut
    rcases hsub with hxPre | hxObj
    · exact Or.inl hxPre
    · subst hxObj
      exact Or.inr hfreshHeap
  · intro x hxPre hge hxPost
    have hxPostOut : x ∈ out.1.ids := by
      rw [← hks'kc]
      exact hxPost
    by_cases hgate : ks.kc.enabled = false ∨ keyCacheMaxLen < len
    · have hout : out = (ks.kc, ks.st.inv) := by
        unfold out keyCacheStore
        rw [if_pos hgate]
      have hEq : ks'.st.inv = ks.st.inv := by
        rw [hks'inv, hout]
      unfold TinyCellRefs at hge ⊢
      rw [hEq]
      exact hge
    · have hen : ks.kc.enabled = true := by
        cases h : ks.kc.enabled with
        | false => exact absurd (Or.inl h) hgate
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hgate (Or.inr hh)
        omega
      have hown := keyCacheStore_owned_occurs_kept (S := S)
        hinv.cache hcont hfresh hlen (hlive hen hlenMax) (herrObj hen hlenMax)
        hen hlenMax hxPre hxPostOut
      have hedge := keyCacheStore_edgeCount_eq (S := S) (x := x)
        hinv.cache hcont hlen (hlive hen hlenMax) (herrObj hen hlenMax)
        hen hlenMax
      unfold TinyCellRefs at hge ⊢
      rw [hks'inv, hedge, hown]
      exact hge
  · intro x _ hnone
    rw [hks'inv]
    cases hout : out.2.heap.lookup x with
    | none => rfl
    | some c' =>
        obtain ⟨c0, h0, -⟩ :=
          keyCacheStore_lookup_surviving (kc := ks.kc) (inv := ks.st.inv)
            (bytes := bytes) (len := len) (obj := obj) (x := x)
            (c' := c') hout
        rw [hnone] at h0
        cases h0

private theorem tinyContainerAdvance_cursor (ks : TinyKeyClientState) (k : Nat) :
    (tinyContainerAdvance ks k).st.cur.i = ks.st.cur.i + k := rfl

private theorem tinyContainerSkipWs_cursor {ks : TinyKeyClientState}
    {bs : Bytes} (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length) (hi : ks.st.cur.i ≤ ks.st.cur.n) :
    (tinyContainerSkipWs ks).st.cur.i = skipFrom bs ks.st.cur.i := by
  unfold tinyContainerSkipWs tinySkipWsStep
  dsimp only
  exact tinySkipWsModel_eq_skipFrom ks.st.cur.bytes bs hbytes
    ks.st.cur.n ks.st.cur.i hn hi

private theorem tinyArrayStep_empty_eq
    (value : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hi : ks.st.cur.i = i)
    (hbracket : bs[i]? = some 0x5B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x5D) :
    tinyArrayStep tinySingletons dictEnv shippedTinyValueOps value ks =
      tinyContainerEmptyResult
        (shippedTinyValueOps.newList
          (tinyContainerAdvance
            (tinyContainerSkipWs (tinyContainerAdvance ks 1)) 1) []) := by
  have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
    rw [tinyContainerAdvance_cursor, hi]
  have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
    simpa [tinyContainerAdvance] using hn
  have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
    simpa [tinyContainerAdvance] using hbytes
  have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
      (tinyContainerAdvance ks 1).st.cur.n := by
    rw [hOpenI, hOpenN]
    exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbracket).1
  have hWsI : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i =
      skipFrom bs (i + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [hOpenI] using h
  have hWsN : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n =
      bs.length := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.bytes =
      tinyByteAt bs := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hcond : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i <
        (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n ∧
      tinyContainerByte (tinyContainerSkipWs (tinyContainerAdvance ks 1)) = 0x5D := by
    rw [hWsI, hWsN]
    refine ⟨(ByteString.getElem?_eq_some_iff.mp hclosing).1, ?_⟩
    unfold tinyContainerByte
    rw [hWsB, hWsI]
    unfold tinyByteAt
    rw [hclosing]
    rfl
  unfold tinyArrayStep
  dsimp only
  rw [if_pos hcond]

private theorem tinyObjectStep_empty_eq
    (value stringKey : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState)
    {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hi : ks.st.cur.i = i)
    (hbrace : bs[i]? = some 0x7B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x7D) :
    tinyObjectStep tinySingletons dictEnv shippedTinyValueOps value stringKey ks =
      tinyContainerEmptyResult
        (shippedTinyValueOps.newDict
          (tinyContainerAdvance
            (tinyContainerSkipWs (tinyContainerAdvance ks 1)) 1) []) := by
  have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
    rw [tinyContainerAdvance_cursor, hi]
  have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
    simpa [tinyContainerAdvance] using hn
  have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
    simpa [tinyContainerAdvance] using hbytes
  have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
      (tinyContainerAdvance ks 1).st.cur.n := by
    rw [hOpenI, hOpenN]
    exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbrace).1
  have hWsI : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i =
      skipFrom bs (i + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [hOpenI] using h
  have hWsN : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n =
      bs.length := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.bytes =
      tinyByteAt bs := by
    simpa [tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hcond : (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.i <
        (tinyContainerSkipWs (tinyContainerAdvance ks 1)).st.cur.n ∧
      tinyContainerByte (tinyContainerSkipWs (tinyContainerAdvance ks 1)) = 0x7D := by
    rw [hWsI, hWsN]
    refine ⟨(ByteString.getElem?_eq_some_iff.mp hclosing).1, ?_⟩
    unfold tinyContainerByte
    rw [hWsB, hWsI]
    unfold tinyByteAt
    rw [hclosing]
    rfl
  unfold tinyObjectStep
  dsimp only
  rw [if_pos hcond]

private theorem tinyValueFuel_dispatch_array
    {fuel : Nat} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length) (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbracket : bs[i]? = some 0x5B) :
    tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      tinyArrayStep tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel) ks := by
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x5B := by
    rw [hbytes, hi]
    unfold tinyByteAt
    rw [hbracket]
    rfl
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr (ByteString.getElem?_eq_some_iff.mp hbracket).1
  unfold tinyValueFuel
  rw [if_neg hguard, hbyte]
  simp only [show (0x5B : UInt8) ≠ 0x7B by decide, if_false, if_true]

private theorem tinyValueFuel_dispatch_object
    {fuel : Nat} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length) (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbrace : bs[i]? = some 0x7B) :
    tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      tinyObjectStep tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
        (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true) ks := by
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x7B := by
    rw [hbytes, hi]
    unfold tinyByteAt
    rw [hbrace]
    rfl
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr (ByteString.getElem?_eq_some_iff.mp hbrace).1
  unfold tinyValueFuel
  rw [if_neg hguard, hbyte]
  simp only [if_true]

private theorem tinyValueFuel_array_empty
    (fuel : Nat) {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length)
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbracket : bs[i]? = some 0x5B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x5D) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = skipFrom bs (i + 1) + 1 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array []) := by
  have hstep := tinyValueFuel_dispatch_array (fuel := fuel) hn hbytes hi hbracket
  let ksWs := tinyContainerSkipWs (tinyContainerAdvance ks 1)
  let ksClose := tinyContainerAdvance ksWs 1
  let o := freshObjId ksClose.st.inv
  let ksL := { ksClose with st := { ksClose.st with
      inv := listInstall (ksClose.st.inv.alloc o (.list [])) o [],
      items := [] } }
  let ksFin := tinyContainerClearItems ksL
  have hWsI : ksWs.st.cur.i = skipFrom bs (i + 1) := by
    have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
      rw [tinyContainerAdvance_cursor, hi]
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
        (tinyContainerAdvance ks 1).st.cur.n := by
      rw [hOpenI, hOpenN]
      exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbracket).1
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [ksWs, hOpenI] using h
  have hWsN : ksWs.st.cur.n = bs.length := by
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : ksWs.st.cur.bytes = tinyByteAt bs := by
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hCloseI : ksClose.st.cur.i = skipFrom bs (i + 1) + 1 := by
    dsimp only [ksClose]
    rw [tinyContainerAdvance_cursor, hWsI]
  have hCloseN : ksClose.st.cur.n = bs.length := by
    simpa [ksClose, tinyContainerAdvance] using hWsN
  have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
    simpa [ksClose, tinyContainerAdvance] using hWsB
  have hres := tinyArrayStep_empty_eq
    (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
    (ks := ks) (bs := bs) (i := i) hbytes hn hi hbracket hclosing
  have hfin : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      (.ok o, ksFin) := by
    rw [hstep]
    change tinyArrayStep tinySingletons dictEnv shippedTinyValueOps
      (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel) ks = _
    rw [hres]
    dsimp only [ksFin, ksL, o, ksClose, ksWs]
    simp only [tinyContainerEmptyResult, tinyContainerClearItems, shipped_newList_eq]
  refine ⟨o, ksFin, hfin, ?_, ?_, ?_, ?_⟩
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseI
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseN
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseB
  · unfold TinyValueDenotes
    refine ParserValueDenotes.array (S := tinySingletons) (m := Mem.empty)
      (st := tinyInvState ksFin.st.inv) (o := o) (ids := []) (vs := [])
      ?_ ParserValuesDenote.nil
    unfold CellIs tinyInvState
    obtain ⟨c, hlook, hobj⟩ := listInstall_fresh_empty_cell ksClose.st.inv
    refine ⟨c, ?_, hobj⟩
    simpa [ksFin, ksL, tinyContainerClearItems, o] using hlook

private theorem tinyValueFuel_object_empty
    (fuel : Nat) {ks : TinyKeyClientState} {bs : Bytes} {i : Nat}
    (hn : ks.st.cur.n = bs.length)
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbrace : bs[i]? = some 0x7B)
    (hclosing : bs[skipFrom bs (i + 1)]? = some 0x7D) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = skipFrom bs (i + 1) + 1 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.object []) := by
  have hstep := tinyValueFuel_dispatch_object (fuel := fuel) hn hbytes hi hbrace
  let ksWs := tinyContainerSkipWs (tinyContainerAdvance ks 1)
  let ksClose := tinyContainerAdvance ksWs 1
  let o := freshObjId ksClose.st.inv
  let ksL := { ksClose with st := { ksClose.st with
      inv := ksClose.st.inv.alloc o (.dict []),
      items := [] } }
  let ksFin := tinyContainerClearItems ksL
  have hWsI : ksWs.st.cur.i = skipFrom bs (i + 1) := by
    have hOpenI : (tinyContainerAdvance ks 1).st.cur.i = i + 1 := by
      rw [tinyContainerAdvance_cursor, hi]
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    have hOpenPos : (tinyContainerAdvance ks 1).st.cur.i ≤
        (tinyContainerAdvance ks 1).st.cur.n := by
      rw [hOpenI, hOpenN]
      exact Nat.succ_le_of_lt (ByteString.getElem?_eq_some_iff.mp hbrace).1
    have h := tinyContainerSkipWs_cursor (ks := tinyContainerAdvance ks 1)
      hOpenB hOpenN hOpenPos
    simpa [ksWs, hOpenI] using h
  have hWsN : ksWs.st.cur.n = bs.length := by
    have hOpenN : (tinyContainerAdvance ks 1).st.cur.n = bs.length := by
      simpa [tinyContainerAdvance] using hn
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenN
  have hWsB : ksWs.st.cur.bytes = tinyByteAt bs := by
    have hOpenB : (tinyContainerAdvance ks 1).st.cur.bytes = tinyByteAt bs := by
      simpa [tinyContainerAdvance] using hbytes
    simpa [ksWs, tinyContainerSkipWs, tinySkipWsStep] using hOpenB
  have hCloseI : ksClose.st.cur.i = skipFrom bs (i + 1) + 1 := by
    dsimp only [ksClose]
    rw [tinyContainerAdvance_cursor, hWsI]
  have hCloseN : ksClose.st.cur.n = bs.length := by
    simpa [ksClose, tinyContainerAdvance] using hWsN
  have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
    simpa [ksClose, tinyContainerAdvance] using hWsB
  have hres := tinyObjectStep_empty_eq
    (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
    (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
    (ks := ks) (bs := bs) (i := i) hbytes hn hi hbrace hclosing
  have hfin : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      (.ok o, ksFin) := by
    rw [hstep]
    change tinyObjectStep tinySingletons dictEnv shippedTinyValueOps
      (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
      (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true) ks = _
    rw [hres]
    dsimp only [ksFin, ksL, o, ksClose, ksWs]
    simp only [tinyContainerEmptyResult, tinyContainerClearItems,
      shipped_newDict_empty_eq]
  refine ⟨o, ksFin, hfin, ?_, ?_, ?_, ?_⟩
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseI
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseN
  · simpa [ksFin, ksL, tinyContainerClearItems] using hCloseB
  · unfold TinyValueDenotes
    refine ParserValueDenotes.object (S := tinySingletons) (m := Mem.empty)
      (st := tinyInvState ksFin.st.inv) (o := o) (entries := [])
      (ms := []) ?_ ?_
    · unfold CellIs tinyInvState
      obtain ⟨c, hlook, hobj⟩ := alloc_fresh_dict_cell ksClose.st.inv
      refine ⟨c, ?_, hobj⟩
      simpa [ksFin, ksL, tinyContainerClearItems, o] using hlook
    · simpa [dedupObjectMembers, upsertObjectMember] using
        (ParserObjectEntriesDenote.nil (S := tinySingletons) (m := Mem.empty)
          (st := tinyInvState ksFin.st.inv))

private theorem TinyElemsAt.start_lt_length {bs : Bytes} {i : Nat}
    {vs : List Value} {k : Nat} (h : TinyElemsAt bs i vs k) :
    i < bs.length := by
  cases h with
  | last hv _ => exact hv.lt_length
  | cons hv _ _ => exact hv.lt_length

private theorem TinyMembersAt.start_lt_length {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {k : Nat}
    (h : TinyMembersAt bs i ms k) : i < bs.length := by
  cases h with
  | last hb _ _ _ _ => exact (ByteString.getElem?_eq_some_iff.mp hb).1
  | cons hb _ _ _ _ _ => exact (ByteString.getElem?_eq_some_iff.mp hb).1

private theorem TinyArrBodyAt.start_lt_length {bs : Bytes} {i : Nat}
    {vs : List Value} {j : Nat} (h : TinyArrBodyAt bs i vs j) :
    i < bs.length := by
  cases h with
  | empty hclose =>
      have h1 := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have h2 := tinySkipFrom_ge bs i
      omega
  | elems he =>
      have h1 := TinyElemsAt.start_lt_length he
      have h2 := tinySkipFrom_ge bs i
      omega

private theorem TinyObjBodyAt.start_lt_length {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {j : Nat}
    (h : TinyObjBodyAt bs i ms j) : i < bs.length := by
  cases h with
  | empty hclose =>
      have h1 := (ByteString.getElem?_eq_some_iff.mp hclose).1
      have h2 := tinySkipFrom_ge bs i
      omega
  | members hm =>
      have h1 := TinyMembersAt.start_lt_length hm
      have h2 := tinySkipFrom_ge bs i
      omega

private theorem TinyValueAt.start_ne_close {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat} (h : TinyValueAt bs i v j) :
    bs[i]? ≠ some 0x5D := by
  cases h with
  | literal hlit =>
      intro hb
      unfold tinyLiteral at hlit
      rw [hb] at hlit
      simp at hlit
  | string hq _ =>
      intro hb
      rw [hq] at hb
      injection hb with hEq
      exact absurd hEq (by decide)
  | number hstart _ =>
      intro hb
      rcases hstart with h | ⟨b, h', hdig⟩
      · rw [h] at hb
        injection hb with hEq
        exact absurd hEq (by decide)
      · rw [h'] at hb
        injection hb with hEq
        subst hEq
        exact absurd hdig (by decide)
  | array hb _ =>
      intro h5d
      rw [hb] at h5d
      injection h5d with hEq
      exact absurd hEq (by decide)
  | object hb _ =>
      intro h5d
      rw [hb] at h5d
      injection h5d with hEq
      exact absurd hEq (by decide)

private theorem TinyElemsAt.start_ne_close {bs : Bytes} {i : Nat}
    {vs : List Value} {k : Nat} (h : TinyElemsAt bs i vs k) :
    bs[i]? ≠ some 0x5D := by
  cases h with
  | last hv _ => exact TinyValueAt.start_ne_close hv
  | cons hv _ _ => exact TinyValueAt.start_ne_close hv

private theorem TinyValueAt.start_ne_brace {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat} (h : TinyValueAt bs i v j) :
    bs[i]? ≠ some 0x7D := by
  cases h with
  | literal hlit =>
      intro hb
      unfold tinyLiteral at hlit
      rw [hb] at hlit
      simp at hlit
  | string hq _ =>
      intro hb
      rw [hq] at hb
      injection hb with hEq
      exact absurd hEq (by decide)
  | number hstart _ =>
      intro hb
      rcases hstart with h | ⟨b, h', hdig⟩
      · rw [h] at hb
        injection hb with hEq
        exact absurd hEq (by decide)
      · rw [h'] at hb
        injection hb with hEq
        subst hEq
        exact absurd hdig (by decide)
  | array hb _ =>
      intro h7d
      rw [hb] at h7d
      injection h7d with hEq
      exact absurd hEq (by decide)
  | object hb _ =>
      intro h7d
      rw [hb] at h7d
      injection h7d with hEq
      exact absurd hEq (by decide)

private theorem tinyAt_bounds_pack (bs : Bytes) :
    ∀ n : Nat, ∀ i : Nat, bs.length - i ≤ n →
      (∀ (v : Value) (j : Nat), TinyValueAt bs i v j → i < j) ∧
      (∀ (vs : List Value) (k : Nat), TinyElemsAt bs i vs k → i < k) ∧
      (∀ (ms : List (List Nat × Value)) (k : Nat),
        TinyMembersAt bs i ms k → i < k) ∧
      (∀ (vs : List Value) (j : Nat), TinyArrBodyAt bs i vs j → i < j) ∧
      (∀ (ms : List (List Nat × Value)) (j : Nat),
        TinyObjBodyAt bs i ms j → i < j) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro i hi
      have ihAt : ∀ i' : Nat, i < i' → i' < bs.length →
          (∀ (v : Value) (j : Nat), TinyValueAt bs i' v j → i' < j) ∧
          (∀ (vs : List Value) (k : Nat), TinyElemsAt bs i' vs k → i' < k) ∧
          (∀ (ms : List (List Nat × Value)) (k : Nat),
            TinyMembersAt bs i' ms k → i' < k) ∧
          (∀ (vs : List Value) (j : Nat), TinyArrBodyAt bs i' vs j → i' < j) ∧
          (∀ (ms : List (List Nat × Value)) (j : Nat),
            TinyObjBodyAt bs i' ms j → i' < j) := by
        intro i' hlt hi'Lt
        have hlen : bs.length - i' < n := by omega
        exact ih (bs.length - i') hlen i' (Nat.le_refl _)
      have valueAtHere : ∀ (v : Value) (j : Nat),
          TinyValueAt bs i v j → i < j := by
        intro v j hv
        cases hv with
        | literal hlit =>
            cases hb : bs[i]? with
            | none =>
                unfold tinyLiteral at hlit
                rw [hb] at hlit
                simp at hlit
            | some c =>
                by_cases h74 : c = 0x74
                · subst h74
                  have hlit' : tinyLit bs i [0x74, 0x72, 0x75, 0x65]
                      (.bool true) = some (v, j) := by
                    simpa [tinyLiteral, hb] using hlit
                  obtain ⟨-, -, hj⟩ := tinyLit_spec hlit'
                  rw [hj]
                  simp
                · by_cases h66 : c = 0x66
                  · subst h66
                    have hlit' : tinyLit bs i [0x66, 0x61, 0x6C, 0x73, 0x65]
                        (.bool false) = some (v, j) := by
                      simpa [tinyLiteral, hb, h74] using hlit
                    obtain ⟨-, -, hj⟩ := tinyLit_spec hlit'
                    rw [hj]
                    simp
                  · by_cases h6e : c = 0x6E
                    · subst h6e
                      have hlit' : tinyLit bs i [0x6E, 0x75, 0x6C, 0x6C]
                          .null = some (v, j) := by
                        simpa [tinyLiteral, hb, h74, h66] using hlit
                      obtain ⟨-, -, hj⟩ := tinyLit_spec hlit'
                      rw [hj]
                      simp
                    · exfalso
                      have hbad := hlit
                      simp [tinyLiteral, hb, h74, h66, h6e] at hbad
        | string hq hstr =>
            obtain ⟨cs, -, -, hadv⟩ := tinyString_sound hq hstr
            exact hadv
        | number hstart hnum =>
            obtain ⟨lex, -, -, hadv⟩ := tinyNumber_sound hnum
            exact hadv
        | array hb hbody =>
            have hstart := TinyArrBodyAt.start_lt_length hbody
            have hlt : i < i + 1 := by omega
            have hbnd := (ihAt (i + 1) hlt hstart).2.2.2.1 _ _ hbody
            omega
        | object hb hbody =>
            have hstart := TinyObjBodyAt.start_lt_length hbody
            have hlt : i < i + 1 := by omega
            have hbnd := (ihAt (i + 1) hlt hstart).2.2.2.2 _ _ hbody
            omega
      have elemsHere : ∀ (vs : List Value) (k : Nat),
          TinyElemsAt bs i vs k → i < k := by
        intro vs k he
        cases he with
        | @last _ v j hv hclose =>
            have hij := valueAtHere _ _ hv
            have hge := tinySkipFrom_ge bs j
            omega
        | @cons _ v j vs k hv hcomma htail =>
            have hij := valueAtHere _ _ hv
            let nex := skipFrom bs (skipFrom bs j + 1)
            have hnex_gt : i < nex := by
              have hg1 := tinySkipFrom_ge bs j
              have hg2 := tinySkipFrom_ge bs (skipFrom bs j + 1)
              omega
            have hstartLt := TinyElemsAt.start_lt_length htail
            have htailLt := (ihAt nex hnex_gt hstartLt).2.1 _ _ htail
            omega
      have membersHere : ∀ (ms : List (List Nat × Value)) (k : Nat),
          TinyMembersAt bs i ms k → i < k := by
        intro ms k hm
        cases hm with
        | @last _ cs nk v nv hb hk hcol hv hclose =>
            obtain ⟨_, -, -, hadv⟩ := tinyString_sound hb hk
            have hnk_ge := tinySkipFrom_ge bs nk
            have hnv := tinySkipFrom_ge bs nv
            have hstart := hv.lt_length
            have hk_gt : i < skipFrom bs (skipFrom bs nk + 1) := by
              have h1 := tinySkipFrom_ge bs (skipFrom bs nk + 1)
              omega
            have hvlt : skipFrom bs (skipFrom bs nk + 1) < nv :=
              (ihAt _ hk_gt hstart).1 _ _ hv
            have hclosege := tinySkipFrom_ge bs nv
            omega
        | @cons _ cs nk v nv ms k hb hk hcol hv hcomma htail =>
            obtain ⟨_, -, -, hadv⟩ := tinyString_sound hb hk
            have hnk_ge := tinySkipFrom_ge bs nk
            have hvstart_gt : i < skipFrom bs (skipFrom bs nk + 1) := by
              have h1 := tinySkipFrom_ge bs (skipFrom bs nk + 1)
              omega
            have hvlt := (ihAt _ hvstart_gt hv.lt_length).1 _ _ hv
            have hvend_gt : i < nv := by
              have hnv := tinySkipFrom_ge bs nv
              omega
            let nex := skipFrom bs (skipFrom bs nv + 1)
            have hnex_gt : i < nex := by
              have h1 := tinySkipFrom_ge bs nv
              have h2 := tinySkipFrom_ge bs (skipFrom bs nv + 1)
              omega
            have hstartLt := TinyMembersAt.start_lt_length htail
            have htailLt := (ihAt nex hnex_gt hstartLt).2.2.1 _ _ htail
            omega
      have arrBodyHere : ∀ (vs : List Value) (j : Nat),
          TinyArrBodyAt bs i vs j → i < j := by
        intro vs j hb
        cases hb with
        | empty hclose =>
            have hge := tinySkipFrom_ge bs i
            have hLt := (ByteString.getElem?_eq_some_iff.mp hclose).1
            omega
        | @elems _ vs k he =>
            let st := skipFrom bs i
            have hst_ge : i ≤ st := tinySkipFrom_ge bs i
            by_cases hst : st = i
            · have he' : TinyElemsAt bs i vs k := by
                simpa [st, hst] using he
              have hlt := elemsHere _ _ he'
              omega
            · have hst_gt : i < st := by omega
              have hstart := TinyElemsAt.start_lt_length he
              have heLt := (ihAt st hst_gt hstart).2.1 _ _ he
              omega
      have objBodyHere : ∀ (ms : List (List Nat × Value)) (j : Nat),
          TinyObjBodyAt bs i ms j → i < j := by
        intro ms j hb
        cases hb with
        | empty hclose =>
            have hge := tinySkipFrom_ge bs i
            have hLt := (ByteString.getElem?_eq_some_iff.mp hclose).1
            omega
        | @members _ ms k hm =>
            let st := skipFrom bs i
            have hst_ge : i ≤ st := tinySkipFrom_ge bs i
            by_cases hst : st = i
            · have hm' : TinyMembersAt bs i ms k := by
                simpa [st, hst] using hm
              have hlt := membersHere _ _ hm'
              omega
            · have hst_gt : i < st := by omega
              have hstart := TinyMembersAt.start_lt_length hm
              have hmLt := (ihAt st hst_gt hstart).2.2.1 _ _ hm
              omega
      exact ⟨valueAtHere, elemsHere, membersHere, arrBodyHere, objBodyHere⟩

private theorem TinyValueAt.lt_end {bs : Bytes} {i : Nat}
    {v : Value} {j : Nat} (h : TinyValueAt bs i v j) : i < j :=
  (tinyAt_bounds_pack bs (bs.length - i) i (Nat.le_refl _)).1 v j h

/-- The empty-array case of `TinyArrayBranch`: an accepted empty array body
constructs the fresh list object at the closing-bracket successor. -/
theorem tinyValueFuel_array_empty_branch (fuel : Nat) :
    ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat} {j : Nat},
      TinyKeyInvariant tinySingletons m0 ks →
      ks.st.items = [] →
      ks.st.inv.err = none →
      ks.st.cur.n = bs.length →
      ks.st.cur.bytes = tinyByteAt bs →
      ks.st.cur.i = i →
      bs.length ≤ tinyBoundBytes →
      fuel + i ≥ bs.length →
      bs[i]? = some 0x5B →
      TinyArrBodyAt bs (i + 1) [] j →
      ∃ (o : ObjId) (ks' : TinyKeyClientState),
        tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
          (.ok o, ks') ∧
        ks'.st.cur.i = j ∧
        ks'.st.cur.n = bs.length ∧
        ks'.st.cur.bytes = tinyByteAt bs ∧
        TinyValueDenotes tinySingletons ks'.st.inv o (.array []) := by
  intro m0 ks bs i j hinv hitems herr hn hbytes hi hbound hprev hbracket hbody
  cases hbody with
  | empty hclosing =>
      obtain ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩ :=
        tinyValueFuel_array_empty fuel hn hbytes hi hbracket hclosing
      exact ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩
  | elems he => cases he

/-- The empty-object case of `TinyObjectBranch`: an accepted empty object body
constructs the fresh dict object at the closing-brace successor. -/
theorem tinyValueFuel_object_empty_branch (fuel : Nat) :
    ∀ {m0 : Mem} {ks : TinyKeyClientState} {bs : Bytes} {i : Nat} {j : Nat},
      TinyKeyInvariant tinySingletons m0 ks →
      ks.st.items = [] →
      ks.st.inv.err = none →
      ks.st.cur.n = bs.length →
      ks.st.cur.bytes = tinyByteAt bs →
      ks.st.cur.i = i →
      bs.length ≤ tinyBoundBytes →
      fuel + i ≥ bs.length →
      bs[i]? = some 0x7B →
      TinyObjBodyAt bs (i + 1) [] j →
      ∃ (o : ObjId) (ks' : TinyKeyClientState),
        tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
          (.ok o, ks') ∧
        ks'.st.cur.i = j ∧
        ks'.st.cur.n = bs.length ∧
        ks'.st.cur.bytes = tinyByteAt bs ∧
        TinyValueDenotes tinySingletons ks'.st.inv o (.object []) := by
  intro m0 ks bs i j hinv hitems herr hn hbytes hi hbound hprev hbrace hbody
  cases hbody with
  | empty hclosing =>
      obtain ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩ :=
        tinyValueFuel_object_empty fuel hn hbytes hi hbrace hclosing
      exact ⟨o, ks', hrun, hcur, hn', hbytes', hden⟩
  | members hm => cases hm

/-- Concrete source witness for the discharged literal branch: the shipped
`Tiny.value` on the document `true` returns the pinned `True` singleton at
cursor `4` with its `.bool true` denotation. -/
theorem witness_tinyValueFuel_literal_true :
    let bytes : List UInt8 := [0x74, 0x72, 0x75, 0x65]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 2 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 4 ∧ ks'.st.cur.n = 4 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.bool true) := by
  dsimp only
  let bytes : List UInt8 := [0x74, 0x72, 0x75, 0x65]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 4 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 4 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hlit : tinyLiteral b 0 = some (.bool true, 4) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -, -⟩ :=
    tinyValueFuel_literal_branch 1 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .bool true) (j := 4)
      hkey hitems herr hksn hbytes hksi hbound hlit
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, literal_length, hlen]

/-- Concrete source witness for the discharged empty-array case: the shipped
`Tiny.value` on `[]` constructs a list object whose denotation is `.array []`
at cursor `2`. -/
theorem witness_tinyValueFuel_empty_array :
    let bytes : List UInt8 := [0x5B, 0x5D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 2 ∧ ks'.st.cur.n = 2 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array []) := by
  dsimp only
  let bytes : List UInt8 := [0x5B, 0x5D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 2 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 2 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hbracket : b[0]? = some 0x5B := by decide +kernel
  have hbody : TinyArrBodyAt b 1 [] 2 := by
    have hs : skipFrom b 1 = 1 := by decide +kernel
    have hclose : b[skipFrom b 1]? = some 0x5D := by
      rw [hs]
      decide +kernel
    have h := TinyArrBodyAt.empty (bs := b) (i := 1) hclose
    simpa [hs] using h
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_array_empty_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (j := 2) hkey hitems herr hksn hbytes hksi hbound
      (by omega) hbracket hbody
  refine ⟨o, ks', hrun, ?_, ?_, hden⟩
  · rw [hci]
  · rw [hcn, hblen]

/-- Concrete source witness for the discharged empty-object case: the shipped
`Tiny.value` on `{}` constructs a dict object whose denotation is
`.object []` at cursor `2`. -/
theorem witness_tinyValueFuel_empty_object :
    let bytes : List UInt8 := [0x7B, 0x7D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 2 ∧ ks'.st.cur.n = 2 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.object []) := by
  dsimp only
  let bytes : List UInt8 := [0x7B, 0x7D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 2 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 2 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hbrace : b[0]? = some 0x7B := by decide +kernel
  have hbody : TinyObjBodyAt b 1 [] 2 := by
    have hs : skipFrom b 1 = 1 := by decide +kernel
    have hclose : b[skipFrom b 1]? = some 0x7D := by
      rw [hs]
      decide +kernel
    have h := TinyObjBodyAt.empty (bs := b) (i := 1) hclose
    simpa [hs] using h
  obtain ⟨o, ks', hrun, hci, hcn, -, hden⟩ :=
    tinyValueFuel_object_empty_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (j := 2) hkey hitems herr hksn hbytes hksi hbound
      (by omega) hbrace hbody
  refine ⟨o, ks', hrun, ?_, ?_, hden⟩
  · rw [hci]
  · rw [hcn, hblen]

private theorem tinyByteAt_eq_of_drop_cons {bs : Bytes} {i : Nat} {b : UInt8}
    {rest : Bytes} (h : bs.drop i = b +: rest) :
    tinyByteAt bs i = b := by
  have hhead : bs[i]? = some b := by
    rw [← ByteString.head?_drop, h, ByteString.head?_cons]
  simp [tinyByteAt, hhead]

private theorem tinyByteAt_eq_of_drop_drop_cons {bs : Bytes} {i n : Nat}
    {b : UInt8} {rest : Bytes} (h : (bs.drop i).drop n = b +: rest) :
    tinyByteAt bs (i + n) = b := by
  have hhead : ((bs.drop i).drop n).head? = some b := by
    rw [h]
    rfl
  have hsome : (bs.drop i)[n]? = some b := by
    rw [← ByteString.head?_drop (bs.drop i) n]
    exact hhead
  have hsome' : bs[i + n]? = some b := by
    rw [← ByteString.getElem?_drop bs i n]
    exact hsome
  unfold tinyByteAt
  rw [hsome']
  simp

private theorem drop_length_eq {b r : Bytes} {k w : Nat}
    (hk : b.drop k = r) (hle : k ≤ b.length) (hlen : b.length = r.length + w) :
    k = w := by
  have h1 : (b.drop k).length = r.length := by rw [hk]
  rw [ByteString.length_drop] at h1
  omega

private theorem land_C0_eq_80 (n : Nat) (hlo : 0x80 ≤ n) (hhi : n ≤ 0xBF) :
    Nat.land n 0xC0 = 0x80 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.land_eq, Nat.testBit_and]
  have hd7 : decide (7 = i) = decide (i = 7) := by simp [eq_comm]
  have hd6 : decide (6 = i) = decide (i = 6) := by simp [eq_comm]
  have h128 : (0x80 : Nat).testBit i = decide (i = 7) := by
    rw [show (0x80 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow, hd7]
  have hC0 : (0xC0 : Nat).testBit i = (decide (i = 7) || decide (i = 6)) := by
    rw [show (0xC0 : Nat) = 2 ^ 7 ||| 2 ^ 6 by decide, Nat.testBit_or,
      Nat.testBit_two_pow, Nat.testBit_two_pow, hd7, hd6]
  rw [h128, hC0]
  by_cases hi7 : i = 7
  · subst i
    have h7n : n.testBit 7 = true := by
      apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 7)
      · omega
      · omega
    simp [h7n]
  · by_cases hi6 : i = 6
    · subst i
      have h6n : n.testBit 6 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : n / 2 ^ 6 = 2 := by
          rw [show (2 : Nat) ^ 6 = 64 by decide]
          omega
        simp [hdiv]
      simp [h6n]
    · simp [hi7, hi6]

private theorem utf8SeqCpStepNat_two (get : Nat → UInt8) (b0 b1 : UInt8)
    (g0 : get 0 = b0) (g1 : get 1 = b1)
    (h0 : 0xC2 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xDF)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF) :
    utf8SeqCpStepNat get =
      (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80) := by
  have hlt80 : ¬ (b0 < 0x80) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltE0 : b0 < 0xE0 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  unfold utf8SeqCpStepNat
  simp [g0, g1, hlt80, hltE0]
  rw [Nat.and_two_pow_sub_one_eq_mod b0.toNat 5,
      Nat.and_two_pow_sub_one_eq_mod b1.toNat 6]
  have hm0 : 2 ^ 5 = (32 : Nat) := by decide
  have hm1 : 2 ^ 6 = (64 : Nat) := by decide
  rw [hm0, hm1]
  have hb0mod : b0.toNat % 32 = b0.toNat - 192 := by omega
  have hb1mod : b1.toNat % 64 = b1.toNat - 128 := by omega
  rw [hb0mod, hb1mod]
  have hb : b1.toNat - 128 < 2 ^ 6 := by show b1.toNat - 128 < 64; omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b1.toNat - 128)
    (a := b0.toNat - 192) hb]
  simp [Nat.shiftLeft_eq]

private theorem utf8SeqCpStepNat_three (get : Nat → UInt8) (b0 b1 b2 : UInt8)
    (g0 : get 0 = b0) (g1 : get 1 = b1) (g2 : get 2 = b2)
    (h0 : 0xE0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xEF)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF) :
    utf8SeqCpStepNat get =
      (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
  have hlt80 : ¬ (b0 < 0x80) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltE0 : ¬ (b0 < 0xE0) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltF0 : b0 < 0xF0 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  unfold utf8SeqCpStepNat
  simp [g0, g1, g2, hlt80, hltE0, hltF0]
  rw [Nat.and_two_pow_sub_one_eq_mod b0.toNat 4,
      Nat.and_two_pow_sub_one_eq_mod b1.toNat 6,
      Nat.and_two_pow_sub_one_eq_mod b2.toNat 6]
  have hm0 : 2 ^ 4 = (16 : Nat) := by decide
  have hm1 : 2 ^ 6 = (64 : Nat) := by decide
  rw [hm0, hm1]
  have ha : b0.toNat % 16 = b0.toNat - 0xE0 := by omega
  have hb : b1.toNat % 64 = b1.toNat - 0x80 := by omega
  have hc : b2.toNat % 64 = b2.toNat - 0x80 := by omega
  rw [ha, hb, hc]
  have hb_lt : b1.toNat - 0x80 < 2 ^ 6 := by show b1.toNat - 128 < 64; omega
  have hc_lt : b2.toNat - 0x80 < 2 ^ 6 := by show b2.toNat - 128 < 64; omega
  have hinner : (b0.toNat - 0xE0) <<< 12 ||| (b1.toNat - 0x80) <<< 6 =
      (((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) <<< 6 := by
    rw [show (b0.toNat - 0xE0) <<< 12 = ((b0.toNat - 0xE0) <<< 6) <<< 6 by
      simp [Nat.shiftLeft_eq, Nat.mul_assoc]]
    rw [← Nat.shiftLeft_or_distrib]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b1.toNat - 0x80)
      (a := (b0.toNat - 0xE0)) hb_lt]
  rw [hinner]
  have houter : ((((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) <<< 6 |||
      (b2.toNat - 0x80)) =
      ((((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) <<< 6) + (b2.toNat - 0x80) := by
    exact (Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b2.toNat - 0x80)
      (a := ((b0.toNat - 0xE0) <<< 6) + (b1.toNat - 0x80)) hc_lt).symm
  rw [houter]
  simp [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

private theorem utf8SeqCpStepNat_four (get : Nat → UInt8) (b0 b1 b2 b3 : UInt8)
    (g0 : get 0 = b0) (g1 : get 1 = b1) (g2 : get 2 = b2) (g3 : get 3 = b3)
    (h0 : 0xF0 ≤ b0.toNat) (h0' : b0.toNat ≤ 0xF4)
    (h1 : 0x80 ≤ b1.toNat) (h1' : b1.toNat ≤ 0xBF)
    (h2 : 0x80 ≤ b2.toNat) (h2' : b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat) (h3' : b3.toNat ≤ 0xBF) :
    utf8SeqCpStepNat get =
      (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
        (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
  have hlt80 : ¬ (b0 < 0x80) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltE0 : ¬ (b0 < 0xE0) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  have hltF0 : ¬ (b0 < 0xF0) := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
  unfold utf8SeqCpStepNat
  simp [g0, g1, g2, g3, hlt80, hltE0, hltF0]
  rw [Nat.and_two_pow_sub_one_eq_mod b0.toNat 3,
      Nat.and_two_pow_sub_one_eq_mod b1.toNat 6,
      Nat.and_two_pow_sub_one_eq_mod b2.toNat 6,
      Nat.and_two_pow_sub_one_eq_mod b3.toNat 6]
  have hm0 : 2 ^ 3 = (8 : Nat) := by decide
  have hm1 : 2 ^ 6 = (64 : Nat) := by decide
  rw [hm0, hm1]
  have ha : b0.toNat % 8 = b0.toNat - 0xF0 := by omega
  have hb : b1.toNat % 64 = b1.toNat - 0x80 := by omega
  have hc : b2.toNat % 64 = b2.toNat - 0x80 := by omega
  have hd : b3.toNat % 64 = b3.toNat - 0x80 := by omega
  rw [ha, hb, hc, hd]
  generalize hga : b0.toNat - 0xF0 = a
  generalize hgb : b1.toNat - 0x80 = b
  generalize hgc : b2.toNat - 0x80 = c
  generalize hgd : b3.toNat - 0x80 = d
  have hb_lt : b < 2 ^ 6 := by
    rw [← hgb]; show b1.toNat - 128 < 64; omega
  have hc_lt : c < 2 ^ 6 := by
    rw [← hgc]; show b2.toNat - 128 < 64; omega
  have hd_lt : d < 2 ^ 6 := by
    rw [← hgd]; show b3.toNat - 128 < 64; omega
  have hstep1 : a <<< 18 ||| b <<< 12 = ((a <<< 6) + b) <<< 12 := by
    rw [show a <<< 18 = (a <<< 6) <<< 12 by simp [Nat.shiftLeft_eq, Nat.mul_assoc]]
    rw [← Nat.shiftLeft_or_distrib]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := b) (a := a) hb_lt]
  rw [hstep1]
  have hstep2 : (((a <<< 6) + b) <<< 12 ||| c <<< 6) =
      (((((a <<< 6) + b) <<< 6) + c) <<< 6) := by
    rw [show ((a <<< 6) + b) <<< 12 = ((((a <<< 6) + b) <<< 6) <<< 6) by
      simp [Nat.shiftLeft_eq, Nat.mul_assoc]]
    rw [← Nat.shiftLeft_or_distrib]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := c)
      (a := ((a <<< 6) + b)) hc_lt]
  rw [hstep2]
  have hstep3 : (((((a <<< 6) + b) <<< 6) + c) <<< 6 ||| d) =
      (((((a <<< 6) + b) <<< 6) + c) <<< 6) + d := by
    exact (Nat.shiftLeft_add_eq_or_of_lt (i := 6) (b := d)
      (a := (((a <<< 6) + b) <<< 6) + c) hd_lt).symm
  rw [hstep3]
  rw [← hga, ← hgb, ← hgc, ← hgd]
  simp [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc]

/-- Model strict `utf8Step` success yields both source step denotations. -/
theorem tiny_utf8Denote_of_utf8Step {bs : Bytes} {i stop cp k : Nat}
    (h : utf8Step bs i stop = some (cp, k)) :
    utf8StepDenote (tinyByteAt bs) i stop = (cp, k) ∧
      utf8StepStrictDenote (tinyByteAt bs) i stop = some (cp, k) := by
  obtain ⟨hstop, hkne, hchar, hlen⟩ := utf8Step_forward h
  let get := tinyByteAt bs
  change utf8StepDenote get i stop = (cp, k) ∧
    utf8StepStrictDenote get i stop = some (cp, k)
  generalize hb : bs.drop i = b at hchar
  generalize hk3 : b.drop k = r at hchar
  have hk_le : k ≤ b.length := by
    rw [← hb, ByteString.length_drop]
    omega
  have hpin : ∀ w : Nat, b.length = r.length + w → k = w :=
    fun w hlen' => drop_length_eq hk3 hk_le hlen'
  cases hchar with
  | @one b0 rest hlt =>
      have hkw : k = 1 := by
        apply hpin
        rw [ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hstop1 : i + 1 ≤ stop := hstop
      have hnotge : ¬ i ≥ stop := by omega
      constructor
      · have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
          rw [hb0]
          simp [utf8SeqLenStepNat, hlt]
          omega
        unfold utf8StepDenote
        rw [if_neg hnc]
        simp [get, hb0, utf8SeqLenStepNat, hlt, utf8SeqCpStepNat]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hlt]
  | @two b0 b1 rest h0 h0' h1 h1' =>
      have hkw : k = 2 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := r) (by rw [hb]; simp)
      have h0n : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 2 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80) := by
        exact utf8SeqCpStepNat_two (fun r => get (i + r)) b0 b1
          (by simpa using hb0) (by simpa using hb1)
          h0n.1 h0n.2 h1n.1 h1n.2
      have hltE0 : b0 < 0xE0 := by rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        have hlen2 : utf8SeqLenStepNat b0 = 2 := by
          unfold utf8SeqLenStepNat
          rw [if_neg hnot80, if_pos hltE0]
        rw [hb0, hlen2]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc]
        simp [get, hb0, hnc, utf8SeqLenStepNat, hnot80, hltE0, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hnot80, h0, h0', h1, h1', hnottail,
          hlo_ok, hhi_ok, hcp]
  | @three₀ b1 b2 rest h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xE0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h1n : 0xA0 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnot80 : ¬ ((0xE0 : UInt8) < 0x80) := by decide
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0xA0) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_three (fun r => get (i + r)) 0xE0 b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by decide) (by decide) (by omega : 0x80 ≤ b1.toNat) h1n.2
          h2n.1 h2n.2
        simpa using h
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0]
        have hlen3 : utf8SeqLenStepNat (0xE0 : UInt8) = 3 := by decide
        rw [hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc]
        simp [get, hb0, hnc, utf8SeqLenStepNat, hnot80, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hnot80, h1, h1', h2, h2', hnottail,
          hlo_ok, hhi_ok, hcont2, hcp]
  | @three₁ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h0n : 0xE1 ≤ b0.toNat ∧ b0.toNat ≤ 0xEC := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnot2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
        intro hh
        have hle := UInt8.le_iff_toNat_le.mp hh.2
        simp at hle; omega
      have hnotE0 : ¬ b0 = 0xE0 := by
        intro hh
        have hE : b0.toNat = 0xE0 := by rw [hh]; decide
        omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xE0) * 0x1000 +
            (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        exact utf8SeqCpStepNat_three (fun r => get (i + r)) b0 b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by omega) (by omega) h1n.1 h1n.2 h2n.1 h2n.2
      have hltE0 : ¬ (b0 < 0xE0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hltF0 : b0 < 0xF0 := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hlen3 : utf8SeqLenStepNat b0 = 3 := by
        unfold utf8SeqLenStepNat
        rw [if_neg hnot80, if_neg hltE0, if_pos hltF0]
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen3, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hnot80, hnot2, hnotE0, h0, h0',
          h1, h1', h2, h2', hnottail, hlo_ok, hhi_ok, hcont2, hcp]
  | @three₂ b1 b2 rest h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xED := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9F := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0x9F < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_three (fun r => get (i + r)) 0xED b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by decide) (by decide) h1n.1 (by omega : b1.toNat ≤ 0xBF)
          h2n.1 h2n.2
        simpa using h
      have hlen3 : utf8SeqLenStepNat (0xED : UInt8) = 3 := by decide
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen3, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, h1, h1', h2, h2', hnottail,
          hlo_ok, hhi_ok, hcont2, hcp]
  | @three₃ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
      have hkw : k = 3 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := r) (by rw [hb]; rfl)
      have h0n : 0xEE ≤ b0.toNat ∧ b0.toNat ≤ 0xEF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnot2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
        intro hh
        have hle := UInt8.le_iff_toNat_le.mp hh.2
        simp at hle; omega
      have hnotE0 : ¬ b0 = 0xE0 := by
        intro hh
        have hE : b0.toNat = 0xE0 := by rw [hh]; decide
        omega
      have hnotE1EC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
        intro hh
        have hle : b0.toNat ≤ 0xEC := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotED : ¬ b0 = 0xED := by
        intro hh
        have hE : b0.toNat = 0xED := by rw [hh]; decide
        omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 3 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xE0) * 0x1000 +
            (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80) := by
        exact utf8SeqCpStepNat_three (fun r => get (i + r)) b0 b1 b2
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by omega) (by omega) h1n.1 h1n.2 h2n.1 h2n.2
      have hltE0 : ¬ (b0 < 0xE0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hltF0 : b0 < 0xF0 := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hlen3 : utf8SeqLenStepNat b0 = 3 := by
        unfold utf8SeqLenStepNat
        rw [if_neg hnot80, if_neg hltE0, if_pos hltF0]
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen3]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen3, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hnot80, hnot2, hnotE0, hnotE1EC,
          hnotED, h0, h0', h1, h1', h2, h2', hnottail, hlo_ok, hhi_ok,
          hcont2, hcp]
  | @four₀ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
      have hkw : k = 4 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xF0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: b3 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := b3 +: r) (by rw [hb]; rfl)
      have hb3 : get (i + 3) = b3 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 3)
          (b := b3) (rest := r) (by rw [hb]; rfl)
      have h1n : 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have h3n : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h3 h3'
        exact ⟨h3, h3'⟩
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 4 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x90) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcont3 : b3.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b3.toNat h3n.1 h3n.2
      have hcontAll : ∀ x, x < 2 →
          (get (i + 2 + x)).toNat &&& 0xC0 = 0x80 := by
        intro x hx
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · simpa [hb2] using hcont2
        · have hi3 : i + 2 + 1 = i + 3 := by omega
          rw [hi3]
          simpa [hb3] using hcont3
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
            (b3.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_four (fun r => get (i + r)) 0xF0 b1 b2 b3
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by simpa using hb3) (by decide) (by decide)
          (by omega : 0x80 ≤ b1.toNat) h1n.2 h2n.1 h2n.2 h3n.1 h3n.2
        simpa using h
      have hlen4 : utf8SeqLenStepNat (0xF0 : UInt8) = 4 := by decide
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen4]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen4, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hb3, h1, h1', h2, h2', h3, h3',
          hnottail, hlo_ok, hhi_ok, hcont2, hcont3, hcontAll, hcp]
        exact hcontAll
  | @four₁ b0 b1 b2 b3 rest h0 h0' h1 h1' h2 h2' h3 h3' =>
      have hkw : k = 4 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = b0 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: b3 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := b3 +: r) (by rw [hb]; rfl)
      have hb3 : get (i + 3) = b3 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 3)
          (b := b3) (rest := r) (by rw [hb]; rfl)
      have h0n : 0xF1 ≤ b0.toNat ∧ b0.toNat ≤ 0xF3 := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0'
        exact ⟨h0, h0'⟩
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have h3n : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h3 h3'
        exact ⟨h3, h3'⟩
      have hnot80 : ¬ (b0 < 0x80) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hnot2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
        intro hh
        have hle : b0.toNat ≤ 0xDF := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotE0 : ¬ b0 = 0xE0 := by
        intro hh
        have hE : b0.toNat = 0xE0 := by rw [hh]; decide
        omega
      have hnotE1EC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
        intro hh
        have hle : b0.toNat ≤ 0xEC := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotED : ¬ b0 = 0xED := by
        intro hh
        have hE : b0.toNat = 0xED := by rw [hh]; decide
        omega
      have hnotEEEF : ¬ (0xEE ≤ b0 ∧ b0 ≤ 0xEF) := by
        intro hh
        have hle : b0.toNat ≤ 0xEF := by
          simpa using UInt8.le_iff_toNat_le.mp hh.2
        omega
      have hnotF0 : ¬ b0 = 0xF0 := by
        intro hh
        have hE : b0.toNat = 0xF0 := by rw [hh]; decide
        omega
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 4 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0xBF < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcont3 : b3.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b3.toNat h3n.1 h3n.2
      have hcontAll : ∀ x, x < 2 →
          (get (i + 2 + x)).toNat &&& 0xC0 = 0x80 := by
        intro x hx
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · simpa [hb2] using hcont2
        · have hi3 : i + 2 + 1 = i + 3 := by omega
          rw [hi3]
          simpa [hb3] using hcont3
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
        exact utf8SeqCpStepNat_four (fun r => get (i + r)) b0 b1 b2 b3
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by simpa using hb3) (by omega) (by omega)
          h1n.1 h1n.2 h2n.1 h2n.2 h3n.1 h3n.2
      have hltE0 : ¬ (b0 < 0xE0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hltF0 : ¬ (b0 < 0xF0) := by
        rw [UInt8.lt_iff_toNat_lt]; simp; omega
      have hlen4 : utf8SeqLenStepNat b0 = 4 := by
        unfold utf8SeqLenStepNat
        rw [if_neg hnot80, if_neg hltE0, if_neg hltF0]
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen4]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen4, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hb3, hnot80, hnot2, hnotE0, hnotE1EC,
          hnotED, hnotEEEF, hnotF0, h0, h0', h1, h1', h2, h2', h3, h3',
          hnottail, hlo_ok, hhi_ok, hcont2, hcont3, hcontAll, hcp]
        exact hcontAll
  | @four₂ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
      have hkw : k = 4 := by
        apply hpin
        rw [ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons, ByteString.length_cons]
      rw [hkw] at hstop hlen ⊢
      have hb0 : get i = 0xF4 := tinyByteAt_eq_of_drop_cons hb
      have hb1 : get (i + 1) = b1 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 1)
          (b := b1) (rest := b2 +: b3 +: r) (by rw [hb]; rfl)
      have hb2 : get (i + 2) = b2 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 2)
          (b := b2) (rest := b3 +: r) (by rw [hb]; rfl)
      have hb3 : get (i + 3) = b3 := by
        exact tinyByteAt_eq_of_drop_drop_cons (bs := bs) (i := i) (n := 3)
          (b := b3) (rest := r) (by rw [hb]; rfl)
      have h1n : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8F := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1'
        exact ⟨h1, h1'⟩
      have h2n : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h2 h2'
        exact ⟨h2, h2'⟩
      have h3n : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF := by
        simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h3 h3'
        exact ⟨h3, h3'⟩
      have hnotge : ¬ i ≥ stop := by omega
      have hnottail : ¬ (i + 4 > stop) := by omega
      have hlo_ok : ¬ (get (i + 1) < 0x80) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hhi_ok : ¬ (0x8F < get (i + 1)) := by
        rw [hb1, UInt8.lt_iff_toNat_lt]; simp; omega
      have hcont2 : b2.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b2.toNat h2n.1 h2n.2
      have hcont3 : b3.toNat &&& 0xC0 = 0x80 := by
        simpa [Nat.land_eq] using land_C0_eq_80 b3.toNat h3n.1 h3n.2
      have hcontAll : ∀ x, x < 2 →
          (get (i + 2 + x)).toNat &&& 0xC0 = 0x80 := by
        intro x hx
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · simpa [hb2] using hcont2
        · have hi3 : i + 2 + 1 = i + 3 := by omega
          rw [hi3]
          simpa [hb3] using hcont3
      have hcp : utf8SeqCpStepNat (fun r => get (i + r)) =
          0x100000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
        have h := utf8SeqCpStepNat_four (fun r => get (i + r)) 0xF4 b1 b2 b3
          (by simpa using hb0) (by simpa using hb1) (by simpa using hb2)
          (by simpa using hb3) (by decide) (by decide)
          h1n.1 (by omega : b1.toNat ≤ 0xBF) h2n.1 h2n.2 h3n.1 h3n.2
        simpa using h
      have hlen4 : utf8SeqLenStepNat (0xF4 : UInt8) = 4 := by decide
      have hnc : ¬ i + utf8SeqLenStepNat (get i) > stop := by
        rw [hb0, hlen4]; omega
      constructor
      · unfold utf8StepDenote
        rw [if_neg hnc, hb0, hlen4, hcp]
      · unfold utf8StepStrictDenote
        simp [hnotge, hb0, hb1, hb2, hb3, h1, h1', h2, h2', h3, h3',
          hnottail, hlo_ok, hhi_ok, hcont2, hcont3, hcontAll, hcp]
        exact hcontAll

private theorem list_any_reverse_nat (p : Nat → Bool) (l : List Nat) :
    l.reverse.any p = l.any p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.reverse_cons, List.any_append, ih]
      simp [List.any, Bool.or_comm]

private theorem tinyByteAt_eq_of_getElem? {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) : tinyByteAt bs i = b := by
  simp [tinyByteAt, h]

/-- The source `Tiny.string` scan agrees with the model `tinyStringGo` on
accepted model scans: it closes at the predecessor of the model's next index,
tracks the final code-point count and high-byte flag, and leaves a maximum
code point bounding every scanned code point. -/
theorem tinyStringScanAux_go (bs : Bytes) :
    ∀ (rest : List UInt8) (pos : Nat) (acc : List Nat) (fuel : Nat)
      (high : Bool) (nchars maxchar : Nat) (cs : List Nat) (e : Nat),
      rest = (bs.drop pos).toList →
      rest.length + 1 ≤ fuel →
      nchars = acc.length →
      high = acc.any (fun c => decide (0x80 ≤ c)) →
      (∀ c ∈ acc, c < 0x80 ∨ c ≤ maxchar) →
      tinyStringGo bs pos acc rest = some (cs, e) →
      ∃ mf : Nat,
        tinyStringScanAux (tinyByteAt bs) bs.length fuel pos high nchars maxchar =
          .close (e - 1) (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf ∧
        maxchar ≤ mf ∧
        (∀ c ∈ cs, c < 0x80 ∨ c ≤ mf) := by
  have main : ∀ n : Nat, ∀ (rest : List UInt8), rest.length = n →
      ∀ (pos : Nat) (acc : List Nat) (fuel : Nat)
        (high : Bool) (nchars maxchar : Nat) (cs : List Nat) (e : Nat),
        rest = (bs.drop pos).toList →
        rest.length + 1 ≤ fuel →
        nchars = acc.length →
        high = acc.any (fun c => decide (0x80 ≤ c)) →
        (∀ c ∈ acc, c < 0x80 ∨ c ≤ maxchar) →
        tinyStringGo bs pos acc rest = some (cs, e) →
        ∃ mf : Nat,
          tinyStringScanAux (tinyByteAt bs) bs.length fuel pos high nchars maxchar =
            .close (e - 1) (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf ∧
          maxchar ≤ mf ∧
          (∀ c ∈ cs, c < 0x80 ∨ c ≤ mf) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro rest hlen pos acc fuel high nchars maxchar cs e hrest hfuel
          hnchar hhigh hmaxv hgo
        cases rest with
        | nil => simp [tinyStringGo] at hgo
        | cons b t =>
            have hrest' : (bs.drop pos).toList = b :: t := hrest.symm
            have ht1 : t = (bs.drop (pos + 1)).toList := toList_drop_inv hrest'
            have hb : bs[pos]? = some b := by
              rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
              rfl
            have hipos : pos < bs.length :=
              (ByteString.getElem?_eq_some_iff.mp hb).1
            have hbyte : tinyByteAt bs pos = b := tinyByteAt_eq_of_getElem? hb
            cases fuel with
            | zero => simp at hfuel
            | succ f =>
                have hf : t.length + 1 ≤ f := by
                  simp only [List.length_cons] at hfuel
                  omega
                have hlen_rest : (b :: t).length = bs.length - pos := by
                  rw [← hrest']
                  simpa [ByteString.toList_length] using ByteString.length_drop bs pos
                have hn_eq : n = bs.length - pos := hlen.symm.trans hlen_rest
                have hn_le_f : n ≤ f := by
                  rw [← hlen]
                  simpa [List.length_cons] using hf
                simp only [tinyStringGo] at hgo
                by_cases hq : b = 0x22
                · rw [if_pos hq] at hgo
                  simp only [Option.some.injEq, Prod.mk.injEq] at hgo
                  obtain ⟨hcs, he⟩ := hgo
                  subst hcs
                  subst he
                  have hscan : tinyStringScanAux (tinyByteAt bs) bs.length (f + 1)
                      pos high nchars maxchar = .close pos high nchars maxchar := by
                    simp only [tinyStringScanAux]
                    rw [if_pos hipos]
                    simp [hbyte, hq]
                  refine ⟨maxchar, ?_, Nat.le_refl _, ?_⟩
                  · rw [show pos + 1 - 1 = pos by omega,
                      List.length_reverse, ← hnchar]
                    -- reorder `high` to `acc.reverse.any`
                    rw [hscan]
                    congr 1
                    rw [hhigh, list_any_reverse_nat]
                  · intro c hc
                    rw [List.mem_reverse] at hc
                    exact hmaxv c hc
                · rw [if_neg hq] at hgo
                  by_cases hbs : (b == 0x5C || decide (b < 0x20)) = true
                  · rw [if_pos hbs] at hgo
                    simp at hgo
                  · rw [if_neg hbs] at hgo
                    by_cases hlt : b < 0x80
                    · rw [if_pos hlt] at hgo
                      have hb20 : ¬ (b < 0x20) := by
                        intro hh; apply hbs; simp [hh]
                      have hb5c : ¬ (b = 0x5C) := by
                        intro hh; apply hbs; simp [hh]
                      have hltn : t.length < n := by
                        rw [List.length_cons] at hlen; omega
                      have hbtlt : b.toNat < 0x80 := by
                        simpa [UInt8.lt_iff_toNat_lt] using hlt
                      have hnchar' : nchars + 1 = (b.toNat :: acc).length := by
                        rw [hnchar]; simp
                      have hhigh' : high =
                          (b.toNat :: acc).any (fun c => decide (0x80 ≤ c)) := by
                        rw [hhigh, List.any_cons]
                        have hdec : decide (0x80 ≤ b.toNat) = false := by
                          simp; omega
                        simp [hdec]
                      have hmaxv' : ∀ c ∈ b.toNat :: acc,
                          c < 0x80 ∨ c ≤ maxchar := by
                        intro c hc
                        rcases List.mem_cons.mp hc with rfl | hc
                        · exact Or.inl hbtlt
                        · exact hmaxv c hc
                      obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                        ih t.length hltn t rfl (pos + 1) (b.toNat :: acc) f
                          high (nchars + 1) maxchar cs e ht1 hf hnchar'
                          hhigh' hmaxv' hgo
                      have hscan : tinyStringScanAux (tinyByteAt bs) bs.length (f + 1)
                          pos high nchars maxchar =
                          tinyStringScanAux (tinyByteAt bs) bs.length f (pos + 1)
                            high (nchars + 1) maxchar := by
                        simp only [tinyStringScanAux]
                        rw [if_pos hipos]
                        rw [hbyte, if_neg hq, if_neg hb20, if_neg hb5c,
                          if_pos hlt]
                      exact ⟨mf, by rw [hscan]; exact hrec, hmx, hmemb⟩
                    · rw [if_neg hlt] at hgo
                      cases hu : utf8Step bs pos bs.length with
                      | none =>
                          rw [hu] at hgo
                          simp at hgo
                      | some p =>
                          obtain ⟨cp, k⟩ := p
                          simp only [hu] at hgo
                          by_cases hncT : IsNoncharacter cp = true
                          · rw [if_pos hncT] at hgo
                            simp at hgo
                          · rw [if_neg hncT] at hgo
                            have hnc : IsNoncharacter cp = false := by
                              cases hh : IsNoncharacter cp <;> simp_all
                            obtain ⟨hchar, hbound, hk1, hk4⟩ := utf8Step_char hu
                            have hlead : (0x80 : UInt8) ≤ b := by
                              rw [UInt8.le_iff_toNat_le]
                              exact Nat.not_lt.mp (by
                                simpa [UInt8.lt_iff_toNat_lt] using hlt)
                            have hhead : (bs.drop pos).head? = some b := by
                              rw [ByteString.head?_drop, hb]
                            have hcp80 : 0x80 ≤ cp :=
                              utf8Char_cp_ge_0x80_of_lead hchar hhead hlead
                            have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                            have hstrict := (tiny_utf8Denote_of_utf8Step hu).2
                            have hnonchar : tinyIsNoncharacter cp = false := by
                              rw [tinyIsNoncharacter_eq_IsNoncharacter]; exact hnc
                            have htail_len : ∀ w : Nat,
                                (bs.drop (pos + w)).toList.length =
                                  bs.length - (pos + w) := by
                              intro w
                              simpa [ByteString.toList_length] using
                                ByteString.length_drop bs (pos + w)
                            rcases hk with rfl | rfl | rfl | rfl
                            · simp at hgo
                            · have h2le : 2 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                                omega
                              obtain ⟨x, y, hxy⟩ := exists_two_of_length
                                (by rw [ByteString.toList_length]
                                    exact take_length_of_le h2le)
                              have hdec : b :: t =
                                  ((bs.drop pos).take 2).toList ++
                                    (bs.drop (pos + 2)).toList := by
                                rw [← hrest', ← toList_drop_split]
                              rw [hxy] at hdec
                              simp only [List.cons_append, List.nil_append] at hdec
                              injection hdec with _ ht2
                              rw [ht2] at hgo
                              simp only at hgo
                              have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                              have hltn : (bs.drop (pos + 2)).toList.length < n := by
                                rw [htail_len 2]; omega
                              have hfuel' : (bs.drop (pos + 2)).toList.length + 1 ≤ f := by
                                rw [htail_len 2]; omega
                              have hnchar' : nchars + 1 = (cp :: acc).length := by
                                rw [hnchar]; simp
                              have hhigh' : true =
                                  (cp :: acc).any (fun c => decide (0x80 ≤ c)) := by
                                rw [List.any_cons]
                                have hdec : decide (0x80 ≤ cp) = true := by
                                  simp; omega
                                simp [hdec]
                              have hmaxv' : ∀ c ∈ cp :: acc,
                                  c < 0x80 ∨ c ≤ Nat.max maxchar cp := by
                                intro c hc
                                rcases List.mem_cons.mp hc with rfl | hc
                                · exact Or.inr (Nat.le_max_right _ _)
                                · rcases hmaxv c hc with hlow | hhi
                                  · exact Or.inl hlow
                                  · exact Or.inr (Nat.le_trans hhi (Nat.le_max_left _ _))
                              obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                                ih (bs.drop (pos + 2)).toList.length hltn
                                  (bs.drop (pos + 2)).toList rfl (pos + 2)
                                  (cp :: acc) f true (nchars + 1)
                                  (Nat.max maxchar cp) cs e rfl hfuel' hnchar'
                                  hhigh' hmaxv' hgo
                              have hscan : tinyStringScanAux (tinyByteAt bs) bs.length
                                  (f + 1) pos high nchars maxchar =
                                  tinyStringScanAux (tinyByteAt bs) bs.length f
                                    (pos + 2) true (nchars + 1) (Nat.max maxchar cp) := by
                                simp only [tinyStringScanAux]
                                rw [if_pos hipos]
                                rw [hbyte, if_neg hq, if_neg (by
                                  intro hh; apply hbs; simp [hh]),
                                  if_neg (by intro hh; apply hbs; simp [hh]),
                                  if_neg hlt]
                                rw [hstrict]
                                simp only
                                rw [if_neg (by simp [hnonchar])]
                              exact ⟨mf, by rw [hscan]; exact hrec,
                                Nat.le_trans (Nat.le_max_left _ _) hmx, hmemb⟩
                            · have h3le : 3 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                                omega
                              obtain ⟨x, y, z, hxyz⟩ := exists_three_of_length
                                (by rw [ByteString.toList_length]
                                    exact take_length_of_le h3le)
                              have hdec : b :: t =
                                  ((bs.drop pos).take 3).toList ++
                                    (bs.drop (pos + 3)).toList := by
                                rw [← hrest', ← toList_drop_split]
                              rw [hxyz] at hdec
                              simp only [List.cons_append, List.nil_append] at hdec
                              injection hdec with _ ht3
                              rw [ht3] at hgo
                              simp only at hgo
                              have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                              have hltn : (bs.drop (pos + 3)).toList.length < n := by
                                rw [htail_len 3]; omega
                              have hfuel' : (bs.drop (pos + 3)).toList.length + 1 ≤ f := by
                                rw [htail_len 3]; omega
                              have hnchar' : nchars + 1 = (cp :: acc).length := by
                                rw [hnchar]; simp
                              have hhigh' : true =
                                  (cp :: acc).any (fun c => decide (0x80 ≤ c)) := by
                                rw [List.any_cons]
                                have hdec : decide (0x80 ≤ cp) = true := by
                                  simp; omega
                                simp [hdec]
                              have hmaxv' : ∀ c ∈ cp :: acc,
                                  c < 0x80 ∨ c ≤ Nat.max maxchar cp := by
                                intro c hc
                                rcases List.mem_cons.mp hc with rfl | hc
                                · exact Or.inr (Nat.le_max_right _ _)
                                · rcases hmaxv c hc with hlow | hhi
                                  · exact Or.inl hlow
                                  · exact Or.inr (Nat.le_trans hhi (Nat.le_max_left _ _))
                              obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                                ih (bs.drop (pos + 3)).toList.length hltn
                                  (bs.drop (pos + 3)).toList rfl (pos + 3)
                                  (cp :: acc) f true (nchars + 1)
                                  (Nat.max maxchar cp) cs e rfl hfuel' hnchar'
                                  hhigh' hmaxv' hgo
                              have hscan : tinyStringScanAux (tinyByteAt bs) bs.length
                                  (f + 1) pos high nchars maxchar =
                                  tinyStringScanAux (tinyByteAt bs) bs.length f
                                    (pos + 3) true (nchars + 1) (Nat.max maxchar cp) := by
                                simp only [tinyStringScanAux]
                                rw [if_pos hipos]
                                rw [hbyte, if_neg hq, if_neg (by
                                  intro hh; apply hbs; simp [hh]),
                                  if_neg (by intro hh; apply hbs; simp [hh]),
                                  if_neg hlt]
                                rw [hstrict]
                                simp only
                                rw [if_neg (by simp [hnonchar])]
                              exact ⟨mf, by rw [hscan]; exact hrec,
                                Nat.le_trans (Nat.le_max_left _ _) hmx, hmemb⟩
                            · have h4le : 4 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                                omega
                              obtain ⟨x, y, z, w, hxyzw⟩ := exists_four_of_length
                                (by rw [ByteString.toList_length]
                                    exact take_length_of_le h4le)
                              have hdec : b :: t =
                                  ((bs.drop pos).take 4).toList ++
                                    (bs.drop (pos + 4)).toList := by
                                rw [← hrest', ← toList_drop_split]
                              rw [hxyzw] at hdec
                              simp only [List.cons_append, List.nil_append] at hdec
                              injection hdec with _ ht4
                              rw [ht4] at hgo
                              simp only at hgo
                              have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                              have hltn : (bs.drop (pos + 4)).toList.length < n := by
                                rw [htail_len 4]; omega
                              have hfuel' : (bs.drop (pos + 4)).toList.length + 1 ≤ f := by
                                rw [htail_len 4]; omega
                              have hnchar' : nchars + 1 = (cp :: acc).length := by
                                rw [hnchar]; simp
                              have hhigh' : true =
                                  (cp :: acc).any (fun c => decide (0x80 ≤ c)) := by
                                rw [List.any_cons]
                                have hdec : decide (0x80 ≤ cp) = true := by
                                  simp; omega
                                simp [hdec]
                              have hmaxv' : ∀ c ∈ cp :: acc,
                                  c < 0x80 ∨ c ≤ Nat.max maxchar cp := by
                                intro c hc
                                rcases List.mem_cons.mp hc with rfl | hc
                                · exact Or.inr (Nat.le_max_right _ _)
                                · rcases hmaxv c hc with hlow | hhi
                                  · exact Or.inl hlow
                                  · exact Or.inr (Nat.le_trans hhi (Nat.le_max_left _ _))
                              obtain ⟨mf, hrec, hmx, hmemb⟩ :=
                                ih (bs.drop (pos + 4)).toList.length hltn
                                  (bs.drop (pos + 4)).toList rfl (pos + 4)
                                  (cp :: acc) f true (nchars + 1)
                                  (Nat.max maxchar cp) cs e rfl hfuel' hnchar'
                                  hhigh' hmaxv' hgo
                              have hscan : tinyStringScanAux (tinyByteAt bs) bs.length
                                  (f + 1) pos high nchars maxchar =
                                  tinyStringScanAux (tinyByteAt bs) bs.length f
                                    (pos + 4) true (nchars + 1) (Nat.max maxchar cp) := by
                                simp only [tinyStringScanAux]
                                rw [if_pos hipos]
                                rw [hbyte, if_neg hq, if_neg (by
                                  intro hh; apply hbs; simp [hh]),
                                  if_neg (by intro hh; apply hbs; simp [hh]),
                                  if_neg hlt]
                                rw [hstrict]
                                simp only
                                rw [if_neg (by simp [hnonchar])]
                              exact ⟨mf, by rw [hscan]; exact hrec,
                                Nat.le_trans (Nat.le_max_left _ _) hmx, hmemb⟩
  intro rest pos acc fuel high nchars maxchar cs e
  exact main rest.length rest rfl pos acc fuel high nchars maxchar cs e

/-- The accepted model scan of a quote-free body yields the strict UTF-8
reading of the body slice. -/
private theorem tinyStringGo_utf8Reads (bs : Bytes) :
    ∀ (rest : List UInt8) (pos : Nat) (acc : List Nat) (cs : List Nat) (e : Nat),
      rest = (bs.drop pos).toList →
      tinyStringGo bs pos acc rest = some (cs, e) →
      ∃ body : List Nat,
        Utf8Reads ((bs.drop pos).take (e - 1 - pos)) body ∧
        cs = acc.reverse ++ body ∧ pos < e := by
  have main : ∀ n : Nat, ∀ (rest : List UInt8), rest.length = n →
      ∀ (pos : Nat) (acc : List Nat) (cs : List Nat) (e : Nat),
        rest = (bs.drop pos).toList →
        tinyStringGo bs pos acc rest = some (cs, e) →
        ∃ body : List Nat,
          Utf8Reads ((bs.drop pos).take (e - 1 - pos)) body ∧
          cs = acc.reverse ++ body ∧ pos < e := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro rest hlen pos acc cs e hrest hgo
        cases rest with
        | nil => simp [tinyStringGo] at hgo
        | cons b t =>
            have hrest' : (bs.drop pos).toList = b :: t := hrest.symm
            have ht1 : t = (bs.drop (pos + 1)).toList := toList_drop_inv hrest'
            have hb : bs[pos]? = some b := by
              rw [← ByteString.head?_drop, ByteString.head?_toList, hrest']
              rfl
            have hipos : pos < bs.length :=
              (ByteString.getElem?_eq_some_iff.mp hb).1
            have hlen_rest : (b :: t).length = bs.length - pos := by
              rw [← hrest']
              simpa [ByteString.toList_length] using ByteString.length_drop bs pos
            have hn_eq : n = bs.length - pos := hlen.symm.trans hlen_rest
            have htail_len : ∀ w : Nat,
                (bs.drop (pos + w)).toList.length = bs.length - (pos + w) := by
              intro w
              simpa [ByteString.toList_length] using ByteString.length_drop bs (pos + w)
            simp only [tinyStringGo] at hgo
            by_cases hq : b = 0x22
            · rw [if_pos hq] at hgo
              simp only [Option.some.injEq, Prod.mk.injEq] at hgo
              obtain ⟨hcs, he⟩ := hgo
              subst hcs
              subst he
              refine ⟨[], ?_, by simp, by omega⟩
              rw [show pos + 1 - 1 - pos = 0 by omega, ByteString.take_zero]
              exact Utf8Reads.nil
            · rw [if_neg hq] at hgo
              by_cases hbs : (b == 0x5C || decide (b < 0x20)) = true
              · rw [if_pos hbs] at hgo
                simp at hgo
              · rw [if_neg hbs] at hgo
                by_cases hlt : b < 0x80
                · rw [if_pos hlt] at hgo
                  have hltn : t.length < n := by
                    rw [List.length_cons] at hlen; omega
                  obtain ⟨body, hreads, hcs, hgt⟩ :=
                    ih t.length hltn t rfl (pos + 1) (b.toNat :: acc) cs e ht1 hgo
                  refine ⟨b.toNat :: body, ?_, ?_, by omega⟩
                  · have hslice : (bs.drop pos).take (e - 1 - pos) =
                        b +: ((bs.drop (pos + 1)).take (e - 1 - (pos + 1))) := by
                      have hlen' : e - 1 - pos =
                          (e - 1 - (pos + 1)) + 1 := by omega
                      rw [hlen', take_succ_drop hb]
                    rw [hslice]
                    exact Utf8Reads.cons (Utf8Char.one hlt) hreads
                  · rw [hcs, List.reverse_cons, List.append_assoc]
                    rfl
                · rw [if_neg hlt] at hgo
                  cases hu : utf8Step bs pos bs.length with
                  | none =>
                      rw [hu] at hgo
                      simp at hgo
                  | some p =>
                      obtain ⟨cp, k⟩ := p
                      simp only [hu] at hgo
                      by_cases hncT : IsNoncharacter cp = true
                      · rw [if_pos hncT] at hgo
                        simp at hgo
                      · rw [if_neg hncT] at hgo
                        obtain ⟨hchar, hbound, hk1, hk4⟩ := utf8Step_char hu
                        have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                        rcases hk with rfl | rfl | rfl | rfl
                        · simp at hgo
                        · obtain ⟨x, y, hxy⟩ := exists_two_of_length
                            (by
                              have h2le : 2 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                                omega
                              rw [ByteString.toList_length]
                              exact take_length_of_le h2le)
                          have hdec : b :: t =
                              ((bs.drop pos).take 2).toList ++
                                (bs.drop (pos + 2)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxy] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht2
                          rw [ht2] at hgo
                          simp only at hgo
                          have hltn : (bs.drop (pos + 2)).toList.length < n := by
                            have hbnd : pos + 2 ≤ bs.length := by simpa using hbound
                            rw [htail_len 2]
                            omega
                          obtain ⟨body, hreads, hcs, hgt⟩ :=
                            ih (bs.drop (pos + 2)).toList.length hltn
                              (bs.drop (pos + 2)).toList rfl (pos + 2)
                              (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop pos) cp (bs.drop (pos + 2)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          obtain ⟨cb, hcb, hall⟩ := string_utf8Char_append hchar'
                          have hcblen : cb.length = 2 := by
                            have h := congrArg ByteString.length hcb
                            rw [ByteString.length_append, ByteString.length_drop,
                              ByteString.length_drop] at h
                            omega
                          have htake : (bs.drop pos).take 2 = cb := by
                            rw [← hcblen]
                            rw [hcb]
                            exact take_left cb (bs.drop (pos + 2))
                          refine ⟨cp :: body, ?_, ?_, by omega⟩
                          · have hsplit := take_drop_split bs (i := pos)
                              (n := pos + 2) (m := e - 1) (by omega) (by omega)
                            rw [show pos + 2 - pos = 2 by omega, htake,
                              show e - 1 - (pos + 2) = e - 1 - (pos + 2) by rfl] at hsplit
                            rw [hsplit]
                            exact Utf8Reads.cons (hall _) hreads
                          · rw [hcs, List.reverse_cons, List.append_assoc]
                            rfl
                        · obtain ⟨x, y, z, hxyz⟩ := exists_three_of_length
                            (by
                              have h3le : 3 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                                omega
                              rw [ByteString.toList_length]
                              exact take_length_of_le h3le)
                          have hdec : b :: t =
                              ((bs.drop pos).take 3).toList ++
                                (bs.drop (pos + 3)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxyz] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht3
                          rw [ht3] at hgo
                          simp only at hgo
                          have hltn : (bs.drop (pos + 3)).toList.length < n := by
                            have hbnd : pos + 3 ≤ bs.length := by simpa using hbound
                            rw [htail_len 3]
                            omega
                          obtain ⟨body, hreads, hcs, hgt⟩ :=
                            ih (bs.drop (pos + 3)).toList.length hltn
                              (bs.drop (pos + 3)).toList rfl (pos + 3)
                              (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop pos) cp (bs.drop (pos + 3)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          obtain ⟨cb, hcb, hall⟩ := string_utf8Char_append hchar'
                          have hcblen : cb.length = 3 := by
                            have h := congrArg ByteString.length hcb
                            rw [ByteString.length_append, ByteString.length_drop,
                              ByteString.length_drop] at h
                            omega
                          have htake : (bs.drop pos).take 3 = cb := by
                            rw [← hcblen]
                            rw [hcb]
                            exact take_left cb (bs.drop (pos + 3))
                          refine ⟨cp :: body, ?_, ?_, by omega⟩
                          · have hsplit := take_drop_split bs (i := pos)
                              (n := pos + 3) (m := e - 1) (by omega) (by omega)
                            rw [show pos + 3 - pos = 3 by omega, htake] at hsplit
                            rw [hsplit]
                            exact Utf8Reads.cons (hall _) hreads
                          · rw [hcs, List.reverse_cons, List.append_assoc]
                            rfl
                        · obtain ⟨x, y, z, w, hxyzw⟩ := exists_four_of_length
                            (by
                              have h4le : 4 ≤ (bs.drop pos).length := by
                                rw [ByteString.length_drop]
                                have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                                omega
                              rw [ByteString.toList_length]
                              exact take_length_of_le h4le)
                          have hdec : b :: t =
                              ((bs.drop pos).take 4).toList ++
                                (bs.drop (pos + 4)).toList := by
                            rw [← hrest', ← toList_drop_split]
                          rw [hxyzw] at hdec
                          simp only [List.cons_append, List.nil_append] at hdec
                          injection hdec with _ ht4
                          rw [ht4] at hgo
                          simp only at hgo
                          have hltn : (bs.drop (pos + 4)).toList.length < n := by
                            have hbnd : pos + 4 ≤ bs.length := by simpa using hbound
                            rw [htail_len 4]
                            omega
                          obtain ⟨body, hreads, hcs, hgt⟩ :=
                            ih (bs.drop (pos + 4)).toList.length hltn
                              (bs.drop (pos + 4)).toList rfl (pos + 4)
                              (cp :: acc) cs e rfl hgo
                          have hchar' : Utf8Char (bs.drop pos) cp (bs.drop (pos + 4)) := by
                            rw [ByteString.drop_drop] at hchar
                            exact hchar
                          obtain ⟨cb, hcb, hall⟩ := string_utf8Char_append hchar'
                          have hcblen : cb.length = 4 := by
                            have h := congrArg ByteString.length hcb
                            rw [ByteString.length_append, ByteString.length_drop,
                              ByteString.length_drop] at h
                            omega
                          have htake : (bs.drop pos).take 4 = cb := by
                            rw [← hcblen]
                            rw [hcb]
                            exact take_left cb (bs.drop (pos + 4))
                          refine ⟨cp :: body, ?_, ?_, by omega⟩
                          · have hsplit := take_drop_split bs (i := pos)
                              (n := pos + 4) (m := e - 1) (by omega) (by omega)
                            rw [show pos + 4 - pos = 4 by omega, htake] at hsplit
                            rw [hsplit]
                            exact Utf8Reads.cons (hall _) hreads
                          · rw [hcs, List.reverse_cons, List.append_assoc]
                            rfl
  intro rest pos acc cs e hrest hgo
  exact main rest.length rest rfl pos acc cs e hrest hgo

private theorem decodeBodyFrom_mono {bs : Bytes} {to fuel i : Nat} {cs : List Nat}
    (h : decodeBodyFrom bs to fuel i = some cs) :
    decodeBodyFrom bs to (fuel + 1) i = some cs := by
  induction fuel generalizing i cs with
  | zero =>
      unfold decodeBodyFrom at h ⊢
      by_cases hi : i ≥ to
      · rw [if_pos hi] at h ⊢
        exact h
      · rw [if_neg hi] at h
        cases h
  | succ f ih =>
      unfold decodeBodyFrom at h ⊢
      by_cases hi : i ≥ to
      · rw [if_pos hi] at h ⊢
        exact h
      · rw [if_neg hi] at h ⊢
        cases hu : utf8Step bs i to with
        | none => rw [hu] at h; simp at h
        | some p =>
            obtain ⟨cp, k⟩ := p
            rw [hu] at h
            dsimp only at h ⊢
            cases hrec : decodeBodyFrom bs to f (i + k) with
            | none => rw [hrec] at h; simp at h
            | some cs' =>
                rw [hrec] at h
                simp only [Option.map_some, Option.some.injEq] at h
                rw [ih hrec]
                simpa [Option.map_some, Option.some.injEq] using h

private theorem utf8TraceFuel_decodeBody {bs : Bytes} {i len fuel : Nat}
    {cs : List Nat}
    (h : decodeBodyFrom bs len fuel i = some cs) :
    (utf8TraceFuel (tinyByteAt bs) i len fuel).1.map (fun r => r.cp) = cs := by
  induction fuel generalizing i cs with
  | zero =>
      unfold decodeBodyFrom at h
      by_cases hi : i ≥ len
      · rw [if_pos hi] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [utf8TraceFuel]
      · rw [if_neg hi] at h
        cases h
  | succ f ih =>
      unfold decodeBodyFrom at h
      by_cases hi : i ≥ len
      · rw [if_pos hi] at h
        simp only [Option.some.injEq] at h
        subst h
        have hnot : ¬ i < len := by omega
        simp [utf8TraceFuel, hnot]
      · rw [if_neg hi] at h
        cases hu : utf8Step bs i len with
        | none => rw [hu] at h; simp at h
        | some p =>
            obtain ⟨cp, k⟩ := p
            rw [hu] at h
            dsimp only at h
            cases hrec : decodeBodyFrom bs len f (i + k) with
            | none => rw [hrec] at h; simp at h
            | some cs' =>
                rw [hrec] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst h
                have hden := (tiny_utf8Denote_of_utf8Step hu).1
                have hilt : i < len := by omega
                have htail := ih hrec
                rw [utf8TraceFuel]
                simp only [if_pos hilt, hden, List.map_cons]
                rw [htail]

private theorem utf8Reads_cp_le_max {B : Bytes} {cs : List Nat}
    (h : Utf8Reads B cs) : ∀ c ∈ cs, c ≤ 0x10FFFF := by
  induction h with
  | nil => intro c hc; cases hc
  | cons hchar hrest ih =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · have hsc := utf8Char_scalar hchar
        exact hsc.1
      · exact ih c hc'

private theorem utf8TraceFuel_body_eq_decodeBody (body : List UInt8)
    {cs : List Nat}
    (h : decodeBody (ByteString.literal body) 0 body.length = some cs) :
    (utf8TraceFuel (tinyByteAt (ByteString.literal body)) 0 body.length
        (body.length + 1)).1.map (fun r => r.cp) = cs := by
  unfold decodeBody at h
  have hmono := decodeBodyFrom_mono h
  have h' : decodeBodyFrom (ByteString.literal body) body.length
      (body.length + 1) 0 = some cs := by
    simpa using hmono
  exact utf8TraceFuel_decodeBody h'

private theorem tinyDocArena_asciiSourceByte (bytes : List UInt8) (k : Nat) :
    asciiSourceByte (tinyDocArena bytes).2 (tinyDocArena bytes).1 k =
      bytes.getD k 0 := by
  unfold asciiSourceByte memByte
  exact tinyDocArena_utf8MemByte bytes k

private theorem tinyStringBytesFrom_tinyByteAt_eq (bs : Bytes) (pos len : Nat)
    (hlen : pos + len ≤ bs.length) :
    tinyStringBytesFrom (tinyByteAt bs) pos len =
      ((bs.drop pos).take len).toList := by
  unfold tinyStringBytesFrom
  have hlenR : (((bs.drop pos).take len).toList).length = len := by
    rw [ByteString.toList_length]
    have h1 := ByteString.length_take (bs.drop pos) len
    have h2 := ByteString.length_drop bs pos
    have hmin : min len (bs.drop pos).length = len := by
      rw [Nat.min_eq_left]
      omega
    exact h1.trans hmin
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len
  · have hkR : k < (((bs.drop pos).take len).toList).length := by rw [hlenR]; exact hk
    rw [List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some]
    have hRq : (((bs.drop pos).take len).toList)[k]? =
        some (tinyByteAt bs (pos + k)) := by
      rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_take, if_pos hk]
      rw [← ByteString.toList_getElem?_eq_getElem? (bs.drop pos) k]
      rw [ByteString.toList_drop, List.getElem?_drop]
      have hkList : pos + k < bs.toList.length := by
        have hlen' : pos + len ≤ bs.toList.length := by
          rw [ByteString.toList_length]; exact hlen
        omega
      have hsome : bs[pos + k]? = some (bs.toList[pos + k]'hkList) := by
        have h := ByteString.toList_getElem?_eq_getElem? bs (pos + k)
        rw [List.getElem?_eq_getElem hkList] at h
        exact h.symm
      rw [ByteString.toList_getElem?_eq_getElem? bs (pos + k), hsome]
      simp [tinyByteAt, hsome]
    rw [hRq]
  · have hkR : ¬ k < (((bs.drop pos).take len).toList).length := by
      rw [hlenR]; omega
    rw [List.getElem?_map]
    rw [List.getElem?_eq_none (show (List.range len).length ≤ k by simp; omega)]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hkR)]
    simp

private theorem land_unicodeKnownMask_eq_self {mf c : Nat}
    (hcm : c ≤ mf) (hcMax : c ≤ 0x10FFFF) :
    Nat.land c (unicodeKnownMask (unicodeWidthC mf)) = c := by
  unfold unicodeWidthC unicodeKnownMask
  by_cases hbig : mf > 0x10FFFF
  · simp only [hbig, ↓reduceIte]
    have hlt : c < 2 ^ 32 := by omega
    have hmask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
    rw [hmask]
    simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt
  · simp only [hbig, ↓reduceIte]
    by_cases h100 : mf < 0x100
    · simp only [h100, ↓reduceIte]
      have hlt : c < 2 ^ 8 := by omega
      have hmask : (0xFF : Nat) = 2 ^ 8 - 1 := by decide
      rw [hmask]
      simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt
    · simp only [h100, ↓reduceIte]
      by_cases h10000 : mf < 0x10000
      · simp only [h10000, ↓reduceIte]
        have hlt : c < 2 ^ 16 := by omega
        have hmask : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
        rw [hmask]
        simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt
      · simp only [h10000, ↓reduceIte]
        have hlt : c < 2 ^ 32 := by omega
        have hmask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
        rw [hmask]
        simpa [Nat.land_eq] using Nat.and_two_pow_sub_one_of_lt_two_pow hlt

private theorem tinyByteAt_literal (l : List UInt8) (k : Nat) :
    tinyByteAt (ByteString.literal l) k = l.getD k 0 := by
  unfold tinyByteAt
  simp [ByteString.getElem?_literal, List.getD_eq_getElem?_getD]

private theorem bytestring_take_length (bs : Bytes) : bs.take bs.length = bs := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take]
  exact List.take_of_length_le (by simp [ByteString.toList_length])

private theorem list_any_false_iff_nat (p : Nat → Bool) (l : List Nat) :
    l.any p = false ↔ ∀ a ∈ l, p a = false := by
  constructor
  · intro h a ha
    cases hp : p a with
    | false => rfl
    | true =>
        have htrue : l.any p = true := List.any_eq_true.mpr ⟨a, ha, hp⟩
        rw [htrue] at h
        cases h
  · intro h
    cases hany : l.any p with
    | false => rfl
    | true =>
        obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp hany
        have hfa := h a ha
        rw [hp] at hfa
        cases hfa

private theorem utf8Reads_ascii_eq {B : Bytes} {cs : List Nat}
    (h : Utf8Reads B cs) (hlt : ∀ c ∈ cs, c < 0x80) :
    cs = B.toList.map UInt8.toNat := by
  induction h with
  | nil => simp
  | @cons b rest c cs hchar hrest ih =>
      have hc : c < 0x80 := hlt c (by simp)
      have hrestlt : ∀ c' ∈ cs, c' < 0x80 := by
        intro c' hc'; exact hlt c' (by simp [hc'])
      cases hchar with
      | one hb =>
          rw [ByteString.toList_cons, List.map_cons, ih hrestlt]
      | two h0 h0' h1 h1' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1'
          omega
      | three₀ h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2'
          omega
      | three₁ h0 h0' h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1' h2 h2'
          omega
      | three₂ h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2'
          omega
      | three₃ h0 h0' h1 h1' h2 h2' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1' h2 h2'
          omega
      | four₀ h1 h1' h2 h2' h3 h3' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2' h3 h3'
          omega
      | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h0 h0' h1 h1' h2 h2' h3 h3'
          omega
      | four₂ h1 h1' h2 h2' h3 h3' =>
          exfalso
          simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h1 h1' h2 h2' h3 h3'
          omega

private theorem unicodeWidthC_le_of_le {c mf : Nat} (hcm : c ≤ mf)
    (hcMax : c ≤ 0x10FFFF) :
    c ≤ unicodeWidthC mf := by
  unfold unicodeWidthC
  by_cases hbig : mf > 0x10FFFF
  · simp [hbig]; exact hcMax
  · simp [hbig]; exact hcm

private theorem unicodeWidthC_gt_7F_of_ge {mf : Nat} (hmf : 0x80 ≤ mf) :
    ¬ unicodeWidthC mf ≤ 0x7F := by
  unfold unicodeWidthC
  by_cases hbig : mf > 0x10FFFF
  · simp [hbig]
  · simp [hbig]; omega

private theorem list_map_knownMask_id {cs : List Nat} {mf : Nat}
    (hle : ∀ c ∈ cs, c ≤ mf) (hmax : ∀ c ∈ cs, c ≤ 0x10FFFF) :
    cs.map (fun c => Nat.land c (unicodeKnownMask (unicodeWidthC mf))) = cs := by
  induction cs with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons]
      have ha := land_unicodeKnownMask_eq_self (hle a (by simp)) (hmax a (by simp))
      rw [ha]
      congr 1
      exact ih (fun c hc => hle c (by simp [hc]))
        (fun c hc => hmax c (by simp [hc]))

private theorem tinyKnownCodePoints_of_utf8Reads
    {B : Bytes} {cs : List Nat} {mf : Nat}
    (hreads : Utf8Reads B cs)
    (hbound : ∀ c ∈ cs, c < 0x80 ∨ c ≤ mf)
    (hany : cs.any (fun c => decide (0x80 ≤ c)) = true)
    (hmax : ∀ c ∈ cs, c ≤ 0x10FFFF) :
    tinyKnownCodePoints B.toList B.length mf = cs := by
  have hmf80 : 0x80 ≤ mf := by
    obtain ⟨c, hc, hdec⟩ := List.any_eq_true.mp hany
    have h80 : 0x80 ≤ c := of_decide_eq_true hdec
    rcases hbound c hc with h | h <;> omega
  have hle : ∀ c ∈ cs, c ≤ mf := by
    intro c hc; rcases hbound c hc with h | h <;> omega
  have hreadsL : Utf8Reads (ByteString.literal B.toList) cs := by
    rw [ByteString.literal_toList]
    exact hreads
  have hdec : decodeBody (ByteString.literal B.toList) 0 B.toList.length = some cs := by
    rw [decodeBody_spec_fixed (ByteString.literal B.toList) 0 B.toList.length cs
      (by rw [literal_length]; exact Nat.le_refl _)]
    have hslice : ((ByteString.literal B.toList).drop 0).take
        (B.toList.length - 0) = ByteString.literal B.toList := by
      rw [Nat.sub_zero, ByteString.drop_zero]
      rw [← literal_length]
      exact bytestring_take_length _
    rw [hslice]
    exact hreadsL
  have htrace := utf8TraceFuel_body_eq_decodeBody B.toList hdec
  have hfn : (fun k => asciiSourceByte (tinyDocArena B.toList).2
      (tinyDocArena B.toList).1 k) =
      tinyByteAt (ByteString.literal B.toList) := by
    funext k
    rw [tinyDocArena_asciiSourceByte]
    exact (tinyByteAt_literal B.toList k).symm
  unfold tinyKnownCodePoints tinyBytesArena
  rw [unicodeKnownValues_eq_trace]
  rw [hfn]
  have hlen : B.length = B.toList.length := (ByteString.toList_length B).symm
  rw [hlen]
  rw [show (utf8TraceFuel (tinyByteAt (ByteString.literal B.toList)) 0 B.toList.length
        (B.toList.length + 1)).1.map
          (fun r => Nat.land r.cp (unicodeKnownMask (unicodeWidthC mf))) =
      ((utf8TraceFuel (tinyByteAt (ByteString.literal B.toList)) 0 B.toList.length
        (B.toList.length + 1)).1.map (fun r => r.cp)).map
          (fun c => Nat.land c (unicodeKnownMask (unicodeWidthC mf))) by
    rw [List.map_map]; rfl]
  rw [htrace]
  exact list_map_knownMask_id hle hmax

private theorem tinyKnownCodePointsOkB_of_eq {B : Bytes} {cs : List Nat} {mf : Nat}
    (hknown : tinyKnownCodePoints B.toList B.length mf = cs)
    (hle : ∀ c ∈ cs, c ≤ unicodeWidthC mf) :
    tinyKnownCodePointsOkB B.toList B.length cs.length mf = true := by
  unfold tinyKnownCodePointsOkB
  dsimp only
  rw [Bool.and_eq_true_iff]
  constructor
  · rw [hknown]
    simp
  · rw [hknown, List.all_eq_true]
    intro c hc
    exact decide_eq_true (hle c hc)

private theorem tinyValueFuel_string_dispatch
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {fuel : Nat} {ks : TinyKeyClientState}
    (hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n)
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x22) :
    tinyValueFuel S E ops (fuel + 1) ks =
      tinyStringStep S E ops false ks := by
  unfold tinyValueFuel
  rw [if_neg hguard]
  rw [hbyte]
  simp

theorem tinyValueFuel_string_branch (fuel : Nat) :
    TinyStringBranch fuel := by
  intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hquote hstrbm
  have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hquote).1
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x22 := by
    rw [hbytes, hi]
    exact tinyByteAt_eq_of_getElem? hquote
  unfold tinyString at hstrbm
  cases hgo : tinyStringGo bs (i + 1) [] (bs.drop (i + 1)).toList with
  | none => rw [hgo] at hstrbm; simp at hstrbm
  | some p =>
      obtain ⟨cs, j0⟩ := p
      rw [hgo] at hstrbm
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstrbm
      obtain ⟨hv, hj⟩ := hstrbm
      subst hv
      subst hj
      obtain ⟨body, hreads_body, hcs_body, hposlt⟩ :=
        tinyStringGo_utf8Reads bs (bs.drop (i + 1)).toList (i + 1) [] cs j0 rfl hgo
      have hcsEq : cs = body := by simpa using hcs_body
      rw [← hcsEq] at hreads_body
      have hfuel : ((bs.drop (i + 1)).toList).length + 1 ≤
          bs.length - (i + 1) + 1 := by
        rw [toList_drop_length_eq bs (i + 1) (by omega)]
        omega
      obtain ⟨mf, hscan, -, hmfbound⟩ :=
        tinyStringScanAux_go bs (bs.drop (i + 1)).toList (i + 1) []
          (bs.length - (i + 1) + 1) false 0 0 cs j0 rfl hfuel rfl rfl
          (by intro c hc; cases hc) hgo
      have hclose := tinyStringScanAux_close_bounds (tinyByteAt bs) bs.length
        (bs.length - (i + 1) + 1) (i + 1) false 0 0 (j0 - 1)
        (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf hscan
      obtain ⟨hlen_ge, hclose_lt⟩ := hclose
      let len := j0 - 1 - (i + 1)
      let bodyRaw := tinyStringBytesFrom (tinyByteAt bs) (i + 1) len
      have hbodyEq : bodyRaw = ((bs.drop (i + 1)).take len).toList := by
        unfold bodyRaw len
        exact tinyStringBytesFrom_tinyByteAt_eq bs (i + 1)
          (j0 - 1 - (i + 1)) (by omega)
      have hbodyLen : bodyRaw.length = len := by
        unfold bodyRaw
        exact tinyStringBytesFrom_length _ _ _
      have hreads : Utf8Reads ((bs.drop (i + 1)).take len) cs := hreads_body
      have hcpMax : ∀ c ∈ cs, c ≤ 0x10FFFF := utf8Reads_cp_le_max hreads
      let ksPos : TinyKeyClientState :=
        { ks with st := { ks.st with
            cur := { ks.st.cur with i := j0 - 1 + 1 } } }
      have hz : j0 - 1 + 1 = j0 := by omega
      have hstepVal : tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks =
          (if !(cs.any (fun c => decide (0x80 ≤ c))) then
            tinyStringKeyedAsciiStep shippedTinyValueOps.newAscii false bodyRaw len ksPos
          else
            match shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf with
            | (.ok o, ks'') => (.ok o, ks'')
            | (.error f, ks'') => (.error (.fail f), ks'')) := by
        unfold tinyStringStep tinyStringStepDef
        dsimp only
        rw [hbytes, hn, hi]
        simp only [hscan]
        dsimp only [ksPos, bodyRaw, len]
        simp only [hbytes, hn, hi]
        rfl
      by_cases hany : (cs.any (fun c => decide (0x80 ≤ c))) = true
      · -- non-ASCII branch: newUnicodeKnown
        obtain ⟨c0, hc0, hc0dec⟩ := List.any_eq_true.mp hany
        have hc080 : 0x80 ≤ c0 := of_decide_eq_true hc0dec
        have hmf80 : 0x80 ≤ mf := by
          rcases hmfbound c0 hc0 with h | h <;> omega
        have hle : ∀ c ∈ cs, c ≤ mf := by
          intro c hc; rcases hmfbound c hc with h | h <;> omega
        have hleW : ∀ c ∈ cs, c ≤ unicodeWidthC mf :=
          fun c hc => unicodeWidthC_le_of_le (hle c hc) (hcpMax c hc)
        have hknown := tinyKnownCodePoints_of_utf8Reads hreads hmfbound hany hcpMax
        have hsliceLen2 : ((bs.drop (i + 1)).take len).length = len := by
          rw [ByteString.length_take]
          have hdropLen : (bs.drop (i + 1)).length = bs.length - (i + 1) :=
            ByteString.length_drop bs (i + 1)
          omega
        have hknownB : tinyKnownCodePoints bodyRaw len mf = cs := by
          have hknown' := hknown
          rw [hsliceLen2] at hknown'
          rw [hbodyEq]
          exact hknown'
        have hwidth := unicodeWidthC_gt_7F_of_ge hmf80
        have hokB : tinyKnownCodePointsOkB bodyRaw len cs.length mf = true := by
          unfold tinyKnownCodePointsOkB
          dsimp only
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [hknownB]
            simp
          · rw [hknownB, List.all_eq_true]
            intro c hc
            exact decide_eq_true (hleW c hc)
        have hna : shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf =
            (.ok (freshObjId ksPos.st.inv),
             { ksPos with st := { ksPos.st with inv :=
                (ksPos.st.inv.alloc (freshObjId ksPos.st.inv)
                  (.str { kind := StrKind.ofMaxChar (unicodeWidthC mf),
                          codePoints := tinyKnownCodePoints bodyRaw len mf })) } }) := by
          unfold shippedTinyValueOps shippedTinyConstructorOps shippedNewUnicodeKnown
          dsimp only
          rw [if_neg hwidth]
          rw [if_pos hokB]
        let st : PyStr :=
          { kind := StrKind.ofMaxChar (unicodeWidthC mf), codePoints := cs }
        let ksOut : TinyKeyClientState :=
          { ks with st := { ks.st with
              cur := { ks.st.cur with i := j0 },
              inv := (ks.st.inv.alloc (freshObjId ks.st.inv) (.str st)) } }
        have hna' : shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          have hna2 := hna
          rw [hknownB] at hna2
          simpa [ksOut, ksPos, st, hz] using hna2
        have hstep : tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          rw [hstepVal]
          simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hna']
        have hfull := tinyStringStep_contract (S := tinySingletons) (E := dictEnv)
          (ops := shippedTinyValueOps) shippedTinyValueOps_spec false m0
        have hstepFst : (tinyStringStep tinySingletons dictEnv shippedTinyValueOps
            false ks).1 = .ok (freshObjId ks.st.inv) := by rw [hstep]
        have hpost := (hfull ks hinv hitems herr
          (by rw [hi, hn]; exact hilt) (by rw [hn]; exact hbound)).1
          (freshObjId ks.st.inv) hstepFst
        rw [hstep] at hpost
        have hpostInv := hpost.1
        have hpostKeep := hpost
        obtain ⟨-, -, -, hnOut, hbytesOut, -, -, -, -, -, -, -, -⟩ := hpost
        have hpresStr : TinyHeapPreserved ks ksOut :=
          TinyHeapPreserved.of_alloc_fresh (.str st)
            (by simp [PyObject.children]) rfl rfl
        refine ⟨freshObjId ks.st.inv, ksOut, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tinyValueFuel_string_dispatch hguard hbyte]
          exact hstep
        · rfl
        · show ksOut.st.cur.n = bs.length
          rw [show ksOut.st.cur.n = ks.st.cur.n from hnOut, hn]
        · show ksOut.st.cur.bytes = tinyByteAt bs
          rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from hbytesOut, hbytes]
        · unfold TinyValueDenotes
          refine ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
            (st := tinyInvState ksOut.st.inv) (o := freshObjId ks.st.inv)
            (ps := st) (cs := cs) ?_ rfl
          unfold CellIs
          refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
          simpa [ksOut, st, tinyInvState] using heap_lookup_fresh_alloc ks.st.inv (.str st)
        · exact hpostKeep
        · refine ⟨hpresStr, ?_, ?_⟩
          · intro hcont
            simpa [ksOut] using
              TinyKeyCacheContent.transport_inv (S := tinySingletons) (m0 := m0)
                hinv hpostInv rfl rfl hcont hpresStr
          · exact Or.inl (Heap.lookup_eq_none_of_not_mem_objects
              tinyFreshObjId_notMemObjects_local)
      · have hanyF : (cs.any (fun c => decide (0x80 ≤ c))) = false := by
          cases hb : (cs.any (fun c => decide (0x80 ≤ c))) with
          | false => rfl
          | true => exact absurd hb hany
        have hall : ∀ c ∈ cs, c < 0x80 := by
          intro c hc
          have hf := (list_any_false_iff_nat _ cs).mp hanyF c hc
          have hnot : ¬ (0x80 ≤ c) := of_decide_eq_false hf
          omega
        have hascii : cs = ((bs.drop (i + 1)).take len).toList.map UInt8.toNat :=
          utf8Reads_ascii_eq hreads hall
        have hbodyMap : bodyRaw.map UInt8.toNat = cs := by
          rw [hbodyEq, ← hascii]
        have htakeLen : bodyRaw.take len = bodyRaw := by
          apply List.take_of_length_le
          omega
        have hasciiCps : tinyAsciiCodePoints bodyRaw len = cs := by
          unfold tinyAsciiCodePoints
          rw [htakeLen]
          exact hbodyMap
        have hokAscii : tinyAsciiCodePointsOkB bodyRaw len = true := by
          unfold tinyAsciiCodePointsOkB
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [decide_eq_true_eq]
            unfold tinyAsciiCodePoints
            simp [htakeLen, hbodyLen]
          · rw [List.all_eq_true]
            intro b hb
            rw [decide_eq_true_eq]
            rw [htakeLen] at hb
            have hmem : b.toNat ∈ cs := by
              rw [← hbodyMap]
              exact List.mem_map.mpr ⟨b, hb, rfl⟩
            have := hall b.toNat hmem
            omega
        have hna : shippedTinyValueOps.newAscii ksPos bodyRaw len =
            (.ok (freshObjId ksPos.st.inv),
             { ksPos with st := { ksPos.st with inv :=
                (ksPos.st.inv.alloc (freshObjId ksPos.st.inv)
                  (.str { kind := StrKind.ascii,
                          codePoints := tinyAsciiCodePoints bodyRaw len })) } }) := by
          unfold shippedTinyValueOps shippedTinyConstructorOps shippedNewAscii
          dsimp only
          rw [if_pos hokAscii]
        let st : PyStr := { kind := StrKind.ascii, codePoints := cs }
        let ksOut : TinyKeyClientState :=
          { ks with st := { ks.st with
              cur := { ks.st.cur with i := j0 },
              inv := (ks.st.inv.alloc (freshObjId ks.st.inv) (.str st)) } }
        have hna' : shippedTinyValueOps.newAscii ksPos bodyRaw len =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          have hna2 := hna
          rw [hasciiCps] at hna2
          simpa [ksOut, ksPos, st, hz] using hna2
        have hstep : tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks =
            (.ok (freshObjId ks.st.inv), ksOut) := by
          rw [hstepVal]
          simp only [hanyF, Bool.not_false, ↓reduceIte]
          unfold tinyStringKeyedAsciiStep
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hna']
        have hfull := tinyStringStep_contract (S := tinySingletons) (E := dictEnv)
          (ops := shippedTinyValueOps) shippedTinyValueOps_spec false m0
        have hstepFst : (tinyStringStep tinySingletons dictEnv shippedTinyValueOps
            false ks).1 = .ok (freshObjId ks.st.inv) := by rw [hstep]
        have hpost := (hfull ks hinv hitems herr
          (by rw [hi, hn]; exact hilt) (by rw [hn]; exact hbound)).1
          (freshObjId ks.st.inv) hstepFst
        rw [hstep] at hpost
        have hpostInv := hpost.1
        have hpostKeep := hpost
        obtain ⟨-, -, -, hnOut, hbytesOut, -, -, -, -, -, -, -, -⟩ := hpost
        have hpresStr : TinyHeapPreserved ks ksOut :=
          TinyHeapPreserved.of_alloc_fresh (.str st)
            (by simp [PyObject.children]) rfl rfl
        refine ⟨freshObjId ks.st.inv, ksOut, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tinyValueFuel_string_dispatch hguard hbyte]
          exact hstep
        · rfl
        · show ksOut.st.cur.n = bs.length
          rw [show ksOut.st.cur.n = ks.st.cur.n from hnOut, hn]
        · show ksOut.st.cur.bytes = tinyByteAt bs
          rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from hbytesOut, hbytes]
        · unfold TinyValueDenotes
          refine ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
            (st := tinyInvState ksOut.st.inv) (o := freshObjId ks.st.inv)
            (ps := st) (cs := cs) ?_ rfl
          unfold CellIs
          refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
          simpa [ksOut, st, tinyInvState] using heap_lookup_fresh_alloc ks.st.inv (.str st)
        · exact hpostKeep
        · refine ⟨hpresStr, ?_, ?_⟩
          · intro hcont
            simpa [ksOut] using
              TinyKeyCacheContent.transport_inv (S := tinySingletons) (m0 := m0)
                hinv hpostInv rfl rfl hcont hpresStr
          · exact Or.inl (Heap.lookup_eq_none_of_not_mem_objects
              tinyFreshObjId_notMemObjects_local)

private theorem tinyKeyLookupStep_content {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} {bytes : List UInt8} {len : Nat}
    (hinv : TinyKeyInvariant S m0 ks)
    (hcont : TinyKeyCacheContent ks.kc ks.st.inv)
    (hlen : len ≤ bytes.length) :
    TinyKeyCacheContent (tinyKeyLookupStep ks bytes len).2.kc
      (tinyKeyLookupStep ks bytes len).2.st.inv := by
  have hcon := keyCacheLookup_contract (S := S) hinv.cache hlen
  dsimp only at hcon
  rcases hcon with ⟨-, -, hsingle, htable, -, -, -, -⟩
  have hout : (tinyKeyLookupStep ks bytes len).2 =
      { ks with kc := (keyCacheLookup ks.kc bytes len).2 } := by
    unfold tinyKeyLookupStep
    dsimp only
    cases h : (keyCacheLookup ks.kc bytes len).1 <;> rfl
  rw [hout]
  exact TinyKeyCacheContent.of_single_table_eq hcont hsingle htable

private theorem tinyKeyLookupStep_hit_lookup {ks : TinyKeyClientState}
    {bytes : List UInt8} {len : Nat} {key : ObjId}
    {lk2 : TinyKeyClientState}
    (h : tinyKeyLookupStep ks bytes len = (some key, lk2)) :
    (keyCacheLookup ks.kc bytes len).1 = some key := by
  unfold tinyKeyLookupStep at h
  cases hkl : keyCacheLookup ks.kc bytes len with
  | mk hit kc' =>
      rw [hkl] at h
      dsimp only at h
      cases hit with
      | none => simp at h
      | some obj =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact congrArg some h.1

private theorem tinyKeyLookupStep_eq_of_none {ks : TinyKeyClientState}
    {bytes : List UInt8} {len : Nat} {lk2 : TinyKeyClientState}
    (h : tinyKeyLookupStep ks bytes len = (none, lk2)) :
    lk2 = { ks with kc := (keyCacheLookup ks.kc bytes len).2 } := by
  unfold tinyKeyLookupStep at h
  dsimp only at h
  cases hkl : keyCacheLookup ks.kc bytes len with
  | mk hit kc' =>
      rw [hkl] at h
      dsimp only at h
      cases hit with
      | none => exact (Prod.mk.inj h).2.symm
      | some obj => simp at h

/-- The keyed `Tiny.string(true)` source branch on an accepted model string:
cache hit, miss/content store, and heap/content preservation. -/
theorem tinyStringStep_keyed_branch {m0 : Mem} {ks : TinyKeyClientState}
    {bs : Bytes} {i : Nat} {cs : List Nat} {j : Nat}
    (hinv : TinyKeyInvariant tinySingletons m0 ks)
    (hitems : ks.st.items = [])
    (herr : ks.st.inv.err = none)
    (hn : ks.st.cur.n = bs.length)
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hi : ks.st.cur.i = i)
    (hbound : bs.length ≤ tinyBoundBytes)
    (hcont : TinyKeyCacheContent ks.kc ks.st.inv)
    (hquote : bs[i]? = some 0x22)
    (hstr : tinyString bs i = some (.string cs, j)) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string cs) ∧
      TinyKeyedStringPost tinySingletons m0 ks o ks' := by
  have hstrOrig := hstr
  have hilt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hquote).1
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  have hbyte : ks.st.cur.bytes ks.st.cur.i = 0x22 := by
    rw [hbytes, hi]
    exact tinyByteAt_eq_of_getElem? hquote
  unfold tinyString at hstr
  cases hgo : tinyStringGo bs (i + 1) [] (bs.drop (i + 1)).toList with
  | none => rw [hgo] at hstr; simp at hstr
  | some p =>
      obtain ⟨cs0, j0⟩ := p
      rw [hgo] at hstr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstr
      obtain ⟨hv, hj⟩ := hstr
      injection hv with hcs0
      subst cs0
      obtain ⟨body, hreads_body, hcs_body, hposlt⟩ :=
        tinyStringGo_utf8Reads bs (bs.drop (i + 1)).toList (i + 1) [] cs j0 rfl hgo
      have hcsEq : cs = body := by simpa using hcs_body
      rw [← hcsEq] at hreads_body
      have hfuel : ((bs.drop (i + 1)).toList).length + 1 ≤
          bs.length - (i + 1) + 1 := by
        rw [toList_drop_length_eq bs (i + 1) (by omega)]
        omega
      obtain ⟨mf, hscan, -, hmfbound⟩ :=
        tinyStringScanAux_go bs (bs.drop (i + 1)).toList (i + 1) []
          (bs.length - (i + 1) + 1) false 0 0 cs j0 rfl hfuel rfl rfl
          (by intro c hc; cases hc) hgo
      have hclose := tinyStringScanAux_close_bounds (tinyByteAt bs) bs.length
        (bs.length - (i + 1) + 1) (i + 1) false 0 0 (j0 - 1)
        (cs.any (fun c => decide (0x80 ≤ c))) cs.length mf hscan
      obtain ⟨hlen_ge, hclose_lt⟩ := hclose
      let len := j0 - 1 - (i + 1)
      let bodyRaw := tinyStringBytesFrom (tinyByteAt bs) (i + 1) len
      have hbodyEq : bodyRaw = ((bs.drop (i + 1)).take len).toList := by
        unfold bodyRaw len
        exact tinyStringBytesFrom_tinyByteAt_eq bs (i + 1)
          (j0 - 1 - (i + 1)) (by omega)
      have hbodyLen : bodyRaw.length = len := by
        unfold bodyRaw
        exact tinyStringBytesFrom_length _ _ _
      have hreads : Utf8Reads ((bs.drop (i + 1)).take len) cs := hreads_body
      have hcpMax : ∀ c ∈ cs, c ≤ 0x10FFFF := utf8Reads_cp_le_max hreads
      let ksPos : TinyKeyClientState :=
        { ks with st := { ks.st with
            cur := { ks.st.cur with i := j0 - 1 + 1 } } }
      have hz : j0 - 1 + 1 = j0 := by omega
      have hj0le : j0 ≤ ks.st.cur.n := by
        rw [hn]; omega
      have hinvPos : TinyKeyInvariant tinySingletons m0 ksPos := by
        let ksPos' : TinyKeyClientState :=
          { ks with st := { ks.st with cur := { ks.st.cur with i := j0 } } }
        have hEq : ksPos = ksPos' := by simp [ksPos, ksPos', hz]
        rw [hEq]
        exact tinyKeyInvariant_cursorPos hinv hj0le
      have hcontPos : TinyKeyCacheContent ksPos.kc ksPos.st.inv := by
        simpa [ksPos] using hcont
      have hstepVal : ∀ (isKey : Bool),
          tinyStringStep tinySingletons dictEnv shippedTinyValueOps isKey ks =
            (if !(cs.any (fun c => decide (0x80 ≤ c))) then
              tinyStringKeyedAsciiStep shippedTinyValueOps.newAscii isKey bodyRaw len ksPos
             else
              match shippedTinyValueOps.newUnicodeKnown ksPos bodyRaw len cs.length mf with
              | (.ok o, ks'') => (.ok o, ks'')
              | (.error f, ks'') => (.error (.fail f), ks'')) := by
        intro isKey
        unfold tinyStringStep tinyStringStepDef
        dsimp only
        rw [hbytes, hn, hi]
        simp only [hscan]
        dsimp only [ksPos, bodyRaw, len]
        simp only [hbytes, hn, hi]
        rfl
      by_cases hany : (cs.any (fun c => decide (0x80 ≤ c))) = true
      · -- Non-ASCII keys take the same `newUnicodeKnown` branch as values.
        have hstepEq : tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
            tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks := by
          rw [hstepVal true, hstepVal false]
          simp [hany]
        obtain ⟨o, ks', hrunV, hj', -, -, hden, hpost⟩ :=
          tinyValueFuel_string_branch 0 (m0 := m0) (ks := ks) (bs := bs)
            (i := i) (v := .string cs) (j := j) hinv hitems herr hn hbytes hi
            hbound hquote hstrOrig
        rcases hpost with ⟨hpostOK, hpresV, hcontV, hrootV⟩
        have hrunVF : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (0 + 1) ks =
            tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks :=
          tinyValueFuel_string_dispatch (fuel := 0) hguard hbyte
        rw [hrunVF] at hrunV
        refine ⟨o, ks', ?_, hj', hden,
          ⟨hpostOK, hpresV, hcontV, Or.inl hrootV⟩⟩
        rw [hstepEq]
        exact hrunV
      · have hanyF : (cs.any (fun c => decide (0x80 ≤ c))) = false := by
          cases hb : (cs.any (fun c => decide (0x80 ≤ c))) with
          | false => rfl
          | true => exact absurd hb hany
        have hall : ∀ c ∈ cs, c < 0x80 := by
          intro c hc
          have hf := (list_any_false_iff_nat _ cs).mp hanyF c hc
          have hnot : ¬ (0x80 ≤ c) := of_decide_eq_false hf
          omega
        have hascii : cs = ((bs.drop (i + 1)).take len).toList.map UInt8.toNat :=
          utf8Reads_ascii_eq hreads hall
        have hbodyMap : bodyRaw.map UInt8.toNat = cs := by
          rw [hbodyEq, ← hascii]
        have htakeLen : bodyRaw.take len = bodyRaw := by
          apply List.take_of_length_le
          omega
        have hasciiCps : tinyAsciiCodePoints bodyRaw len = cs := by
          unfold tinyAsciiCodePoints
          rw [htakeLen]
          exact hbodyMap
        have hokAscii : tinyAsciiCodePointsOkB bodyRaw len = true := by
          unfold tinyAsciiCodePointsOkB
          rw [Bool.and_eq_true_iff]
          constructor
          · rw [decide_eq_true_eq]
            unfold tinyAsciiCodePoints
            simp [htakeLen, hbodyLen]
          · rw [List.all_eq_true]
            intro b hb
            rw [decide_eq_true_eq]
            rw [htakeLen] at hb
            have hmem : b.toNat ∈ cs := by
              rw [← hbodyMap]
              exact List.mem_map.mpr ⟨b, hb, rfl⟩
            have := hall b.toNat hmem
            omega
        by_cases hlenMax : len ≤ keyCacheMaxLen
        · -- Cache-enabled ASCII key path.
          have hlenBody : len ≤ bodyRaw.length := by omega
          have hstepKey : tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
              tinyStringKeyedAsciiStep shippedTinyValueOps.newAscii true bodyRaw len ksPos := by
            rw [hstepVal true]
            simp [hanyF]
          have hstepOpen :
              tinyStringKeyedAsciiStep shippedTinyValueOps.newAscii true bodyRaw len ksPos =
                (match (tinyKeyLookupStep ksPos bodyRaw len).fst with
                 | some key => (.ok key,
                     tinyKeyRetainStep (tinyKeyLookupStep ksPos bodyRaw len).snd key)
                 | none =>
                     match shippedTinyValueOps.newAscii
                         (tinyKeyLookupStep ksPos bodyRaw len).snd bodyRaw len with
                     | (.error f, ks'') => (.error (.fail f), ks'')
                     | (.ok obj, ks'') =>
                         (.ok obj, tinyKeyStoreState ks'' bodyRaw len obj)) := by
            unfold tinyStringKeyedAsciiStep
            simp [hlenMax]
            rfl
          rw [hstepOpen] at hstepKey
          rcases hlookup : tinyKeyLookupStep ksPos bodyRaw len with ⟨hit, lk2⟩
          rw [hlookup] at hstepKey
          dsimp only at hstepKey
          have hlookContract := tinyKeyLookupStep_contract (S := tinySingletons)
            (m0 := m0) (ks := ksPos) hinvPos (bytes := bodyRaw) (len := len)
            hlenBody
          rcases hlookContract with ⟨hInvLk, hmsLk, hHitC, hMissC⟩
          have hInvLk2 : TinyKeyInvariant tinySingletons m0 lk2 := by
            simpa [hlookup] using hInvLk
          have hcontLk2 : TinyKeyCacheContent lk2.kc lk2.st.inv := by
            have h := tinyKeyLookupStep_content (S := tinySingletons) (m0 := m0)
              (ks := ksPos) (bytes := bodyRaw) (len := len) hinvPos hcontPos hlenBody
            simpa [hlookup] using h
          cases hit with
          | none =>
              have finish : lk2.st = ksPos.st → lk2.kc.ids = ks.kc.ids →
                  ∃ (o : ObjId) (ks' : TinyKeyClientState),
                    tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
                      (.ok o, ks') ∧
                    ks'.st.cur.i = j ∧
                    TinyValueDenotes tinySingletons ks'.st.inv o (.string cs) ∧
                    TinyKeyedStringPost tinySingletons m0 ks o ks' := by
                intro hlkSt hlkIds
                have heqStep := tinyKeyLookupStep_eq_of_none hlookup
                let st0 : PyStr :=
                  { kind := StrKind.ascii, codePoints := tinyAsciiCodePoints bodyRaw len }
                have hfr : freshObjId lk2.st.inv = freshObjId ks.st.inv := by
                  simp [hlkSt, ksPos]
                have hna_lk : shippedTinyValueOps.newAscii lk2 bodyRaw len =
                    (.ok (freshObjId ks.st.inv),
                     { lk2 with st := { lk2.st with
                         inv := lk2.st.inv.alloc (freshObjId ks.st.inv) (.str st0) } }) := by
                  unfold shippedTinyValueOps shippedTinyConstructorOps shippedNewAscii
                  dsimp only
                  rw [if_pos hokAscii]
                  simp [st0, hfr]
                let ksA : TinyKeyClientState :=
                  { lk2 with st := { lk2.st with
                      inv := lk2.st.inv.alloc (freshObjId ks.st.inv) (.str st0) } }
                have hna_lk' : shippedTinyValueOps.newAscii lk2 bodyRaw len =
                    (.ok (freshObjId ks.st.inv), ksA) := by
                  simpa [ksA] using hna_lk
                rw [hna_lk'] at hstepKey
                dsimp only at hstepKey
                let ksFin := tinyKeyStoreState ksA bodyRaw len (freshObjId ks.st.inv)
                have hrunKey : tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
                    (.ok (freshObjId ks.st.inv), ksFin) := by
                  simpa [ksFin] using hstepKey
                have hstepFst : (tinyStringStep tinySingletons dictEnv shippedTinyValueOps
                    true ks).1 = .ok (freshObjId ks.st.inv) := by
                  rw [hrunKey]
                have hfull := tinyStringStep_contract (S := tinySingletons) (E := dictEnv)
                  (ops := shippedTinyValueOps) shippedTinyValueOps_spec true m0
                have hpost := (hfull ks hinv hitems herr
                  (by rw [hi, hn]; exact hilt) (by rw [hn]; exact hbound)).1
                  (freshObjId ks.st.inv) hstepFst
                rw [hrunKey] at hpost
                have hInvFin := hpost.1
                have hmemFin := hpost.2.1
                have hdocFin := hpost.2.2.1
                have hcodesFin := hpost.2.2.2.2.2.1
                obtain ⟨hokA, restA⟩ := shippedTinyValueOps_spec.newAscii_ok
                  (m0 := m0) (ks := lk2) (ks' := ksA) (bytes := bodyRaw)
                  (len := len) (k := freshObjId ks.st.inv) hInvLk2 hna_lk'
                rcases hokA with ⟨hKF, hitemsA, hownedA⟩
                unfold TinyKeyFrame at hKF
                rcases hKF with ⟨hInvA, hmemA, hdocA, hcurA, hcodesA, hkcA⟩
                have hcontA : TinyKeyCacheContent ksA.kc ksA.st.inv := by
                  have hbase : TinyKeyCacheContent lk2.kc
                      (lk2.st.inv.alloc (freshObjId lk2.st.inv) (.str st0)) :=
                    TinyKeyCacheContent.heap_preserved (kc := lk2.kc) hcontLk2
                      (fun x c hc => alloc_fresh_heapPreserved lk2.st.inv (.str st0) x c hc)
                  simpa [ksA, hfr] using hbase
                have hcellA : CellIs ksA.st.inv (freshObjId ks.st.inv) (.str st0) := by
                  have hcellA0 : CellIs
                      (lk2.st.inv.alloc (freshObjId lk2.st.inv) (.str st0))
                      (freshObjId lk2.st.inv) (.str st0) := by
                    refine ⟨{ obj := .str st0, refcnt := 1, immortal := false }, ?_, rfl⟩
                    simpa using heap_lookup_fresh_alloc lk2.st.inv (.str st0)
                  simpa [ksA, hfr] using hcellA0
                have hfreshCached : freshObjId ks.st.inv ∉ ksA.kc.ids := by
                  have hkAk : ksA.kc = lk2.kc := rfl
                  rw [hkAk]
                  have hidsLk : lk2.kc.ids = ksPos.kc.ids := by
                    rw [hlkIds]
                  rw [hidsLk]
                  have hkEq : ksPos.kc = ks.kc := rfl
                  rw [hkEq]
                  intro hm
                  have hliveS := hinv.cache.live (freshObjId ks.st.inv) hm
                  unfold Heap.live at hliveS
                  rw [Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local]
                    at hliveS
                  cases hliveS
                have hksAinv : ksA.st.inv =
                    ks.st.inv.alloc (freshObjId ks.st.inv) (.str st0) := by
                  simp [ksA, hlkSt, ksPos]
                have hkcaIds : ksA.kc.ids = ks.kc.ids := by
                  simp [ksA, hlkIds, ksPos]
                have hlookFreshA : ksA.st.inv.heap.lookup (freshObjId ks.st.inv) =
                    some { obj := .str st0, refcnt := 1, immortal := false } := by
                  simpa [ksA, hfr] using heap_lookup_fresh_alloc lk2.st.inv (.str st0)
                have hliveFreshA : ksA.st.inv.heap.live (freshObjId ks.st.inv) = true := by
                  unfold Heap.live
                  rw [hlookFreshA]
                  rfl
                have herrFreshA : freshObjId ks.st.inv ∉ ksA.st.inv.errRefs := by
                  have herrA : ksA.st.inv.err = none := by
                    rw [show ksA.st.inv =
                      lk2.st.inv.alloc (freshObjId ks.st.inv) (.str st0) from rfl]
                    unfold Invocation.alloc
                    rw [hlkSt]
                    simpa [ksPos] using herr
                  unfold Invocation.errRefs
                  rw [herrA]
                  simp
                have hcellContent : ∃ ps : PyStr,
                    CellIs ksA.st.inv (freshObjId ks.st.inv) (.str ps) ∧
                    ps.codePoints = (bodyRaw.take len).map UInt8.toNat :=
                  ⟨st0, hcellA, by
                    rw [htakeLen]
                    exact hasciiCps.trans hbodyMap.symm⟩
                have hcurFin : ksFin.st.cur.i = j0 := by
                  simp [ksFin, tinyKeyStoreState, ksA, hlkSt, ksPos, hz]
                by_cases henA : ksA.kc.enabled = true
                · have hpresFin := TinyHeapPreserved.of_allocFreshAndKeyCacheStore
                    (S := tinySingletons) (m0 := m0) (ks := ks) (ksA := ksA)
                    (ks' := ksFin) hinv herr (obj := .str st0)
                    (by simp [PyObject.children]) hksAinv hkcaIds hInvA hcontA
                    hlenBody hlenMax henA hcellA rfl
                  have hcontFin : TinyKeyCacheContent ksFin.kc ksFin.st.inv := by
                    have h := keyCacheStore_content (S := tinySingletons)
                      (kc := ksA.kc) (inv := ksA.st.inv) (bytes := bodyRaw)
                      (len := len) (obj := freshObjId ks.st.inv)
                      hInvA.cache hcontA hlenBody hfreshCached
                      (fun _ _ => hliveFreshA) (fun _ _ => herrFreshA) hcellContent
                    simpa [ksFin, tinyKeyStoreState] using h
                  have hcellFin : CellIs ksFin.st.inv (freshObjId ks.st.inv) (.str st0) := by
                    simpa [ksFin, tinyKeyStoreState] using
                      keyCacheStore_cellIs (kc := ksA.kc) (inv := ksA.st.inv)
                        (bytes := bodyRaw) (len := len)
                        (obj := freshObjId ks.st.inv) (ps := st0) hcellA
                  have hdenFin : TinyValueDenotes tinySingletons ksFin.st.inv
                      (freshObjId ks.st.inv) (.string cs) := by
                    unfold TinyValueDenotes
                    exact ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
                      (st := tinyInvState ksFin.st.inv)
                      (o := freshObjId ks.st.inv) (ps := st0) (cs := cs)
                      hcellFin hasciiCps
                  refine ⟨freshObjId ks.st.inv, ksFin, hrunKey, ?_, hdenFin,
                    ⟨hpost, hpresFin, (fun _ => hcontFin),
                      Or.inl (Or.inl (Heap.lookup_eq_none_of_not_mem_objects
                        tinyFreshObjId_notMemObjects_local))⟩⟩
                  rw [hcurFin]
                  exact hj
                · have henAfalse : ksA.kc.enabled = false := by
                    cases h : ksA.kc.enabled with
                    | true => exact absurd h henA
                    | false => rfl
                  have hksFinEq : ksFin = ksA := by
                    simp [ksFin, tinyKeyStoreState, keyCacheStore, henAfalse]
                  have hksFinInv : ksFin.st.inv =
                      ks.st.inv.alloc (freshObjId ks.st.inv) (.str st0) := by
                    rw [hksFinEq]
                    exact hksAinv
                  have hidsFin : ksFin.kc.ids = ks.kc.ids := by
                    rw [hksFinEq]
                    exact hkcaIds
                  have hpresFin : TinyHeapPreserved ks ksFin :=
                    TinyHeapPreserved.of_alloc_fresh_ids (ks := ks) (ks' := ksFin)
                      (.str st0) (by simp [PyObject.children]) hksFinInv hidsFin
                  have hcontFin : TinyKeyCacheContent ksFin.kc ksFin.st.inv := by
                    rw [hksFinEq]
                    exact hcontA
                  have hcellFin : CellIs ksFin.st.inv (freshObjId ks.st.inv) (.str st0) := by
                    rw [hksFinEq]
                    exact hcellA
                  have hdenFin : TinyValueDenotes tinySingletons ksFin.st.inv
                      (freshObjId ks.st.inv) (.string cs) := by
                    unfold TinyValueDenotes
                    exact ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
                      (st := tinyInvState ksFin.st.inv)
                      (o := freshObjId ks.st.inv) (ps := st0) (cs := cs)
                      hcellFin hasciiCps
                  refine ⟨freshObjId ks.st.inv, ksFin, hrunKey, ?_, hdenFin,
                    ⟨hpost, hpresFin, (fun _ => hcontFin),
                      Or.inl (Or.inl (Heap.lookup_eq_none_of_not_mem_objects
                        tinyFreshObjId_notMemObjects_local))⟩⟩
                  rw [hcurFin]
                  exact hj
              have hmiss := hMissC (by rw [hlookup])
              simp only [hlookup] at hmiss
              rcases hmiss with ⟨hgateCase, hsame⟩ | ⟨hrecEq, hst, -, hids, -⟩
              · rcases hgateCase with hfalse | hgt
                · have hsame' : lk2 = ksPos := by simpa [hlookup] using hsame
                  exact finish (by rw [hsame']) (by rw [hsame'])
                · omega
              · exact finish hst (by rw [hids])
          | some key =>
              -- Cache hit: retain the cached string key.
              obtain ⟨hkeyIds, hlkSt0, hlkIds0, hmiss0, henEq⟩ :=
                hHitC key (by rw [hlookup])
              have hlkSt : lk2.st = ksPos.st := by
                simpa [hlookup] using hlkSt0
              have hlkIds : lk2.kc.ids = ksPos.kc.ids := by
                simpa [hlookup] using hlkIds0
              have hklHit : (keyCacheLookup ksPos.kc bodyRaw len).1 = some key :=
                tinyKeyLookupStep_hit_lookup hlookup
              obtain ⟨ps, hcellKey, hcpKey⟩ :=
                keyCacheLookup_content (S := tinySingletons) hinvPos.cache hcontPos
                  hlenBody hklHit
              have hcpKey' : ps.codePoints = cs := by
                rw [hcpKey, htakeLen]
                exact hbodyMap
              let ksRet := tinyKeyRetainStep lk2 key
              have hrunKey : tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
                  (.ok key, ksRet) := by
                simpa [ksRet] using hstepKey
              have hstepFst : (tinyStringStep tinySingletons dictEnv shippedTinyValueOps
                  true ks).1 = .ok key := by
                rw [hrunKey]
              have hfull := tinyStringStep_contract (S := tinySingletons) (E := dictEnv)
                (ops := shippedTinyValueOps) shippedTinyValueOps_spec true m0
              have hpost := (hfull ks hinv hitems herr
                (by rw [hi, hn]; exact hilt) (by rw [hn]; exact hbound)).1 key hstepFst
              rw [hrunKey] at hpost
              have hkeyIdsLk : key ∈ lk2.kc.ids := by
                rw [hlkIds]
                exact hkeyIds
              have hcontLk : TinyKeyCacheContent lk2.kc lk2.st.inv := hcontLk2
              have hpresRet : TinyHeapPreserved ks ksRet := by
                have hinvEq : ksRet.st.inv = ks.st.inv.retainCachedModel key := by
                  simp [ksRet, tinyKeyRetainStep, hlkSt, ksPos]
                have hidsEq : ksRet.kc.ids = ks.kc.ids := by
                  simp [ksRet, tinyKeyRetainStep, hlkIds, ksPos]
                exact TinyHeapPreserved.of_retain_ids hinvEq hidsEq
              have hcellRet : CellIs ksRet.st.inv key (.str ps) := by
                obtain ⟨ck, hl, hobj⟩ := hcellKey
                obtain ⟨ck', hl', hobj'⟩ :=
                  retainCachedModel_heapPreserved ksPos.st.inv key key ck hl
                refine ⟨ck', ?_, ?_⟩
                · simpa [ksRet, tinyKeyRetainStep, hlkSt, ksPos] using hl'
                · rw [hobj']
                  exact hobj
              have hdenRet : TinyValueDenotes tinySingletons ksRet.st.inv key (.string cs) := by
                unfold TinyValueDenotes
                exact ParserValueDenotes.string (S := tinySingletons) (m := Mem.empty)
                  (st := tinyInvState ksRet.st.inv) (o := key) (ps := ps) (cs := cs)
                  hcellRet hcpKey'
              have hcontRet : TinyKeyCacheContent ksRet.kc ksRet.st.inv := by
                simpa [ksRet, tinyKeyRetainStep] using
                  TinyKeyCacheContent.heap_preserved (kc := lk2.kc) hcontLk
                    (fun x c hc => retainCachedModel_heapPreserved lk2.st.inv key x c hc)
              have hcurRet : ksRet.st.cur.i = j0 := by
                simp [ksRet, tinyKeyRetainStep, hlkSt, ksPos, hz]
              have hcurJ : j0 = j := hj
              refine ⟨key, ksRet, hrunKey, ?_, hdenRet, ⟨hpost, hpresRet, ?_, ?_⟩⟩
              · rw [hcurRet, hcurJ]
              · intro _
                exact hcontRet
              · exact Or.inr (by simpa [ksPos] using hkeyIds)
        · have hstepEq : tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks =
              tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks := by
            rw [hstepVal true, hstepVal false]
            simp only [hanyF, Bool.not_false, ↓reduceIte]
            unfold tinyStringKeyedAsciiStep
            simp [hlenMax]
          obtain ⟨o, ks', hrunV, hj', -, -, hden, hpost⟩ :=
            tinyValueFuel_string_branch 0 (m0 := m0) (ks := ks) (bs := bs)
              (i := i) (v := .string cs) (j := j) hinv hitems herr hn hbytes hi
              hbound hquote hstrOrig
          rcases hpost with ⟨hpostOK, hpresV, hcontV, hrootV⟩
          have hrunVF : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (0 + 1) ks =
              tinyStringStep tinySingletons dictEnv shippedTinyValueOps false ks :=
            tinyValueFuel_string_dispatch (fuel := 0) hguard hbyte
          rw [hrunVF] at hrunV
          refine ⟨o, ks', ?_, hj', hden,
            ⟨hpostOK, hpresV, hcontV, Or.inl hrootV⟩⟩
          rw [hstepEq]
          exact hrunV

/-- Concrete source witness for the discharged ASCII string branch: the
shipped `Tiny.value` on `"a"` returns the constructed string cell at cursor 3
with its `.string [0x61]` denotation. -/
theorem witness_tinyValueFuel_string_ascii :
    let bytes : List UInt8 := [0x22, 0x61, 0x22]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 3 ∧ ks'.st.cur.n = 3 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string [0x61]) := by
  dsimp only
  let bytes : List UInt8 := [0x22, 0x61, 0x22]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 3 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 3 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hquote : b[0]? = some 0x22 := by decide +kernel
  have hstr : tinyString b 0 = some (.string [0x61], 3) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -, -⟩ :=
    tinyValueFuel_string_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .string [0x61]) (j := 3)
      hkey hitems herr hksn hbytes hksi hbound hquote hstr
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete source witness for the discharged Unicode string branch: the
shipped `Tiny.value` on `"é"` selects the compact Unicode path and returns its
`.string [0xE9]` denotation at cursor 4. -/
theorem witness_tinyValueFuel_string_unicode :
    let bytes : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 4 ∧ ks'.st.cur.n = 4 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string [0xE9]) := by
  dsimp only
  let bytes : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 4 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 4 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hquote : b[0]? = some 0x22 := by decide +kernel
  have hstr : tinyString b 0 = some (.string [0xE9], 4) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -, -⟩ :=
    tinyValueFuel_string_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .string [0xE9]) (j := 4)
      hkey hitems herr hksn hbytes hksi hbound hquote hstr
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete keyed-string witness: the keyed `Tiny.string(true)` body on the
ASCII key `"a"` from an empty cache returns a fresh string key and stores it,
preserving cache content. -/
theorem witness_tinyStringStep_keyed_ascii :
    let bytes : List UInt8 := [0x22, 0x61, 0x22]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks = (.ok o, ks') ∧
      ks'.st.cur.i = 3 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string [0x61]) ∧
      TinyKeyCacheContent ks'.kc ks'.st.inv := by
  dsimp only
  let bytes : List UInt8 := [0x22, 0x61, 0x22]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 3 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hcont : TinyKeyCacheContent ks.kc ks.st.inv :=
    tinyFullStart_content (S := tinySingletons) (inv0 := tinyInitialInvocation)
      (m := a.2) (doc := a.1) (n := bytes.length)
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 3 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hquote : b[0]? = some 0x22 := by decide +kernel
  have hstr : tinyString b 0 = some (.string [0x61], 3) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hden, hpost⟩ :=
    tinyStringStep_keyed_branch (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (cs := [0x61]) (j := 3)
      hkey hitems herr hksn hbytes hksi hbound hcont hquote hstr
  exact ⟨o, ks', hrun, hci, hden, hpost.2.2.1 hcont⟩

/-- Concrete keyed-string witness: a non-ASCII key follows the Unicode
constructor path and returns its `.string [0xE9]` denotation at cursor 4. -/
theorem witness_tinyStringStep_keyed_unicode :
    let bytes : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyStringStep tinySingletons dictEnv shippedTinyValueOps true ks = (.ok o, ks') ∧
      ks'.st.cur.i = 4 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.string [0xE9]) ∧
      TinyKeyCacheContent ks'.kc ks'.st.inv := by
  dsimp only
  let bytes : List UInt8 := [0x22, 0xC3, 0xA9, 0x22]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 4 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hcont : TinyKeyCacheContent ks.kc ks.st.inv :=
    tinyFullStart_content (S := tinySingletons) (inv0 := tinyInitialInvocation)
      (m := a.2) (doc := a.1) (n := bytes.length)
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 4 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]
    simp [tinyBoundBytes_eq]
  have hquote : b[0]? = some 0x22 := by decide +kernel
  have hstr : tinyString b 0 = some (.string [0xE9], 4) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hden, hpost⟩ :=
    tinyStringStep_keyed_branch (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (cs := [0xE9]) (j := 4)
      hkey hitems herr hksn hbytes hksi hbound hcont hquote hstr
  exact ⟨o, ks', hrun, hci, hden, hpost.2.2.1 hcont⟩

#print axioms tinyStringStep_keyed_branch
#print axioms TinyHeapPreserved.of_keyCacheStore
#print axioms TinyHeapPreserved.of_allocFreshAndKeyCacheStore
#print axioms witness_tinyStringStep_keyed_ascii
#print axioms witness_tinyStringStep_keyed_unicode
#print axioms shippedTinyValueOps_spec
#print axioms tinyValueFuel_literal_branch
#print axioms tinyValueFuel_string_branch
#print axioms witness_tinyValueFuel_string_ascii
#print axioms witness_tinyValueFuel_string_unicode
#print axioms TinyValueFuelValueSpec_of_branches
#print axioms witness_tinyValueFuel_literal_true
#print axioms tinyValueFuel_array_empty_branch
#print axioms tinyValueFuel_object_empty_branch
#print axioms witness_tinyValueFuel_empty_array
#print axioms witness_tinyValueFuel_empty_object
#print axioms Zjson.ParserProof.FusedRefinement.tinyNumberDigitLoop_scanMantGo
#print axioms Zjson.ParserProof.FusedRefinement.tinyNumberDigitLoop_scanFracGo
#print axioms Zjson.ParserProof.FusedRefinement.tinyNumberExpLoop_scanExpGo
#print axioms Zjson.ParserProof.FusedRefinement.scanMantGo_eq_takeWhile
#print axioms Zjson.ParserProof.FusedRefinement.scanFracGo_eq_takeWhile
#print axioms Zjson.ParserProof.FusedRefinement.scanExpGo_big_mono
#print axioms Zjson.ParserProof.FusedRefinement.decimalDigitsValueAux_eq_foldl
#print axioms Zjson.ParserProof.FusedRefinement.decimalDigitsValue_eq_foldl

/-! ## Number branch: decimal conversion and scan helpers -/

set_option maxHeartbeats 4000000

private theorem decimalDigitsValueAux_eq_foldl' (acc : Nat) (ds : List UInt8) :
    decimalDigitsValueAux acc ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons b rest ih =>
      change decimalDigitsValueAux (acc * 10 + (b.toNat - 0x30)) rest =
        rest.foldl (fun a c => a * 10 + (c.toNat - 0x30))
          (acc * 10 + (b.toNat - 0x30))
      exact ih (acc * 10 + (b.toNat - 0x30))

private theorem decimalDigitsValue_eq_foldl' (ds : List UInt8) :
    decimalDigitsValue ds =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 :=
  decimalDigitsValueAux_eq_foldl' 0 ds

private theorem decimalDigitsValue_nil : decimalDigitsValue ([] : List UInt8) = 0 := rfl

private theorem digit_bounds_nat {b : UInt8} (h : 0x30 ≤ b ∧ b ≤ 0x39) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  have h1 : (48 : Nat) ≤ b.toNat := UInt8.le_iff_toNat_le.mp h.1
  have h2 : b.toNat ≤ (57 : Nat) := UInt8.le_iff_toNat_le.mp h.2
  exact ⟨h1, h2⟩

private theorem digit_ne_zero {b : UInt8} (hb : 0x30 ≤ b ∧ b ≤ 0x39) : b ≠ 0 := by
  intro h
  have hb' := digit_bounds_nat hb
  rw [h] at hb'
  simp at hb'

private theorem digit_ne_2D {b : UInt8} (hb : 0x30 ≤ b ∧ b ≤ 0x39) : b ≠ 0x2D := by
  intro h
  have hb' := digit_bounds_nat hb
  rw [h] at hb'
  simp at hb'

private theorem digit_ne_2B {b : UInt8} (hb : 0x30 ≤ b ∧ b ≤ 0x39) : b ≠ 0x2B := by
  intro h
  have hb' := digit_bounds_nat hb
  rw [h] at hb'
  simp at hb'

private theorem takeWhile_true_of_all {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : p a = true := h a (by simp)
      have ht : ∀ b ∈ t, p b = true := by
        intro b hb; exact h b (by simp [hb])
      simp [ha, ih ht]

private theorem takeWhile_isDigit_bounds (l : List UInt8) :
    ∀ b ∈ l.takeWhile isDigit, 0x30 ≤ b ∧ b ≤ 0x39 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      by_cases ha : isDigit a = true
      · have hb := ha
        unfold isDigit at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        simp only [List.takeWhile_cons, ha, ↓reduceIte]
        intro b hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hb
        · exact ih b hmem
      · have haf : isDigit a = false := by
          cases hp : isDigit a with
          | false => rfl
          | true => exact absurd hp ha
        simp [List.takeWhile_cons, haf]

private theorem foldl_stepMant_overflow_true (ds : List UInt8) (st : NumState)
    (h : st.overflow = true) :
    (ds.foldl (fun s b => stepMant s (b.toNat - 0x30)) st).overflow = true := by
  induction ds generalizing st with
  | nil => exact h
  | cons b rest ih =>
      rw [List.foldl_cons]
      apply ih
      unfold stepMant
      by_cases h19 : st.nd < 19
      · simp [h19, h]
      · simp only [h19, ↓reduceIte, h]

private theorem stepMant_mant_of_overflow_false (st : NumState) (dg : Nat)
    (hov : (stepMant st dg).overflow = false) :
    (stepMant st dg).mant = st.mant * 10 + dg := by
  unfold stepMant at hov ⊢
  by_cases h19 : st.nd < 19
  · rw [if_pos h19]
  · rw [if_neg h19] at hov ⊢
    by_cases ho : st.overflow = true
    · rw [if_pos ho] at hov ⊢
      rw [ho] at hov
      cases hov
    · rw [if_neg ho] at hov ⊢
      by_cases hb : st.mant > (18446744073709551615 - dg) / 10
      · rw [if_pos hb] at hov ⊢
        cases hov
      · rw [if_neg hb] at hov ⊢

private theorem foldl_stepMant_mant_eq (ds : List UInt8) (st : NumState)
    (h : (ds.foldl (fun s b => stepMant s (b.toNat - 0x30)) st).overflow = false) :
    (ds.foldl (fun s b => stepMant s (b.toNat - 0x30)) st).mant =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) st.mant := by
  induction ds generalizing st with
  | nil => rfl
  | cons b rest ih =>
      rw [List.foldl_cons] at h
      rw [List.foldl_cons, List.foldl_cons]
      let st1 := stepMant st (b.toNat - 0x30)
      have hst1 : st1.overflow = false := by
        cases hov : st1.overflow with
        | false => rfl
        | true =>
            have := foldl_stepMant_overflow_true rest st1 hov
            rw [h] at this
            cases this
      have hrec := ih st1 h
      rw [hrec]
      rw [stepMant_mant_of_overflow_false st (b.toNat - 0x30) (by simpa [st1] using hst1)]

private theorem stepFrac_mant_eq (st : NumState) (dg : Nat) :
    (stepFrac st dg).mant = (stepMant st dg).mant := rfl

private theorem stepFrac_overflow_eq (st : NumState) (dg : Nat) :
    (stepFrac st dg).overflow = (stepMant st dg).overflow := rfl

private theorem foldl_stepFrac_overflow_true (ds : List UInt8) (st : NumState)
    (h : st.overflow = true) :
    (ds.foldl (fun s b => stepFrac s (b.toNat - 0x30)) st).overflow = true := by
  induction ds generalizing st with
  | nil => exact h
  | cons b rest ih =>
      rw [List.foldl_cons]
      apply ih
      change (stepMant st (b.toNat - 0x30)).overflow = true
      exact foldl_stepMant_overflow_true [b] st h

private theorem foldl_stepFrac_mant_eq (ds : List UInt8) (st : NumState)
    (h : (ds.foldl (fun s b => stepFrac s (b.toNat - 0x30)) st).overflow = false) :
    (ds.foldl (fun s b => stepFrac s (b.toNat - 0x30)) st).mant =
      ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) st.mant := by
  induction ds generalizing st with
  | nil => rfl
  | cons b rest ih =>
      rw [List.foldl_cons] at h
      rw [List.foldl_cons, List.foldl_cons]
      let st1 := stepFrac st (b.toNat - 0x30)
      have hst1 : st1.overflow = false := by
        cases hov : st1.overflow with
        | false => rfl
        | true =>
            have := foldl_stepFrac_overflow_true rest st1 hov
            rw [h] at this
            cases this
      have hrec := ih st1 h
      rw [hrec]
      rw [stepFrac_mant_eq]
      have hov : (stepMant st (b.toNat - 0x30)).overflow = false := by
        simpa [st1, stepFrac_overflow_eq] using hst1
      rw [stepMant_mant_of_overflow_false st (b.toNat - 0x30) hov]

private theorem stepMant_nd (st : NumState) (dg : Nat) :
    (stepMant st dg).nd = st.nd + 1 := by
  unfold stepMant
  by_cases h19 : st.nd < 19
  · rw [if_pos h19]
  · rw [if_neg h19]
    by_cases ho : st.overflow = true
    · rw [if_pos ho]
    · rw [if_neg ho]
      by_cases hb : st.mant > (18446744073709551615 - dg) / 10
      · rw [if_pos hb]
      · rw [if_neg hb]

private theorem stepMant_frac (st : NumState) (dg : Nat) :
    (stepMant st dg).frac = st.frac := by
  unfold stepMant
  by_cases h19 : st.nd < 19
  · rw [if_pos h19]
  · rw [if_neg h19]
    by_cases ho : st.overflow = true
    · rw [if_pos ho]
    · rw [if_neg ho]
      by_cases hb : st.mant > (18446744073709551615 - dg) / 10
      · rw [if_pos hb]
      · rw [if_neg hb]

private theorem fold_stepMant_nd (ds : List UInt8) (st : NumState) :
    (ds.foldl (fun s b => stepMant s (b.toNat - 0x30)) st).nd =
      st.nd + ds.length := by
  induction ds generalizing st with
  | nil => simp
  | cons b rest ih =>
      rw [List.foldl_cons, ih, List.length_cons, stepMant_nd]
      omega

private theorem fold_stepMant_frac (ds : List UInt8) (st : NumState) :
    (ds.foldl (fun s b => stepMant s (b.toNat - 0x30)) st).frac = st.frac := by
  induction ds generalizing st with
  | nil => rfl
  | cons b rest ih =>
      rw [List.foldl_cons, ih, stepMant_frac]

private theorem stepFrac_nd (st : NumState) (dg : Nat) :
    (stepFrac st dg).nd = st.nd + 1 := stepMant_nd st dg

private theorem stepFrac_frac (st : NumState) (dg : Nat) :
    (stepFrac st dg).frac = st.frac + 1 := rfl

private theorem fold_stepFrac_nd (ds : List UInt8) (st : NumState) :
    (ds.foldl (fun s b => stepFrac s (b.toNat - 0x30)) st).nd =
      st.nd + ds.length := by
  induction ds generalizing st with
  | nil => simp
  | cons b rest ih =>
      rw [List.foldl_cons, ih, List.length_cons, stepFrac_nd]
      omega

private theorem fold_stepFrac_frac (ds : List UInt8) (st : NumState) :
    (ds.foldl (fun s b => stepFrac s (b.toNat - 0x30)) st).frac =
      st.frac + ds.length := by
  induction ds generalizing st with
  | nil => simp
  | cons b rest ih =>
      rw [List.foldl_cons, ih, List.length_cons, stepFrac_frac]
      omega

private theorem scanMantGo_eq_takeWhile' (rest : List UInt8) (i : Nat) (st : NumState) :
    scanMantGo i st rest =
      ((rest.takeWhile isDigit).foldl
        (fun st b => stepMant st (b.toNat - 0x30)) st,
       i + (rest.takeWhile isDigit).length) := by
  induction rest generalizing i st with
  | nil => simp [scanMantGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanMantGo, hd, List.takeWhile_cons, ↓reduceIte, List.length_cons]
        rw [ih (i + 1) (stepMant st (b.toNat - 0x30))]
        ac_rfl
      · have hd' : isDigit b = false := by cases h : isDigit b <;> simp_all
        simp [scanMantGo, hd', List.takeWhile_cons, hd']

private theorem scanFracGo_eq_takeWhile' (rest : List UInt8) (i : Nat) (st : NumState) :
    scanFracGo i st rest =
      ((rest.takeWhile isDigit).foldl
        (fun st b => stepFrac st (b.toNat - 0x30)) st,
       i + (rest.takeWhile isDigit).length) := by
  induction rest generalizing i st with
  | nil => simp [scanFracGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanFracGo, hd, List.takeWhile_cons, ↓reduceIte, List.length_cons]
        rw [ih (i + 1) (stepFrac st (b.toNat - 0x30))]
        ac_rfl
      · have hd' : isDigit b = false := by cases h : isDigit b <;> simp_all
        simp [scanFracGo, hd', List.takeWhile_cons, hd']

private theorem scanExpGo_big_true' (rest : List UInt8) (i e : Nat) :
    (scanExpGo i e true rest).2.1 = true := by
  induction rest generalizing i e with
  | nil => rfl
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · simp only [scanExpGo]
        rw [if_pos hd]
        exact ih (i + 1) e
      · have hdn : ¬ (isDigit b = true) := hd
        simp only [scanExpGo]
        rw [if_neg hdn]

private theorem scanMantGo_props (rest : List UInt8) (i : Nat) (st : NumState) :
    let ds := rest.takeWhile isDigit
    let r := scanMantGo i st rest
    r.2 = i + ds.length ∧
    (∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) ∧
    (r.1.overflow = false →
      r.1.mant = ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) st.mant ∧
      r.1.nd = st.nd + ds.length ∧ r.1.frac = st.frac) := by
  dsimp only
  rw [scanMantGo_eq_takeWhile']
  refine ⟨rfl, takeWhile_isDigit_bounds rest, ?_⟩
  intro hov
  refine ⟨foldl_stepMant_mant_eq _ _ hov, fold_stepMant_nd _ _, fold_stepMant_frac _ _⟩

private theorem scanFracGo_props (rest : List UInt8) (i : Nat) (st : NumState) :
    let ds := rest.takeWhile isDigit
    let r := scanFracGo i st rest
    r.2 = i + ds.length ∧
    (∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) ∧
    (r.1.overflow = false →
      r.1.mant = ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) st.mant ∧
      r.1.nd = st.nd + ds.length ∧ r.1.frac = st.frac + ds.length) := by
  dsimp only
  rw [scanFracGo_eq_takeWhile']
  refine ⟨rfl, takeWhile_isDigit_bounds rest, ?_⟩
  intro hov
  refine ⟨foldl_stepFrac_mant_eq _ _ hov, fold_stepFrac_nd _ _, fold_stepFrac_frac _ _⟩

private theorem scanExpGo_cursor (rest : List UInt8) (i e : Nat) (big : Bool) :
    (scanExpGo i e big rest).2.2 = i + (rest.takeWhile isDigit).length := by
  induction rest generalizing i e big with
  | nil => simp [scanExpGo]
  | cons b t ih =>
      by_cases hd : isDigit b = true
      · rw [List.takeWhile_cons, if_pos hd, List.length_cons]
        unfold scanExpGo
        rw [if_pos hd]
        dsimp only
        cases big with
        | true =>
            change (scanExpGo (i + 1) e true t).2.2 =
              i + ((t.takeWhile isDigit).length + 1)
            rw [ih (i + 1) e true]
            omega
        | false =>
            change (if e < 100000 then
                scanExpGo (i + 1) (e * 10 + (b.toNat - 0x30)) false t
              else scanExpGo (i + 1) e true t).2.2 =
              i + ((t.takeWhile isDigit).length + 1)
            by_cases he : e < 100000
            · rw [if_pos he, ih (i + 1) (e * 10 + (b.toNat - 0x30)) false]
              omega
            · rw [if_neg he, ih (i + 1) e true]
              omega
      · have hdf : isDigit b = false := by
          cases h : isDigit b with
          | false => rfl
          | true => exact absurd h hd
        rw [List.takeWhile_cons, if_neg (by simp [hdf]), List.length_nil, Nat.add_zero]
        unfold scanExpGo
        rw [if_neg hd]

private theorem scanExpGo_value_false (rest : List UInt8) (i e : Nat) :
    (scanExpGo i e false rest).2.1 = false →
    (scanExpGo i e false rest).1 =
      (rest.takeWhile isDigit).foldl
        (fun a b => a * 10 + (b.toNat - 0x30)) e := by
  induction rest generalizing i e with
  | nil =>
      simp [scanExpGo]
  | cons b t ih =>
      intro h
      by_cases hd : isDigit b = true
      · unfold scanExpGo at h ⊢
        rw [if_pos hd] at h ⊢
        dsimp only at h ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases he : e < 100000
        · simp only [he, ↓reduceIte] at h ⊢
          have h' := ih (i + 1) (e * 10 + (b.toNat - 0x30)) h
          rw [List.takeWhile_cons, if_pos hd, List.foldl_cons]
          exact h'
        · simp only [he, ↓reduceIte] at h ⊢
          have htrue := scanExpGo_big_true' t (i + 1) e
          rw [htrue] at h
          cases h
      · have hdf : isDigit b = false := by
          cases h : isDigit b with
          | false => rfl
          | true => exact absurd h hd
        simp [scanExpGo, List.takeWhile_cons, hdf]

private theorem scanExpGo_bounds (rest : List UInt8) :
    ∀ b ∈ rest.takeWhile isDigit, 0x30 ≤ b ∧ b ≤ 0x39 :=
  takeWhile_isDigit_bounds rest

private theorem digitFold_append (a b : List UInt8) (x : Nat) :
    (a ++ b).foldl (fun acc c => acc * 10 + (c.toNat - 0x30)) x =
      b.foldl (fun acc c => acc * 10 + (c.toNat - 0x30))
        (a.foldl (fun acc c => acc * 10 + (c.toNat - 0x30)) x) := by
  exact List.foldl_append

private theorem digitFold_shift (ds : List UInt8) (x : Nat) :
    ds.foldl (fun acc c => acc * 10 + (c.toNat - 0x30)) x =
      ds.foldl (fun acc c => acc * 10 + (c.toNat - 0x30)) 0 +
        x * 10 ^ ds.length := by
  induction ds generalizing x with
  | nil => simp
  | cons b rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      rw [ih (x * 10 + (b.toNat - 0x30))]
      rw [show (0 * 10 + (b.toNat - 0x30)) = (b.toNat - 0x30) by simp]
      rw [ih (b.toNat - 0x30)]
      simp only [List.length_cons, Nat.pow_succ]
      rw [Nat.add_mul]
      rw [show (x * 10) * 10 ^ rest.length = x * (10 ^ rest.length * 10) by
        rw [Nat.mul_assoc, Nat.mul_comm 10 (10 ^ rest.length)]]
      ac_rfl

private theorem digitFold_lt_pow10 (ds : List UInt8) (x k : Nat)
    (hx : x < 10 ^ k) (hdig : ∀ b ∈ ds, b.toNat - 0x30 < 10) :
    ds.foldl (fun acc c => acc * 10 + (c.toNat - 0x30)) x < 10 ^ (k + ds.length) := by
  induction ds generalizing x k with
  | nil => simpa using hx
  | cons b rest ih =>
      rw [List.foldl_cons]
      have hb := hdig b (by simp)
      have hx' : x * 10 + (b.toNat - 0x30) < 10 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        have : x * 10 < 10 ^ k * 10 := Nat.mul_lt_mul_of_pos_right hx (by decide)
        omega
      have h := ih (x * 10 + (b.toNat - 0x30)) (k + 1) hx'
        (by intro c hc; exact hdig c (by simp [hc]))
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem decimalDigitsValue_lt_pow10 (ds : List UInt8)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) :
    decimalDigitsValue ds < 10 ^ ds.length := by
  rw [decimalDigitsValue_eq_foldl']
  have h := digitFold_lt_pow10 ds 0 0 (by decide)
    (by intro b hb; have hb' := digit_bounds_nat (hdig b hb); omega)
  simpa using h

private theorem decimalDigitsValue_append_shift (a b : List UInt8) :
    decimalDigitsValue (a ++ b) =
      decimalDigitsValue a * 10 ^ b.length + decimalDigitsValue b := by
  rw [decimalDigitsValue_eq_foldl', decimalDigitsValue_eq_foldl',
    decimalDigitsValue_eq_foldl', digitFold_append]
  rw [digitFold_shift b (List.foldl (fun a b => a * 10 + (b.toNat - 0x30)) 0 a)]
  simp [Nat.add_comm]

private theorem takeDigitsAux_append_digits (ds rest : List UInt8) (acc cnt : Nat)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39)
    (hnd : rest = [] ∨ ∃ b r, rest = b :: r ∧ ¬ (0x30 ≤ b ∧ b ≤ 0x39)) :
    takeDigitsAux acc cnt (ds ++ rest) =
      (decimalDigitsValueAux acc ds, cnt + ds.length, rest) := by
  revert rest acc cnt
  induction ds with
  | nil =>
      intro rest acc cnt hnd
      rcases hnd with rfl | ⟨b, r, rfl, hb⟩
      · rfl
      · have hnot : ¬ (0x30 ≤ b ∧ b ≤ 0x39) := hb
        rw [List.nil_append]
        dsimp only [takeDigitsAux, decimalDigitsValueAux]
        rw [if_neg hnot]
        simp
  | cons b t ih =>
      intro rest acc cnt hnd
      have hb := hdig b (by simp)
      have hdt : ∀ c ∈ t, 0x30 ≤ c ∧ c ≤ 0x39 := by
        intro c hc; exact hdig c (by simp [hc])
      change takeDigitsAux acc cnt (b :: (t ++ rest)) =
        (decimalDigitsValueAux acc (b :: t), cnt + (b :: t).length, rest)
      dsimp only [takeDigitsAux]
      rw [if_pos hb]
      rw [ih hdt rest (acc * 10 + (b.toNat - 0x30)) (cnt + 1) hnd]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp only [List.length_cons]
      omega

private theorem takeDigits_append_digits (ds rest : List UInt8)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39)
    (hnd : rest = [] ∨ ∃ b r, rest = b :: r ∧ ¬ (0x30 ≤ b ∧ b ≤ 0x39)) :
    takeDigits (ds ++ rest) = (decimalDigitsValue ds, ds.length, rest) := by
  simpa [takeDigits, decimalDigitsValue] using
    takeDigitsAux_append_digits ds rest 0 0 hdig hnd

private theorem cStringBytes_append_zero (l : List UInt8)
    (h : ∀ b ∈ l, b ≠ 0) : cStringBytes (l ++ [0]) = l := by
  unfold cStringBytes
  rw [List.takeWhile_append]
  have htake : l.takeWhile (fun b => b != 0) = l :=
    takeWhile_true_of_all _ l (by
      intro b hb
      have hb0 : b ≠ 0 := h b hb
      simp [hb0])
  have hlen : (l.takeWhile (fun b => b != 0)).length = l.length := by rw [htake]
  rw [htake, if_pos (by simp), List.takeWhile_cons]
  simp

private def tinyExpSignBytes (esign : Option UInt8) : List UInt8 :=
  match esign with
  | none => []
  | some b => if b = 0x2D then [0x2D] else if b = 0x2B then [0x2B] else []

private def tinyExpSignValue (esign : Option UInt8) (v : Nat) : Int :=
  match esign with
  | none => Int.ofNat v
  | some b => if b = 0x2D then -Int.ofNat v else Int.ofNat v

private theorem parseDecimalExponent_digits (esign : Option UInt8) (ds : List UInt8)
    (hne : ds ≠ [])
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) :
    parseDecimalExponent (tinyExpSignBytes esign ++ ds) =
      some (tinyExpSignValue esign (decimalDigitsValue ds)) := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons b rest =>
      have hb := hdig b (by simp)
      have hbne2d : b ≠ 0x2D := by
        intro h; rw [h] at hb; exact absurd hb (by decide)
      have hbne2b : b ≠ 0x2B := by
        intro h; rw [h] at hb; exact absurd hb (by decide)
      have htd : takeDigits (b :: rest) =
          (decimalDigitsValue (b :: rest), (b :: rest).length, []) := by
        simpa using takeDigits_append_digits (b :: rest) [] hdig (Or.inl rfl)
      cases esign with
      | none =>
          simp only [tinyExpSignBytes, List.nil_append, tinyExpSignValue]
          unfold parseDecimalExponent
          simp [hbne2d, hbne2b, htd]
      | some s =>
          by_cases hs2d : s = 0x2D
          · subst s
            simp only [tinyExpSignBytes, tinyExpSignValue, if_true]
            rw [List.singleton_append]
            unfold parseDecimalExponent
            simp [htd]
          · by_cases hs2b : s = 0x2B
            · subst s
              simp only [tinyExpSignBytes, tinyExpSignValue, hs2d, if_false, if_true]
              rw [List.singleton_append]
              unfold parseDecimalExponent
              simp [htd]
            · simp only [tinyExpSignBytes, tinyExpSignValue, hs2d, hs2b, if_false]
              unfold parseDecimalExponent
              simp [hbne2d, hbne2b, htd]

private theorem allDecimalDigits_eq_true (ds : List UInt8)
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39) : allDecimalDigits ds = true := by
  unfold allDecimalDigits
  rw [List.all_eq_true]
  intro b hb
  unfold isDecimalDigit
  exact decide_eq_true (hdig b hb)

private theorem parseDecimalLong_digits (neg : Bool) (ds : List UInt8)
    (hne : ds ≠ [])
    (hdig : ∀ b ∈ ds, 0x30 ≤ b ∧ b ≤ 0x39)
    (hlen : ds.length ≤ maxDecimalDigits) :
    parseDecimalLong ((if neg then [0x2D] else []) ++ ds ++ [0]) =
      .ok (if neg then -Int.ofNat (decimalDigitsValue ds)
        else Int.ofNat (decimalDigitsValue ds)) := by
  let pref := (if neg then [0x2D] else []) ++ ds
  have hno0 : ∀ b ∈ pref, b ≠ 0 := by
    intro b hb
    simp only [pref, List.mem_append] at hb
    rcases hb with hs | hd
    · cases neg with
      | false => simp at hs
      | true =>
          simp at hs
          subst b
          decide
    · exact digit_ne_zero (hdig b hd)
  have hprefEq : ((if neg then [0x2D] else []) ++ ds ++ [0]) = pref ++ [0] := by
    simp [pref, List.append_assoc]
  have hcstr : cStringBytes (pref ++ [0]) = pref := cStringBytes_append_zero pref hno0
  rw [hprefEq]
  unfold parseDecimalLong
  rw [hcstr]
  dsimp only
  cases neg with
  | true =>
      cases ds with
      | nil => exact absurd rfl hne
      | cons b rest =>
          have hall : allDecimalDigits (b :: rest) = true :=
            allDecimalDigits_eq_true (b :: rest) (by
              intro c hc; exact hdig c (by simp [hc]))
          simp only [pref, if_true, List.cons_append, List.nil_append]
          simp [hall]
          simpa using hlen
  | false =>
      cases ds with
      | nil => exact absurd rfl hne
      | cons b rest =>
          have hbnd := hdig b (by simp)
          have hb2d : b ≠ 0x2D := digit_ne_2D hbnd
          have hb2b : b ≠ 0x2B := digit_ne_2B hbnd
          have hall : allDecimalDigits (b :: rest) = true :=
            allDecimalDigits_eq_true (b :: rest) (by
              intro c hc; exact hdig c (by simp [hc]))
          simp only [pref, Bool.false_eq_true, if_false, List.nil_append]
          simp [hb2d, hb2b, hall]
          simpa using hlen

private def parseDecimalFloatListBody (neg : Bool) (rest0 : List UInt8) : Option Float :=
  let (iv, ic, rest1) := takeDigits rest0
  if ic = 0 then none
  else
    let frac? :=
      match rest1 with
      | 0x2E :: r =>
          let (fv, fc, rest) := takeDigits r
          if fc = 0 then none else some (fv, fc, rest)
      | _ => some (0, 0, rest1)
    match frac? with
    | none => none
    | some (fv, fc, rest2) =>
        let exp? :=
          match rest2 with
          | [] => some 0
          | 0x65 :: r => parseDecimalExponent r
          | 0x45 :: r => parseDecimalExponent r
          | _ => none
        match exp? with
        | none => none
        | some e =>
            let m := iv * 10 ^ fc + fv
            let e10 := e - Int.ofNat fc
            let fl := Float.ofModel (Float.Model.ofScientific m e10)
            some (if neg then -fl else fl)

private theorem parseDecimalFloatList_of_sign (neg : Bool) (rest0 : List UInt8)
    (hno0 : ∀ c ∈ (if neg then (0x2D :: rest0) else rest0), c ≠ 0)
    (hhead : neg = false → rest0 = [] ∨ ∃ b r, rest0 = b :: r ∧ b ≠ 0x2D) :
    parseDecimalFloatList ((if neg then (0x2D :: rest0) else rest0) ++ [0]) =
      parseDecimalFloatListBody neg rest0 := by
  cases neg with
  | true =>
      simp only [if_true] at hno0 ⊢
      have hcstr : cStringBytes ((0x2D :: rest0) ++ [0]) = 0x2D :: rest0 := by
        apply cStringBytes_append_zero
        intro c hc
        exact hno0 c hc
      unfold parseDecimalFloatList parseDecimalFloatListBody
      rw [hcstr]
      dsimp only
      rfl
  | false =>
      simp only [Bool.false_eq_true, if_false] at hno0 ⊢
      have hcstr : cStringBytes (rest0 ++ [0]) = rest0 := by
        apply cStringBytes_append_zero
        intro c hc
        exact hno0 c hc
      unfold parseDecimalFloatList parseDecimalFloatListBody
      rw [hcstr]
      dsimp only
      rcases hhead rfl with hnil | ⟨b, r, hr, hb2d⟩
      · subst hnil
        simp [takeDigits, takeDigitsAux]
      · subst hr
        simp [hb2d]
        rfl

private def tinyNumLexList (neg hasDot hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (intD fracD expD : List UInt8) : List UInt8 :=
  (if neg then [0x2D] else []) ++ intD ++
    (if hasDot then (0x2E :: fracD) else []) ++
    (if hasExp then (eChar :: (tinyExpSignBytes esign ++ expD)) else [])

private def tinyNumE10 (hasExp : Bool) (esign : Option UInt8)
    (expD fracD : List UInt8) : Int :=
  (if hasExp then tinyExpSignValue esign (decimalDigitsValue expD) else 0) -
    Int.ofNat fracD.length

private def tinyNumMant (intD fracD : List UInt8) : Nat :=
  decimalDigitsValue intD * 10 ^ fracD.length + decimalDigitsValue fracD

private theorem tinyNumLexList_no_zero (neg hasDot hasExp : Bool) (eChar : UInt8)
    (esign : Option UInt8) (intD fracD expD : List UInt8)
    (hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39)
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45) :
    ∀ b ∈ tinyNumLexList neg hasDot hasExp eChar esign intD fracD expD, b ≠ 0 := by
  intro b hb
  unfold tinyNumLexList at hb
  simp only [List.mem_append] at hb
  rcases hb with ((hs | hi) | hd) | he
  · cases neg with
    | false => simp at hs
    | true =>
        simp at hs
        subst b
        decide
  · exact digit_ne_zero (hint_dig b hi)
  · cases hasDot with
    | false => simp at hd
    | true =>
        simp only [if_true, List.mem_cons] at hd
        rcases hd with rfl | hd
        · decide
        · exact digit_ne_zero (hfrac_dig b hd)
  · cases hasExp with
    | false => simp at he
    | true =>
        simp only [if_true, List.mem_cons] at he
        rcases he with rfl | hrest
        · rcases heChar rfl with h65 | h45
          · rw [h65]; decide
          · rw [h45]; decide
        · simp only [List.mem_append] at hrest
          rcases hrest with hsg | hexp
          · unfold tinyExpSignBytes at hsg
            cases esign with
            | none => simp at hsg
            | some s =>
                by_cases hs2d : s = 0x2D
                · simp [hs2d] at hsg
                  subst b
                  decide
                · by_cases hs2b : s = 0x2B
                  · simp [hs2d, hs2b] at hsg
                    subst b
                    decide
                  · simp [hs2d, hs2b] at hsg
          · exact digit_ne_zero (hexp_dig b hexp)

private theorem parseDecimalFloatList_tiny
    (neg hasDot hasExp : Bool) (eChar : UInt8) (esign : Option UInt8)
    (intD fracD expD : List UInt8)
    (hint_ne : intD ≠ [])
    (hint_dig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_dig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hexp_dig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac_nil : hasDot = false → fracD = [])
    (hfrac_ne : hasDot = true → fracD ≠ [])
    (heChar : hasExp = true → eChar = 0x65 ∨ eChar = 0x45)
    (hexp_ne : hasExp = true → expD ≠ [])
    : parseDecimalFloatList
        (tinyNumLexList neg hasDot hasExp eChar esign intD fracD expD ++ [0]) =
      some (if neg then
        -Float.ofModel (Float.Model.ofScientific
          (tinyNumMant intD fracD) (tinyNumE10 hasExp esign expD fracD))
       else
        Float.ofModel (Float.Model.ofScientific
          (tinyNumMant intD fracD) (tinyNumE10 hasExp esign expD fracD))) := by
  have hno0_lex := tinyNumLexList_no_zero neg hasDot hasExp eChar esign
    intD fracD expD hint_dig hfrac_dig hexp_dig heChar
  rcases intD with _ | ⟨ib, irest⟩
  · exact absurd rfl hint_ne
  let expPart : List UInt8 :=
    if hasExp then eChar :: (tinyExpSignBytes esign ++ expD) else []
  let suffix : List UInt8 :=
    (if hasDot then (0x2E :: fracD) else []) ++ expPart
  let rest0 : List UInt8 := (ib :: irest) ++ suffix
  have hExpNondigit : expPart = [] ∨
      ∃ c r, expPart = c :: r ∧ ¬ (0x30 ≤ c ∧ c ≤ 0x39) := by
    cases hasExp with
    | false => left; simp [expPart]
    | true =>
        rcases heChar rfl with h65 | h45
        · right
          refine ⟨0x65, tinyExpSignBytes esign ++ expD, ?_, by decide⟩
          simp [expPart, h65]
        · right
          refine ⟨0x45, tinyExpSignBytes esign ++ expD, ?_, by decide⟩
          simp [expPart, h45]
  have hSuffixNondigit : suffix = [] ∨
      ∃ c r, suffix = c :: r ∧ ¬ (0x30 ≤ c ∧ c ≤ 0x39) := by
    cases hasDot with
    | true =>
        right
        refine ⟨0x2E, fracD ++ expPart, ?_, by decide⟩
        simp [suffix, List.cons_append]
    | false =>
        have hf := hfrac_nil rfl
        subst hf
        simpa [suffix] using hExpNondigit
  have htakeInt : takeDigits rest0 =
      (decimalDigitsValue (ib :: irest), (ib :: irest).length, suffix) := by
    apply takeDigits_append_digits
    · intro c hc; exact hint_dig c (by simp [hc])
    · exact hSuffixNondigit
  have hlen_ne : (ib :: irest).length ≠ 0 := by simp
  have hbody : parseDecimalFloatListBody neg rest0 =
      some (if neg then
        -Float.ofModel (Float.Model.ofScientific
          (tinyNumMant (ib :: irest) fracD) (tinyNumE10 hasExp esign expD fracD))
       else
        Float.ofModel (Float.Model.ofScientific
          (tinyNumMant (ib :: irest) fracD) (tinyNumE10 hasExp esign expD fracD))) := by
    unfold parseDecimalFloatListBody
    dsimp only
    rw [htakeInt]
    dsimp only
    rw [if_neg hlen_ne]
    have hfracStep :
        (match suffix with
          | 0x2E :: r =>
              let (fv, fc, rest) := takeDigits r
              if fc = 0 then none else some (fv, fc, rest)
          | _ => some (0, 0, suffix)) =
        (match hasDot with
          | true => some (decimalDigitsValue fracD, fracD.length, expPart)
          | false => some (0, 0, expPart)) := by
      cases hasDot with
      | true =>
          have hsuffix : suffix = 0x2E :: (fracD ++ expPart) := by
            simp [suffix, List.cons_append]
          have htakeFrac : takeDigits (fracD ++ expPart) =
              (decimalDigitsValue fracD, fracD.length, expPart) := by
            apply takeDigits_append_digits
            · intro c hc; exact hfrac_dig c hc
            · exact hExpNondigit
          have hfc_ne : fracD.length ≠ 0 := by
            cases hf : fracD with
            | nil => exact absurd hf (hfrac_ne rfl)
            | cons _ _ => simp
          rw [hsuffix]
          simp only [htakeFrac]
          rw [if_neg hfc_ne]
      | false =>
          have hf := hfrac_nil rfl
          subst hf
          have hsuffix : suffix = expPart := by simp [suffix]
          rw [hsuffix]
          cases hasExp with
          | false =>
              have hep : expPart = [] := by simp [expPart]
              rw [hep]
          | true =>
              rcases heChar rfl with h65 | h45
              · have hep : expPart = 0x65 :: (tinyExpSignBytes esign ++ expD) := by
                  simp [expPart, h65]
                rw [hep]
                simp
              · have hep : expPart = 0x45 :: (tinyExpSignBytes esign ++ expD) := by
                  simp [expPart, h45]
                rw [hep]
                simp
    rw [hfracStep]
    cases hasDot with
    | true =>
        simp only [if_true]
        cases hasExp with
        | false =>
            have hep : expPart = [] := by simp [expPart]
            rw [hep]
            simp [tinyNumMant, tinyNumE10]
        | true =>
            have hep : expPart = eChar :: (tinyExpSignBytes esign ++ expD) := by
              simp [expPart]
            rw [hep]
            rcases heChar rfl with h65 | h45
            · rw [h65]
              simp only [List.cons_append]
              have hpexp := parseDecimalExponent_digits esign expD
                (hexp_ne rfl) hexp_dig
              rw [hpexp]
              simp only [tinyNumMant, tinyNumE10, List.length_cons, if_true, Nat.add_assoc,
                List.length_append]
            · rw [h45]
              simp only [List.cons_append]
              have hpexp := parseDecimalExponent_digits esign expD
                (hexp_ne rfl) hexp_dig
              rw [hpexp]
              simp only [tinyNumMant, tinyNumE10, List.length_cons, if_true, Nat.add_assoc,
                List.length_append]
    | false =>
        simp only [Bool.false_eq_true, if_false]
        have hf := hfrac_nil rfl
        subst hf
        cases hasExp with
        | false =>
            have hep : expPart = [] := by simp [expPart]
            rw [hep]
            simp [tinyNumMant, tinyNumE10, decimalDigitsValue_nil]
        | true =>
            have hep : expPart = eChar :: (tinyExpSignBytes esign ++ expD) := by
              simp [expPart]
            rw [hep]
            rcases heChar rfl with h65 | h45
            · rw [h65]
              simp only [List.cons_append]
              have hpexp := parseDecimalExponent_digits esign expD
                (hexp_ne rfl) hexp_dig
              rw [hpexp]
              simp [tinyNumMant, tinyNumE10, decimalDigitsValue_nil]
            · rw [h45]
              simp only [List.cons_append]
              have hpexp := parseDecimalExponent_digits esign expD
                (hexp_ne rfl) hexp_dig
              rw [hpexp]
              simp [tinyNumMant, tinyNumE10, decimalDigitsValue_nil]
  have hlit : tinyNumLexList neg hasDot hasExp eChar esign (ib :: irest) fracD expD =
      (if neg then 0x2D :: rest0 else rest0) := by
    cases neg with
    | false => simp [tinyNumLexList, rest0, suffix, expPart, List.append_assoc]
    | true => simp [tinyNumLexList, rest0, suffix, expPart, List.append_assoc]
  have hhead : neg = false → rest0 = [] ∨ ∃ b r, rest0 = b :: r ∧ b ≠ 0x2D := by
    intro _
    right
    refine ⟨ib, irest ++ suffix, rfl, ?_⟩
    exact digit_ne_2D (hint_dig ib (by simp))
  have hno0_rest : ∀ c ∈ (if neg then 0x2D :: rest0 else rest0), c ≠ 0 := by
    intro c hc
    apply hno0_lex c
    rwa [hlit]
  have hofsign := parseDecimalFloatList_of_sign neg rest0 hno0_rest hhead
  have hstart : tinyNumLexList neg hasDot hasExp eChar esign (ib :: irest) fracD expD ++ [0] =
      (if neg then 0x2D :: rest0 else rest0) ++ [0] := by rw [hlit]
  rw [hstart, hofsign]
  simpa [tinyNumMant, tinyNumE10] using hbody

/-! ## Number phase alignment between the model scans and source loops -/

private theorem tinyNumberDigitLoop_eq_scanMantGo (bs : Bytes) :
    ∀ (fuel i mant nd : Nat) (ov : Bool),
      i ≤ bs.length → bs.length ≤ fuel + i →
      let out := tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov
      let ms := scanMantGo i
        ({ mant := mant, nd := nd, overflow := ov, frac := 0 } : NumState)
        (bs.drop i).toList
      out = (ms.2, ms.1.mant, ms.1.nd, ms.1.overflow, ms.2 - i) := by
  intro fuel i mant nd ov hi hfuel
  have h := tinyNumberDigitLoop_scanMantGo bs fuel i mant nd ov (bs.drop i).toList
    hi hfuel rfl
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases out : tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov with
    ⟨a, b, c, d, e⟩
  simp only [out] at h1 h2 h3 h4 h5 ⊢
  let ms := scanMantGo i
    ({ mant := mant, nd := nd, overflow := ov, frac := 0 } : NumState)
    (bs.drop i).toList
  have hms : ms.2 = i + e := by rw [← h1, h2]
  have he : e = ms.2 - i := by omega
  simp only [h1, h3, h4, h5, he]
  rfl

private theorem tinyNumberDigitLoop_eq_scanFracGo (bs : Bytes) :
    ∀ (fuel i mant nd : Nat) (ov : Bool) (frac : Nat),
      i ≤ bs.length → bs.length ≤ fuel + i →
      let out := tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov
      let ms := scanFracGo i
        ({ mant := mant, nd := nd, overflow := ov, frac := frac } : NumState)
        (bs.drop i).toList
      out = (ms.2, ms.1.mant, ms.1.nd, ms.1.overflow, ms.2 - i) := by
  intro fuel i mant nd ov frac hi hfuel
  have h := tinyNumberDigitLoop_scanFracGo bs fuel i mant nd ov frac
    (bs.drop i).toList hi hfuel rfl
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  rcases out : tinyNumberDigitLoop (tinyByteAt bs) bs.length fuel i mant nd ov with
    ⟨a, b, c, d, e⟩
  simp only [out] at h1 h2 h3 h4 h5 ⊢
  let ms := scanFracGo i
    ({ mant := mant, nd := nd, overflow := ov, frac := frac } : NumState)
    (bs.drop i).toList
  have hms : ms.2 = i + e := by rw [← h1, h2]
  have he : e = ms.2 - i := by omega
  simp only [h1, h3, h4, h5, he]
  rfl

private theorem tinyNumberExpLoop_eq_scanExpGo (bs : Bytes) :
    ∀ (fuel i e : Nat) (big : Bool),
      i ≤ bs.length → bs.length ≤ fuel + i →
      (big = true → 100000 ≤ e) →
      let out := tinyNumberExpLoop (tinyByteAt bs) bs.length fuel i e big
      let ms := scanExpGo i e big (bs.drop i).toList
      out = (ms.2.2, ms.1, ms.2.1) := by
  intro fuel i e big hi hfuel hinv
  have h := tinyNumberExpLoop_scanExpGo bs fuel i e big (bs.drop i).toList
    hi hfuel hinv rfl
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rcases out : tinyNumberExpLoop (tinyByteAt bs) bs.length fuel i e big with
    ⟨a, b, c⟩
  simp only [out] at h1 h2 h3 ⊢
  subst h1; subst h2; subst h3
  rfl

private theorem tinyIntScan_some {bs : Bytes} {j0 : Nat} {c0 : UInt8}
    {st1 : NumState} {j1 : Nat}
    (h : tinyIntScan bs j0 c0 = some (st1, j1)) :
    (c0 = 0x30 ∧ st1 = { mant := 0, nd := 1, overflow := false, frac := 0 } ∧
        j1 = j0 + 1) ∨
      ((0x31 : UInt8) ≤ c0 ∧ c0 ≤ 0x39 ∧
        scanMant bs j0
          ({ mant := 0, nd := 0, overflow := false, frac := 0 } : NumState) =
          (st1, j1)) := by
  unfold tinyIntScan at h
  by_cases h0 : c0 = 0x30
  · rw [if_pos h0] at h
    simp only [Option.some.injEq] at h
    injection h with hst hj1
    exact Or.inl ⟨h0, hst.symm, hj1.symm⟩
  · rw [if_neg h0] at h
    by_cases hd : (0x31 : UInt8) ≤ c0 ∧ c0 ≤ 0x39
    · rw [if_pos hd] at h
      simp only [Option.some.injEq] at h
      exact Or.inr ⟨hd.1, hd.2, h⟩
    · rw [if_neg hd] at h
      simp at h

private theorem scanMantGo_frac (rest : List UInt8) (i : Nat) (st : NumState) :
    (scanMantGo i st rest).1.frac = st.frac := by
  rw [scanMantGo_eq_takeWhile']
  exact fold_stepMant_frac _ _

private theorem tinyNumberIntPhase_source
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState} {bs : Bytes} {neg : Bool}
    {j0 : Nat} {c0 : UInt8} {st1 : NumState} {j1 : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hj0 : j0 < ks.st.cur.n)
    (hc0 : bs[j0]? = some c0)
    (hint : tinyIntScan bs j0 c0 = some (st1, j1)) :
    tinyNumberIntPhase S E ops ks neg j0 =
      tinyNumberFracPhase S E ops ks neg j1 st1.mant st1.nd st1.overflow st1.frac := by
  unfold tinyNumberIntPhase
  dsimp only
  have hge : ¬ j0 ≥ ks.st.cur.n := by omega
  rw [if_neg hge]
  have hc0cur : ks.st.cur.bytes j0 = c0 := by
    rw [hbytes]
    exact tinyByteAt_eq_of_getElem? hc0
  rw [hc0cur]
  rcases tinyIntScan_some hint with ⟨h0, hst, hj1⟩ | ⟨hlo, hhi, hscan⟩
  · subst h0; subst hst; subst hj1
    rw [if_pos rfl]
  · have h0 : c0 ≠ 0x30 := by
      intro h
      subst h
      have : (0x31 : UInt8) ≤ 0x30 := hlo
      exact absurd this (by decide)
    rw [if_neg h0, if_pos (show (0x31 : UInt8) ≤ c0 ∧ c0 ≤ 0x39 from ⟨hlo, hhi⟩)]
    rw [hbytes, hn]
    have hj0le : j0 ≤ bs.length := by
      have := hj0
      rw [hn] at this
      omega
    have hloop := tinyNumberDigitLoop_eq_scanMantGo bs (bs.length - j0) j0 0 0 false
      hj0le (by omega)
    dsimp only at hloop
    have hscanGo : scanMantGo j0
        ({ mant := 0, nd := 0, overflow := false, frac := 0 } : NumState)
        (bs.drop j0).toList = (st1, j1) := by
      simpa [scanMant] using hscan
    rw [hscanGo] at hloop
    dsimp only at hloop
    have hst1frac : st1.frac = 0 := by
      have hf := congrArg (fun p : NumState × Nat => p.1.frac) hscanGo
      dsimp only at hf
      rw [scanMantGo_frac] at hf
      exact hf.symm
    rw [hloop, hst1frac]

private theorem scanFracGo_frac_len (rest : List UInt8) (i : Nat) (st : NumState) :
    (scanFracGo i st rest).1.frac = st.frac + (rest.takeWhile isDigit).length := by
  rw [scanFracGo_eq_takeWhile']
  exact fold_stepFrac_frac _ _

private theorem drop_toList_head? {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) : (bs.drop i).toList.head? = some b := by
  rw [← ByteString.head?_toList]
  rw [ByteString.head?_drop, h]

private theorem takeWhile_length_pos_of_head {α : Type} {p : α → Bool} {l : List α}
    {b : α} (h : l.head? = some b) (hb : p b = true) :
    0 < (l.takeWhile p).length := by
  cases l with
  | nil => simp at h
  | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst a
      simp [List.takeWhile_cons, hb]

private theorem tinyFracScan_some {bs : Bytes} {j1 : Nat} {st1 st2 : NumState}
    {j2 : Nat}
    (h : tinyFracScan bs st1 j1 = some (st2, j2)) :
    (¬ (j1 < bs.length ∧ bs[j1]? = some 0x2E) ∧ st1 = st2 ∧ j1 = j2) ∨
    (∃ b : UInt8,
      j1 < bs.length ∧ bs[j1]? = some 0x2E ∧
      j1 + 1 < bs.length ∧ bs[j1 + 1]? = some b ∧ isDigit b = true ∧
      scanFrac bs (j1 + 1) st1 = (st2, j2)) := by
  unfold tinyFracScan at h
  cases hdot : bs[j1]? with
  | none =>
      rw [hdot] at h
      simp only [Option.some.injEq] at h
      have hst : st1 = st2 := congrArg Prod.fst h
      have hj : j1 = j2 := congrArg Prod.snd h
      exact Or.inl ⟨by simp [hdot], hst, hj⟩
  | some c =>
      rw [hdot] at h
      by_cases hc : c = 0x2E
      · subst c
        change (match bs[j1 + 1]? with
            | some b =>
                if isDigit b = true then some (scanFrac bs (j1 + 1) st1) else none
            | none => none) = some (st2, j2) at h
        cases hnext : bs[j1 + 1]? with
        | none =>
            rw [hnext] at h
            dsimp only at h
            simp at h
        | some b =>
            rw [hnext] at h
            dsimp only at h
            by_cases hd : isDigit b = true
            · rw [if_pos hd] at h
              simp only [Option.some.injEq] at h
              refine Or.inr ⟨b, ?_⟩
              refine ⟨(ByteString.getElem?_eq_some_iff.mp hdot).1, ?_⟩
              refine ⟨rfl, ?_⟩
              refine ⟨(ByteString.getElem?_eq_some_iff.mp hnext).1, ?_⟩
              refine ⟨rfl, ?_⟩
              exact ⟨hd, h⟩
            · have hd' : isDigit b = false := by cases isDigit b <;> simp_all
              simp [hd'] at h
      · simp [hc] at h
        exact Or.inl ⟨by simp [hdot, hc], h.1, h.2⟩

private theorem tinyNumberFracPhase_source
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState} {bs : Bytes} {neg : Bool}
    {j1 : Nat} {st1 st2 : NumState} {j2 : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hst1frac : st1.frac = 0)
    (hfrac : tinyFracScan bs st1 j1 = some (st2, j2)) :
    tinyNumberFracPhase S E ops ks neg j1 st1.mant st1.nd st1.overflow st1.frac =
      tinyNumberExpPhase S E ops ks neg j2 st2.mant st2.nd st2.frac st2.overflow
        (decide (st2.frac > 0)) := by
  unfold tinyNumberFracPhase
  dsimp only
  rcases tinyFracScan_some hfrac with ⟨hndot, hst, hj⟩ |
    ⟨b, hj1lt, hdot, hi1lt, hnext, hdigit, hscan⟩
  · subst st2; subst j2
    have hcond : ¬ (j1 < ks.st.cur.n ∧ ks.st.cur.bytes j1 = 0x2E) := by
      intro hc
      apply hndot
      have hltB : j1 < bs.length := by
        have := hc.1
        rw [hn] at this
        exact this
      have hbyteB : tinyByteAt bs j1 = 0x2E := by
        have := hc.2
        rw [hbytes] at this
        exact this
      refine ⟨hltB, ?_⟩
      have hget := ByteString.getElem?_eq_getElem (bs := bs) hltB
      have hval : bs[j1] = 0x2E := by
        have hbe : bs[j1] = tinyByteAt bs j1 := by simp [tinyByteAt, hget]
        rw [hbe, hbyteB]
      rw [hget, hval]
    rw [if_neg hcond]
    simp [hst1frac]
  · have hcond : (j1 < ks.st.cur.n ∧ ks.st.cur.bytes j1 = 0x2E) := by
      refine ⟨?_, ?_⟩
      · rw [hn]; exact hj1lt
      · rw [hbytes]; exact tinyByteAt_eq_of_getElem? hdot
    rw [if_pos hcond]
    have hbad : ¬ (j1 + 1 ≥ ks.st.cur.n ∨
        tinyIsDigit (ks.st.cur.bytes (j1 + 1)) = false) := by
      intro hb
      rcases hb with hge | hnd
      · have := hge
        rw [hn] at this
        omega
      · have hbEq : ks.st.cur.bytes (j1 + 1) = b := by
          rw [hbytes]
          exact tinyByteAt_eq_of_getElem? hnext
        rw [hbEq, tinyIsDigit_eq_isDigit, hdigit] at hnd
        simp at hnd
    rw [if_neg hbad]
    have hi1 : j1 + 1 ≤ bs.length := by
      rw [← hn]; omega
    have hbytes' : ks.st.cur.bytes = tinyByteAt bs := hbytes
    have hn' : ks.st.cur.n = bs.length := hn
    rw [hbytes', hn']
    let i1 := j1 + 1
    let ds := ((bs.drop i1).toList).takeWhile isDigit
    have hscanGo : scanFracGo i1 st1 (bs.drop i1).toList = (st2, j2) := by
      simpa [scanFrac, i1] using hscan
    have hloop := tinyNumberDigitLoop_eq_scanFracGo bs (bs.length - i1) i1
      st1.mant st1.nd st1.overflow st1.frac
      (by rw [show j1 + 1 = i1 from rfl] at hi1; exact hi1) (by omega)
    dsimp only at hloop
    rw [hscanGo] at hloop
    dsimp only at hloop
    have hcur : j2 = i1 + ds.length := by
      have h := scanFracGo_eq_takeWhile' (bs.drop i1).toList i1 st1
      rw [hscanGo] at h
      have h2 := congrArg (fun p : NumState × Nat => p.2) h
      simpa [ds, i1] using h2
    have hst2frac : st2.frac = st1.frac + ds.length := by
      have h := scanFracGo_frac_len (bs.drop i1).toList i1 st1
      rw [hscanGo] at h
      simpa [ds] using h
    have hhead : ((bs.drop i1).toList).head? = some b := by
      exact drop_toList_head? (by simpa [i1] using hnext)
    have hlenpos : 0 < ds.length :=
      takeWhile_length_pos_of_head (p := isDigit) hhead (by simpa [i1] using hdigit)
    have hposprop : st2.frac > 0 := by
      rw [hst2frac, hst1frac]
      omega
    have hpos : decide (st2.frac > 0) = true := decide_eq_true hposprop
    have hcnt : j2 - i1 = ds.length := by omega
    rw [hloop]
    dsimp only
    have harg : st1.frac + (j2 - i1) = st2.frac := by
      rw [hcnt]
      exact hst2frac.symm
    rw [harg, hpos]

private theorem tinyByteAt_eq_getElem_of_lt {bs : Bytes} {i : Nat}
    (hi : i < bs.length) : tinyByteAt bs i = bs[i] := by
  have h := ByteString.getElem?_eq_getElem (bs := bs) hi
  simp [tinyByteAt, h]

private theorem getElem?_eq_some_of_tinyByteAt_eq {bs : Bytes} {i : Nat}
    {b : UInt8} (hi : i < bs.length) (h : tinyByteAt bs i = b) :
    bs[i]? = some b := by
  rw [ByteString.getElem?_eq_getElem hi, ← tinyByteAt_eq_getElem_of_lt hi, h]

/-! ## Exponent scan shape and phase alignment -/

private theorem tinyExpScan_inner_some {bs : Bytes} {k : Nat} {esign : Int}
    {j3 : Nat} {expI : Int} {big hasExp : Bool}
    (h : (match bs[k]? with
        | some b =>
            if isDigit b = true then
              let (e, big, k2) := scanExpGo k 0 false (bs.drop k).toList
              some (k2, (if big = true then 0 else esign * (e : Int)), big, true)
            else none
        | none => none) = some (j3, expI, big, hasExp)) :
    ∃ (b : UInt8) (eRes : Nat),
      k < bs.length ∧ bs[k]? = some b ∧ isDigit b = true ∧
      scanExpGo k 0 false (bs.drop k).toList = (eRes, big, j3) ∧
      hasExp = true ∧ expI = (if big then 0 else esign * Int.ofNat eRes) := by
  cases hk : bs[k]? with
  | none =>
      simp only [hk] at h
      simp at h
  | some b =>
      simp only [hk] at h
      by_cases hd : isDigit b = true
      · rw [if_pos hd] at h
        rcases hgo : scanExpGo k 0 false (bs.drop k).toList with ⟨eRes, bigRes, k2⟩
        rw [hgo] at h
        dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        refine ⟨b, eRes, (ByteString.getElem?_eq_some_iff.mp hk).1, rfl, hd, ?_, ?_, ?_⟩
        · simp [h3, h1]
        · exact h4.symm
        · rw [← h2, ← h3]
          rfl
      · have hd' : isDigit b = false := by cases isDigit b <;> simp_all
        simp [hd'] at h

private theorem tinyExpScan_some {bs : Bytes} {j2 j3 : Nat} {expI : Int}
    {big hasExp : Bool}
    (h : tinyExpScan bs j2 = some (j3, expI, big, hasExp)) :
    (¬ (j2 < bs.length ∧ (bs[j2]? = some 0x65 ∨ bs[j2]? = some 0x45)) ∧
      j3 = j2 ∧ expI = 0 ∧ big = false ∧ hasExp = false) ∨
    (∃ (e b : UInt8) (k0 k eRes : Nat) (esign : Int),
      j2 < bs.length ∧ bs[j2]? = some e ∧ (e = 0x65 ∨ e = 0x45) ∧
      k0 = j2 + 1 ∧
      esign = (if bs[k0]? = some 0x2D then (-1 : Int) else 1) ∧
      k = (if bs[k0]? = some 0x2B ∨ bs[k0]? = some 0x2D then k0 + 1 else k0) ∧
      k < bs.length ∧ bs[k]? = some b ∧ isDigit b = true ∧
      scanExpGo k 0 false (bs.drop k).toList = (eRes, big, j3) ∧
      hasExp = true ∧ expI = (if big then 0 else esign * Int.ofNat eRes)) := by
  unfold tinyExpScan at h
  cases hb : bs[j2]? with
  | none =>
      simp only [hb] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact Or.inl ⟨by simp [hb], h1.symm, h2.symm, h3.symm, h4.symm⟩
  | some e =>
      simp only [hb] at h
      try dsimp only at h
      by_cases he : (e = 0x65 ∨ e = 0x45)
      · rw [if_pos he] at h
        cases hs : bs[j2 + 1]? with
        | none =>
            simp only [hs] at h
            try dsimp only at h
            cases h
        | some c =>
            by_cases h2d : c = 0x2D
            · subst c
              simp only [hs] at h
              try dsimp only at h
              have hinner := tinyExpScan_inner_some (bs := bs) (k := j2 + 1 + 1)
                (esign := -1) h
              obtain ⟨b, eRes, hklt, hkget, hdig, hgo, hhas, hexpI⟩ := hinner
              refine Or.inr ⟨e, b, j2 + 1, j2 + 1 + 1, eRes, -1, ?_⟩
              refine ⟨(ByteString.getElem?_eq_some_iff.mp hb).1, rfl, he, rfl, ?_, ?_,
                hklt, hkget, hdig, hgo, hhas, hexpI⟩
              · simp [hs]
              · simp [hs]
            · by_cases h2b : c = 0x2B
              · subst c
                simp only [hs] at h
                try dsimp only at h
                have hinner := tinyExpScan_inner_some (bs := bs) (k := j2 + 1 + 1)
                  (esign := 1) h
                obtain ⟨b, eRes, hklt, hkget, hdig, hgo, hhas, hexpI⟩ := hinner
                refine Or.inr ⟨e, b, j2 + 1, j2 + 1 + 1, eRes, 1, ?_⟩
                refine ⟨(ByteString.getElem?_eq_some_iff.mp hb).1, rfl, he, rfl, ?_, ?_,
                  hklt, hkget, hdig, hgo, hhas, hexpI⟩
                · simp [hs]
                · simp [hs]
              · have hc2d : bs[j2 + 1]? ≠ some 0x2D := by
                  intro h'; rw [hs] at h'; injection h' with hc; exact h2d hc
                have hc2b : bs[j2 + 1]? ≠ some 0x2B := by
                  intro h'; rw [hs] at h'; injection h' with hc; exact h2b hc
                have hes : (match bs[j2 + 1]? with
                    | some 0x2D => (-1 : Int)
                    | _ => (1 : Int)) = 1 := by
                  rw [hs]; simp [h2d]
                have hk : (match bs[j2 + 1]? with
                    | some 0x2B => j2 + 1 + 1
                    | some 0x2D => j2 + 1 + 1
                    | _ => j2 + 1) = j2 + 1 := by
                  rw [hs]; simp [h2b, h2d]
                simp only [hes, hk] at h
                have hinner := tinyExpScan_inner_some (bs := bs) (k := j2 + 1)
                  (esign := 1) h
                obtain ⟨b, eRes, hklt, hkget, hdig, hgo, hhas, hexpI⟩ := hinner
                refine Or.inr ⟨e, b, j2 + 1, j2 + 1, eRes, 1, ?_⟩
                refine ⟨(ByteString.getElem?_eq_some_iff.mp hb).1, rfl, he, rfl, ?_, ?_,
                  hklt, hkget, hdig, hgo, hhas, hexpI⟩
                · simp [hs, h2d, h2b]
                · simp [hs, h2d, h2b]
      · have he' : ¬ (e = 0x65 ∨ e = 0x45) := he
        rw [if_neg he'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact Or.inl ⟨by simp [he], h1.symm, h2.symm, h3.symm, h4.symm⟩

private theorem tinyNumberFinish_expBig_true
    (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) (neg : Bool) (i mant nd frac : Nat)
    (overflow : Bool) (exp1 exp2 : Int) (isFloat : Bool) :
    tinyNumberFinish S E ops ks neg i mant nd frac overflow exp1 true isFloat =
    tinyNumberFinish S E ops ks neg i mant nd frac overflow exp2 true isFloat := by
  unfold tinyNumberFinish
  dsimp only
  by_cases hrun : i < ks.st.cur.n ∧ tinyIsRunEnd (ks.st.cur.bytes i) = false
  · rw [if_pos hrun, if_pos hrun]
  · rw [if_neg hrun, if_neg hrun]
    by_cases hf : isFloat = true
    · rw [if_pos hf, if_pos hf]
      have hc1 : ¬ (overflow = false ∧ true = false ∧ nd ≤ 15 ∧
          (-22 : Int) ≤ exp1 - Int.ofNat frac ∧
          exp1 - Int.ofNat frac ≤ (22 : Int)) := by simp
      have hc2 : ¬ (overflow = false ∧ true = false ∧ nd ≤ 15 ∧
          (-22 : Int) ≤ exp2 - Int.ofNat frac ∧
          exp2 - Int.ofNat frac ≤ (22 : Int)) := by simp
      rw [if_neg hc1, if_neg hc2]
    · rw [if_neg hf, if_neg hf]

private theorem tinyNumberSignIdx_eq
    {bs : Bytes} {j2 k0 k : Nat} {esign : Int}
    (hk0 : k0 = j2 + 1)
    (hesign : esign = (if bs[k0]? = some 0x2D then (-1 : Int) else 1))
    (hk : k = (if bs[k0]? = some 0x2B ∨ bs[k0]? = some 0x2D then k0 + 1 else k0)) :
    (if j2 + 1 < bs.length ∧
        (tinyByteAt bs (j2 + 1) = 0x2B ∨ tinyByteAt bs (j2 + 1) = 0x2D) then
        ((if tinyByteAt bs (j2 + 1) = 0x2D then (-1 : Int) else 1), j2 + 1 + 1)
      else ((1 : Int), j2 + 1)) = (esign, k) := by
  subst k0
  cases hs : bs[j2 + 1]? with
  | none =>
      have hge : ¬ (j2 + 1 < bs.length) := by
        intro hlt
        have hget : bs[j2 + 1]? = some (bs[j2 + 1]) :=
          ByteString.getElem?_eq_getElem hlt
        rw [hs] at hget
        cases hget
      have hcond : ¬ (j2 + 1 < bs.length ∧
          (tinyByteAt bs (j2 + 1) = 0x2B ∨
            tinyByteAt bs (j2 + 1) = 0x2D)) := fun h => hge h.1
      have he : esign = 1 := by simpa [hs] using hesign
      have hk' : k = j2 + 1 := by simpa [hs] using hk
      rw [if_neg hcond, he, hk']
  | some c =>
      have hlt : j2 + 1 < bs.length :=
        (ByteString.getElem?_eq_some_iff.mp hs).1
      have hbyte : tinyByteAt bs (j2 + 1) = c :=
        tinyByteAt_eq_of_getElem? hs
      by_cases hc2d : c = 0x2D
      · have he : esign = -1 := by simpa [hs, hc2d] using hesign
        have hk' : k = j2 + 1 + 1 := by simpa [hs, hc2d] using hk
        have hbyte' : tinyByteAt bs (j2 + 1) = 0x2D := by
          rw [hbyte, hc2d]
        have hcond : j2 + 1 < bs.length ∧
            (tinyByteAt bs (j2 + 1) = 0x2B ∨
              tinyByteAt bs (j2 + 1) = 0x2D) := ⟨hlt, Or.inr hbyte'⟩
        rw [if_pos hcond, if_pos hbyte', he, hk']
      · by_cases hc2b : c = 0x2B
        · have he : esign = 1 := by
            simpa [hs, hc2d, hc2b] using hesign
          have hk' : k = j2 + 1 + 1 := by simpa [hs, hc2b] using hk
          have hbyte' : tinyByteAt bs (j2 + 1) = 0x2B := by
            rw [hbyte, hc2b]
          have hne : tinyByteAt bs (j2 + 1) ≠ 0x2D := by
            rw [hbyte]; exact hc2d
          have hcond : j2 + 1 < bs.length ∧
              (tinyByteAt bs (j2 + 1) = 0x2B ∨
                tinyByteAt bs (j2 + 1) = 0x2D) := ⟨hlt, Or.inl hbyte'⟩
          rw [if_pos hcond, if_neg hne, he, hk']
        · have he : esign = 1 := by
            simpa [hs, hc2d] using hesign
          have hk' : k = j2 + 1 := by
            simpa [hs, hc2d, hc2b] using hk
          have hcond : ¬ (j2 + 1 < bs.length ∧
              (tinyByteAt bs (j2 + 1) = 0x2B ∨
                tinyByteAt bs (j2 + 1) = 0x2D)) := by
            intro h
            rcases h.2 with h2b | h2d
            · apply hc2b
              rw [← hbyte, h2b]
            · apply hc2d
              rw [← hbyte, h2d]
          rw [if_neg hcond, he, hk']

private theorem tinyNumberExpPhase_source
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    {ks : TinyKeyClientState} {bs : Bytes} {neg : Bool}
    {j2 : Nat} {st2 : NumState} {j3 : Nat} {expI : Int}
    {big hasExp : Bool}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hexp : tinyExpScan bs j2 = some (j3, expI, big, hasExp)) :
    tinyNumberExpPhase S E ops ks neg j2 st2.mant st2.nd st2.frac st2.overflow
        (decide (st2.frac > 0)) =
      tinyNumberFinish S E ops ks neg j3 st2.mant st2.nd st2.frac st2.overflow
        expI big (decide (st2.frac > 0) || hasExp) := by
  unfold tinyNumberExpPhase
  dsimp only
  by_cases hcond : j2 < ks.st.cur.n ∧
      (ks.st.cur.bytes j2 = 0x65 ∨ ks.st.cur.bytes j2 = 0x45)
  · rw [if_pos hcond]
    rw [hbytes, hn]
    rcases tinyExpScan_some hexp with
      ⟨hno, -, -, -, -⟩ |
      ⟨e, b, k0, k, eRes, esign, hj2lt, hbj, he, hk0, hesign, hk, hklt,
        hbk, hdig, hgo, hhas, hexpIeq⟩
    · exfalso
      apply hno
      have hlt : j2 < bs.length := by
        have h := hcond.1
        rw [hn] at h
        exact h
      refine ⟨hlt, ?_⟩
      rcases hcond.2 with h65 | h45
      · left
        apply getElem?_eq_some_of_tinyByteAt_eq hlt
        rw [← hbytes]
        exact h65
      · right
        apply getElem?_eq_some_of_tinyByteAt_eq hlt
        rw [← hbytes]
        exact h45
    · have hsig := tinyNumberSignIdx_eq (bs := bs) (j2 := j2) (k0 := k0)
        (k := k) (esign := esign) hk0 hesign hk
      simp only [hsig]
      have hguard : ¬ (k ≥ bs.length ∨
          tinyIsDigit (tinyByteAt bs k) = false) := by
        intro hg
        rcases hg with hge | hf
        · omega
        · have hbyte : tinyByteAt bs k = b := tinyByteAt_eq_of_getElem? hbk
          rw [hbyte, tinyIsDigit_eq_isDigit, hdig] at hf
          cases hf
      rw [if_neg hguard]
      have hloop := tinyNumberExpLoop_eq_scanExpGo bs (bs.length - k) k 0 false
        (Nat.le_of_lt hklt) (by omega) (by simp)
      rw [hloop]
      rw [hgo]
      dsimp only
      rw [hhas]
      simp only [Bool.or_true]
      by_cases hbig : big = true
      · have hexp0 : expI = 0 := by rw [hexpIeq, hbig]; simp
        rw [hbig, hexp0]
        exact tinyNumberFinish_expBig_true S E ops ks neg j3 st2.mant st2.nd
          st2.frac st2.overflow (esign * Int.ofNat eRes) 0 true
      · have hbf : big = false := by cases big <;> simp_all
        rw [hbf] at hexpIeq ⊢
        rw [hexpIeq]
        simp
  · rw [if_neg hcond]
    rcases tinyExpScan_some hexp with
      ⟨hno, hj3, hexpI, hbig, hhas⟩ |
      ⟨e, b, k0, k, eRes, esign, hj2lt, hbj, he, hk0, hesign, hk, hklt,
        hbk, hdig, hgo, hhas, hexpIeq⟩
    · rw [hj3, hexpI, hbig, hhas]
      simp
    · exfalso
      apply hcond
      refine ⟨?_, ?_⟩
      · rw [hn]; exact hj2lt
      · rw [hbytes]
        have hbyte : tinyByteAt bs j2 = e := tinyByteAt_eq_of_getElem? hbj
        rw [hbyte]
        exact he

/-! ## Model number success components -/

private theorem tinyNumberFinish_model_some
    {bs : Bytes} {start : Nat} {j3 j : Nat}
    {st2 : NumState} {expI : Int} {big hasExp : Bool} {v : Value}
    (h : (if (st2.frac > 0 ∨ hasExp = true) then
            (if (st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
                (-22 : Int) ≤ expI - (st2.frac : Int) ∧
                expI - (st2.frac : Int) ≤ (22 : Int)) then
              some (Value.number ((bs.drop start).take (j3 - start)), j3)
            else none)
          else if st2.overflow = true then none
          else if (bs[start]? = some 0x2D) then
            (if st2.mant ≤ 2 ^ 63 then
              some (Value.number ((bs.drop start).take (j3 - start)), j3)
            else none)
          else some (Value.number ((bs.drop start).take (j3 - start)), j3)) =
        some (v, j)) :
    v = .number ((bs.drop start).take (j3 - start)) ∧ j = j3 ∧
      (((st2.frac > 0 ∨ hasExp = true) ∧
          st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
          (-22 : Int) ≤ expI - (st2.frac : Int) ∧
          expI - (st2.frac : Int) ≤ (22 : Int)) ∨
       (¬ (st2.frac > 0 ∨ hasExp = true) ∧
          st2.overflow = false ∧
          (bs[start]? = some 0x2D → st2.mant ≤ 2 ^ 63))) := by
  by_cases hfloat : st2.frac > 0 ∨ hasExp = true
  · rw [if_pos hfloat] at h
    by_cases hfc : (st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
        (-22 : Int) ≤ expI - (st2.frac : Int) ∧
        expI - (st2.frac : Int) ≤ (22 : Int))
    · rw [if_pos hfc] at h
      injection h with hpair
      injection hpair with hnum hj
      exact ⟨hnum.symm, hj.symm, Or.inl ⟨hfloat, hfc⟩⟩
    · rw [if_neg hfc] at h
      cases h
  · rw [if_neg hfloat] at h
    cases hov : st2.overflow with
    | true =>
        rw [hov] at h
        simp at h
    | false =>
        rw [hov] at h
        simp at h
        by_cases hnegP : bs[start]? = some 0x2D
        · rw [if_pos hnegP] at h
          by_cases hle : st2.mant ≤ 2 ^ 63
          · rw [if_pos hle] at h
            injection h with hpair
            injection hpair with hnum hj
            exact ⟨hnum.symm, hj.symm, Or.inr ⟨hfloat, rfl, fun _ => hle⟩⟩
          · rw [if_neg hle] at h
            cases h
        · rw [if_neg hnegP] at h
          injection h with hpair
          injection hpair with hnum hj
          exact ⟨hnum.symm, hj.symm,
            Or.inr ⟨hfloat, rfl, fun hp => absurd hp hnegP⟩⟩

private theorem tinyNumber_some_components {bs : Bytes} {start : Nat}
    {v : Value} {j : Nat}
    (h : tinyNumber bs start = some (v, j)) :
    ∃ (lex : Bytes) (neg : Bool) (j0 : Nat) (c0 : UInt8) (st1 : NumState)
      (j1 : Nat) (st2 : NumState) (j2 : Nat) (j3 : Nat) (expI : Int)
      (big hasExp : Bool),
      v = .number lex ∧
      neg = decide (bs[start]? = some 0x2D) ∧
      j0 = (if neg then start + 1 else start) ∧
      bs[j0]? = some c0 ∧
      tinyIntScan bs j0 c0 = some (st1, j1) ∧
      tinyFracScan bs st1 j1 = some (st2, j2) ∧
      tinyExpScan bs j2 = some (j3, expI, big, hasExp) ∧
      lex = (bs.drop start).take (j3 - start) ∧
      j = j3 ∧
      (j3 ≥ bs.length ∨ ∃ b : UInt8, bs[j3]? = some b ∧ isRunEnd b = true) ∧
      (((st2.frac > 0 ∨ hasExp = true) ∧
        st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
        (-22 : Int) ≤ expI - (st2.frac : Int) ∧
        expI - (st2.frac : Int) ≤ (22 : Int)) ∨
       (¬ (st2.frac > 0 ∨ hasExp = true) ∧
        st2.overflow = false ∧
        (neg = true → st2.mant ≤ 2 ^ 63))) := by
  unfold tinyNumber at h
  dsimp only at h
  let neg : Bool := decide (bs[start]? = some 0x2D)
  let j0 : Nat := if neg then start + 1 else start
  have hj0 : (if (bs[start]? = some 0x2D) then start + 1 else start) = j0 := by
    simp [j0, neg]
  rw [hj0] at h
  cases hc0 : bs[j0]? with
  | none =>
      simp only [hc0] at h
      cases h
  | some c0 =>
      simp only [hc0] at h
      cases hint : tinyIntScan bs j0 c0 with
      | none =>
          simp only [hint] at h
          cases h
      | some p1 =>
          obtain ⟨st1, j1⟩ := p1
          simp only [hint] at h
          cases hfrac : tinyFracScan bs st1 j1 with
          | none =>
              simp only [hfrac] at h
              cases h
          | some p2 =>
              obtain ⟨st2, j2⟩ := p2
              simp only [hfrac] at h
              cases hexp : tinyExpScan bs j2 with
              | none =>
                  simp only [hexp] at h
                  cases h
              | some p3 =>
                  obtain ⟨j3, expI, big, hasExp⟩ := p3
                  simp only [hexp] at h
                  have hrunend : j3 ≥ bs.length ∨
                      ∃ b : UInt8, bs[j3]? = some b ∧ isRunEnd b = true := by
                    cases hj3 : bs[j3]? with
                    | none =>
                        left
                        apply Nat.le_of_not_lt
                        intro hlt
                        have hget : bs[j3]? = some (bs[j3]) :=
                          ByteString.getElem?_eq_getElem hlt
                        rw [hj3] at hget
                        cases hget
                    | some b =>
                        by_cases hr : isRunEnd b = true
                        · exact Or.inr ⟨b, rfl, hr⟩
                        · exfalso
                          simp only [hj3] at h
                          rw [if_neg hr] at h
                          cases h
                  have hfinish :
                      (if (st2.frac > 0 ∨ hasExp = true) then
                          (if (st2.overflow = false ∧ big = false ∧
                              st2.nd ≤ 15 ∧
                              (-22 : Int) ≤ expI - (st2.frac : Int) ∧
                              expI - (st2.frac : Int) ≤ (22 : Int)) then
                            some (Value.number ((bs.drop start).take (j3 - start)), j3)
                          else none)
                        else if st2.overflow = true then none
                        else if (bs[start]? = some 0x2D) then
                          (if st2.mant ≤ 2 ^ 63 then
                            some (Value.number ((bs.drop start).take (j3 - start)), j3)
                          else none)
                        else some (Value.number ((bs.drop start).take (j3 - start)), j3)) =
                        some (v, j) := by
                    cases hj3 : bs[j3]? with
                    | none =>
                        simpa only [hj3] using h
                    | some b =>
                        by_cases hr : isRunEnd b = true
                        · simpa only [hj3, if_pos hr] using h
                        · exfalso
                          simp only [hj3] at h
                          rw [if_neg hr] at h
                          cases h
                  obtain ⟨hv, hj, hdisj⟩ :=
                    tinyNumberFinish_model_some (bs := bs) (start := start)
                      (j3 := j3) (j := j) (v := v) (st2 := st2)
                      (expI := expI) (big := big) (hasExp := hasExp) hfinish
                  have hdisj' :
                      (((st2.frac > 0 ∨ hasExp = true) ∧
                        st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
                        (-22 : Int) ≤ expI - (st2.frac : Int) ∧
                        expI - (st2.frac : Int) ≤ (22 : Int)) ∨
                       (¬ (st2.frac > 0 ∨ hasExp = true) ∧
                        st2.overflow = false ∧
                        (neg = true → st2.mant ≤ 2 ^ 63))) := by
                    rcases hdisj with
                      ⟨hfl, hovf, hbig, hnd, hlo, hhi⟩ |
                      ⟨hnfl, hovf, himp⟩
                    · exact Or.inl ⟨hfl, hovf, hbig, hnd, hlo, hhi⟩
                    · refine Or.inr ⟨hnfl, hovf, ?_⟩
                      intro hnt
                      apply himp
                      simpa [neg] using hnt
                  exact ⟨(bs.drop start).take (j3 - start),
                    neg, j0, c0, st1, j1, st2, j2, j3, expI, big, hasExp,
                    hv, rfl, rfl, hc0, hint, hfrac, hexp, rfl, hj, hrunend,
                    hdisj'⟩

/-! ## Number scan decomposition into lexeme digit segments -/

private theorem list_append_cancel_right_l {α : Type} {l1 l2 r : List α}
    (h : l1 ++ r = l2 ++ r) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons b bs =>
          simp only [List.nil_append, List.cons_append] at h
          have hl := congrArg List.length h
          simp only [List.length_cons, List.length_append] at hl
          omega
  | cons a as ih =>
      cases l2 with
      | nil =>
          simp only [List.nil_append, List.cons_append] at h
          have hl := congrArg List.length h
          simp only [List.length_cons, List.length_append] at hl
          omega
      | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨heq, htail⟩ := h
          rw [heq, ih htail]

private theorem list_takeWhile_eq_take_length {α : Type} (p : α → Bool)
    (l : List α) :
    l.takeWhile p = l.take (l.takeWhile p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases ha : p a = true
      · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons]
        rw [List.take_succ_cons, ← ih]
      · have haf : p a = false := by cases h : p a <;> simp_all
        simp [List.takeWhile_cons, haf]

private theorem list_takeWhile_append_drop {α : Type} (p : α → Bool)
    (l : List α) :
    l.takeWhile p ++ l.drop (l.takeWhile p).length = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases ha : p a = true
      · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons]
        rw [List.drop_succ_cons, List.cons_append, ih]
      · have haf : p a = false := by cases h : p a <;> simp_all
        simp [List.takeWhile_cons, haf]

private def tinyNumInitState : NumState :=
  { mant := 0, nd := 0, overflow := false, frac := 0 }

private theorem tinyIntScan_decomp
    {bs : Bytes} {j0 : Nat} {c0 : UInt8} {st1 : NumState} {j1 : Nat}
    (hc0 : bs[j0]? = some c0)
    (hint : tinyIntScan bs j0 c0 = some (st1, j1)) :
    ∃ intD : List UInt8,
      intD ≠ [] ∧
      (∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      j1 = j0 + intD.length ∧
      (bs.drop j0).toList = intD ++ (bs.drop j1).toList ∧
      (st1.overflow = false →
        st1.mant = decimalDigitsValue intD ∧
        st1.nd = intD.length ∧
        st1.frac = 0) := by
  rcases tinyIntScan_some hint with ⟨h0, hst, hj1⟩ | ⟨hlo, hhi, hscan⟩
  · have hc030 : bs[j0]? = some 0x30 := by rwa [h0] at hc0
    refine ⟨[0x30], by simp, ?_, ?_, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      decide
    · subst hst; subst hj1; simp
    · subst hst; subst hj1
      have hdrop := ByteString.drop_eq_getElem_cons hc030
      rw [hdrop, ByteString.toList_cons]
      simp
    · intro hov
      subst hst
      refine ⟨?_, ?_, rfl⟩
      · simp [decimalDigitsValue_eq_foldl']
      · simp
  · let l := (bs.drop j0).toList
    let intD := l.takeWhile isDigit
    have hgo : scanMantGo j0 tinyNumInitState l = (st1, j1) := by
      simpa [l, scanMant, tinyNumInitState] using hscan
    have hgo' := scanMantGo_eq_takeWhile' l j0 tinyNumInitState
    rw [hgo] at hgo'
    have hj1 : j1 = j0 + intD.length := by
      have := congrArg Prod.snd hgo'
      simpa [intD] using this
    have hst1eq : st1 =
        intD.foldl (fun s b => stepMant s (b.toNat - 0x30)) tinyNumInitState := by
      have := congrArg Prod.fst hgo'
      simpa [intD] using this
    have hhead : l.head? = some c0 := drop_toList_head? hc0
    have hdigit : isDigit c0 = true := by
      unfold isDigit
      rw [Bool.and_eq_true]
      constructor
      · have h30 : (0x30 : UInt8) ≤ c0 := by
          have h := UInt8.le_iff_toNat_le.mp hlo
          rw [UInt8.le_iff_toNat_le]
          simp at h ⊢
          omega
        exact decide_eq_true h30
      · exact decide_eq_true hhi
    have hpos : 0 < intD.length :=
      takeWhile_length_pos_of_head (p := isDigit) hhead hdigit
    have htake : ((bs.drop j0).take intD.length).toList = intD := by
      rw [ByteString.toList_take]
      change l.take (l.takeWhile isDigit).length = l.takeWhile isDigit
      exact (list_takeWhile_eq_take_length isDigit l).symm
    have hsplit : (bs.drop j0).toList = intD ++ (bs.drop j1).toList := by
      have h0 := toList_drop_split bs j0 intD.length
      rw [htake] at h0
      rw [← hj1] at h0
      exact h0.symm
    refine ⟨intD, ?_, takeWhile_isDigit_bounds l, hj1, hsplit, ?_⟩
    · intro hnil
      rw [hnil] at hpos
      simp at hpos
    · intro hov
      have hovFold : (intD.foldl
          (fun s b => stepMant s (b.toNat - 0x30)) tinyNumInitState).overflow =
            false := by
        rw [← hst1eq]
        exact hov
      refine ⟨?_, ?_, ?_⟩
      · rw [hst1eq, foldl_stepMant_mant_eq intD tinyNumInitState hovFold]
        rw [decimalDigitsValue_eq_foldl']
        rfl
      · rw [hst1eq, fold_stepMant_nd intD tinyNumInitState]
        simp [tinyNumInitState]
      · rw [hst1eq, fold_stepMant_frac intD tinyNumInitState]
        simp [tinyNumInitState]

private theorem tinyFracScan_decomp
    {bs : Bytes} {j1 : Nat} {st1 st2 : NumState} {j2 : Nat}
    (hfrac : tinyFracScan bs st1 j1 = some (st2, j2))
    (hov2 : st2.overflow = false) :
    ∃ (fracD : List UInt8) (hasDot : Bool),
      (∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      (hasDot = false → fracD = []) ∧
      (hasDot = true → fracD ≠ []) ∧
      j2 = (if hasDot then j1 + 1 + fracD.length else j1) ∧
      (bs.drop j1).toList =
        (if hasDot then (0x2E :: fracD) else []) ++ (bs.drop j2).toList ∧
      st1.overflow = false ∧
      st2.mant = fracD.foldl (fun a b => a * 10 + (b.toNat - 0x30)) st1.mant ∧
      st2.nd = st1.nd + fracD.length ∧
      st2.frac = st1.frac + fracD.length := by
  rcases tinyFracScan_some hfrac with
    ⟨hndot, hst, hj⟩ | ⟨b, hj1lt, hdot, hi1lt, hnext, hdigit, hscan⟩
  · subst st2
    subst j2
    exact ⟨[], false, by intro x hx; simp at hx, by simp, by simp,
      by simp, by simp, hov2, by simp, by simp, by simp⟩
  · let k := j1 + 1
    let fracD := ((bs.drop k).toList).takeWhile isDigit
    have hscanGo : scanFracGo k st1 (bs.drop k).toList = (st2, j2) := by
      simpa [scanFrac, k] using hscan
    have hgo := scanFracGo_eq_takeWhile' (bs.drop k).toList k st1
    rw [hscanGo] at hgo
    have hj2 : j2 = j1 + 1 + fracD.length := by
      have := congrArg Prod.snd hgo
      simpa [fracD, k, Nat.add_assoc] using this
    have hst2eq : fracD.foldl (fun s b => stepFrac s (b.toNat - 0x30)) st1 = st2 := by
      have := congrArg Prod.fst hgo
      simpa [fracD, k] using this.symm
    have hovFold : (fracD.foldl
        (fun s b => stepFrac s (b.toNat - 0x30)) st1).overflow = false := by
      rw [hst2eq]
      exact hov2
    have hst1ov : st1.overflow = false := by
      cases h : st1.overflow with
      | false => rfl
      | true =>
          have := foldl_stepFrac_overflow_true fracD st1 h
          rw [this] at hovFold
          cases hovFold
    have hmant : st2.mant =
        fracD.foldl (fun a b => a * 10 + (b.toNat - 0x30)) st1.mant := by
      rw [← hst2eq]
      exact foldl_stepFrac_mant_eq fracD st1 hovFold
    have hnd : st2.nd = st1.nd + fracD.length := by
      rw [← hst2eq]
      exact fold_stepFrac_nd fracD st1
    have hfr : st2.frac = st1.frac + fracD.length := by
      rw [← hst2eq]
      exact fold_stepFrac_frac fracD st1
    have hhead : ((bs.drop k).toList).head? = some b := drop_toList_head? hnext
    have hpos : 0 < fracD.length :=
      takeWhile_length_pos_of_head (p := isDigit) hhead hdigit
    have hne : fracD ≠ [] := by
      intro hnil
      rw [hnil] at hpos
      simp at hpos
    have htake : ((bs.drop k).take fracD.length).toList = fracD := by
      rw [ByteString.toList_take]
      change ((bs.drop k).toList).take
          (((bs.drop k).toList).takeWhile isDigit).length =
        ((bs.drop k).toList).takeWhile isDigit
      exact (list_takeWhile_eq_take_length isDigit
        ((bs.drop k).toList)).symm
    have hsplitFrac : (bs.drop k).toList = fracD ++ (bs.drop j2).toList := by
      have h0 := toList_drop_split bs k fracD.length
      rw [htake] at h0
      have hkidx : k + fracD.length = j2 := by
        rw [hj2]
      rw [hkidx] at h0
      exact h0.symm
    have hsplitDot : (bs.drop j1).toList =
        (if true then (0x2E :: fracD) else []) ++ (bs.drop j2).toList := by
      rw [if_pos rfl]
      rw [ByteString.drop_eq_getElem_cons hdot, ByteString.toList_cons]
      rw [show (0x2E :: fracD) ++ (bs.drop j2).toList =
        List.cons 0x2E (fracD ++ (bs.drop j2).toList) from rfl]
      rw [hsplitFrac]
    refine ⟨fracD, true, takeWhile_isDigit_bounds ((bs.drop k).toList),
      by simp, by intro _; exact hne, by simp [hj2, k, Nat.add_assoc],
      hsplitDot, hst1ov, hmant, hnd, hfr⟩

private theorem tinyExpSignValue_eq (opt : Option UInt8) (v : Nat) :
    (if opt = some 0x2D then (-1 : Int) else 1) * Int.ofNat v =
      tinyExpSignValue opt v := by
  cases opt with
  | none => simp [tinyExpSignValue]
  | some c =>
      by_cases hc : c = 0x2D
      · simp [tinyExpSignValue, hc]
      · simp [tinyExpSignValue, hc]

private theorem tinyExpScan_decomp_noexp
    {bs : Bytes} {j2 j3 : Nat} {expI : Int} {big : Bool}
    (hexp : tinyExpScan bs j2 = some (j3, expI, big, false)) :
    j3 = j2 ∧ expI = 0 ∧ big = false ∧
      (bs.drop j2).toList = ([] : List UInt8) ++ (bs.drop j3).toList := by
  rcases tinyExpScan_some hexp with
    ⟨hno, hj3, hexpI, hbig, hhas⟩ |
    ⟨e, b, k0, k, eRes, esign, hj2lt, hbj, he, hk0, hesign, hk, hklt,
      hbk, hdig, hgo, hhas, hexpIeq⟩
  · exact ⟨hj3, hexpI, hbig, by simp [hj3]⟩
  · cases hhas

private theorem tinyExpScan_decomp_exp
    {bs : Bytes} {j2 j3 : Nat} {expI : Int} {big : Bool}
    (hexp : tinyExpScan bs j2 = some (j3, expI, big, true))
    (hbig : big = false) :
    ∃ (expD : List UInt8) (eChar : UInt8) (esignOpt : Option UInt8),
      (eChar = 0x65 ∨ eChar = 0x45) ∧
      expD ≠ [] ∧
      (∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      j2 ≤ j3 ∧
      esignOpt = bs[j2 + 1]? ∧
      expI = tinyExpSignValue esignOpt (decimalDigitsValue expD) ∧
      j3 = j2 + (eChar :: (tinyExpSignBytes esignOpt ++ expD)).length ∧
      (bs.drop j2).toList =
        (eChar :: (tinyExpSignBytes esignOpt ++ expD)) ++ (bs.drop j3).toList := by
  rcases tinyExpScan_some hexp with
    ⟨hno, hj3, hexpI, hbigF, hhas⟩ |
    ⟨e, b, k0, k, eRes, esign, hj2lt, hbj, he, hk0, hesign, hk, hklt,
      hbk, hdig, hgo, hhas, hexpIeq⟩
  · cases hhas
  · let expD := ((bs.drop k).toList).takeWhile isDigit
    have hgo' : scanExpGo k 0 false (bs.drop k).toList = (eRes, false, j3) := by
      rw [hgo, hbig]
    have hfalse : (scanExpGo k 0 false (bs.drop k).toList).2.1 = false := by
      rw [hgo']
    have hval := scanExpGo_value_false (bs.drop k).toList k 0 hfalse
    rw [hgo'] at hval
    have hval' : eRes = decimalDigitsValue expD := by
      rw [decimalDigitsValue_eq_foldl']
      simpa [expD] using hval
    have hj3k : j3 = k + expD.length := by
      have hc := scanExpGo_cursor (bs.drop k).toList k 0 false
      rw [hgo'] at hc
      simpa [expD] using hc
    have hhead : ((bs.drop k).toList).head? = some b := drop_toList_head? hbk
    have hpos : 0 < expD.length :=
      takeWhile_length_pos_of_head (p := isDigit) hhead hdig
    have htake : ((bs.drop k).take expD.length).toList = expD := by
      rw [ByteString.toList_take]
      change ((bs.drop k).toList).take
          (((bs.drop k).toList).takeWhile isDigit).length =
        ((bs.drop k).toList).takeWhile isDigit
      exact (list_takeWhile_eq_take_length isDigit
        ((bs.drop k).toList)).symm
    have hsplitK : (bs.drop k).toList = expD ++ (bs.drop j3).toList := by
      have h0 := toList_drop_split bs k expD.length
      rw [htake] at h0
      rw [← hj3k] at h0
      exact h0.symm
    have hdropJ2 : (bs.drop j2).toList = e :: (bs.drop k0).toList := by
      rw [ByteString.drop_eq_getElem_cons hbj, ByteString.toList_cons,
        ← hk0]
    let esignOpt : Option UInt8 := bs[k0]?
    have hesignOpt : esignOpt = bs[j2 + 1]? := by
      simp [esignOpt, hk0]
    have hsignInt : esign = (if esignOpt = some 0x2D then (-1 : Int) else 1) := by
      simp [esignOpt, hesign]
    have hexpI : expI = tinyExpSignValue esignOpt (decimalDigitsValue expD) := by
      have h1 : expI = esign * Int.ofNat eRes := by
        rw [hexpIeq, hbig]
        simp
      rw [h1, hsignInt, ← hval']
      exact tinyExpSignValue_eq esignOpt eRes
    have htail : (bs.drop j2).toList =
        (e :: (tinyExpSignBytes esignOpt ++ expD)) ++ (bs.drop j3).toList := by
      cases hs : bs[k0]? with
      | none =>
          have hk0eq : k = k0 := by
            rw [hk]
            simp [hs]
          rw [hk0eq] at hbk
          rw [hs] at hbk
          cases hbk
      | some c =>
          by_cases hc2d : c = 0x2D
          · subst c
            have hkeq : k = k0 + 1 := by
              rw [hk]
              simp [hs]
            have hdropK0 : (bs.drop k0).toList = 0x2D :: (bs.drop k).toList := by
              rw [ByteString.drop_eq_getElem_cons hs, ByteString.toList_cons, hkeq]
            rw [hdropJ2, hdropK0, hsplitK]
            simp [esignOpt, hs, tinyExpSignBytes]
          · by_cases hc2b : c = 0x2B
            · subst c
              have hkeq : k = k0 + 1 := by
                rw [hk]
                simp [hs]
              have hdropK0 : (bs.drop k0).toList = 0x2B :: (bs.drop k).toList := by
                rw [ByteString.drop_eq_getElem_cons hs, ByteString.toList_cons, hkeq]
              rw [hdropJ2, hdropK0, hsplitK]
              simp [esignOpt, hs, hc2d, tinyExpSignBytes]
            · have hkeq : k = k0 := by
                rw [hk]
                simp [hs, hc2d, hc2b]
              have hdropK0 : (bs.drop k0).toList = (bs.drop k).toList := by
                rw [hkeq]
              rw [hdropJ2, hdropK0, hsplitK]
              simp [esignOpt, hs, hc2d, hc2b, tinyExpSignBytes]
    have hkge : k0 ≤ k := by
      rw [hk]
      by_cases hc : (bs[k0]? = some 0x2B ∨ bs[k0]? = some 0x2D)
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        omega
    have hj2lej3 : j2 ≤ j3 := by
      rw [hj3k]
      omega
    have hj3rel :
        j3 = j2 + (e :: (tinyExpSignBytes esignOpt ++ expD)).length := by
      cases hs : bs[k0]? with
      | none =>
          have hk0eq : k = k0 := by
            rw [hk]
            simp [hs]
          rw [hk0eq] at hbk
          rw [hs] at hbk
          cases hbk
      | some c =>
          by_cases hc2d : c = 0x2D
          · subst c
            have hkeq : k = k0 + 1 := by
              rw [hk]
              simp [hs]
            rw [hj3k, hkeq, hk0]
            simp [esignOpt, hs, tinyExpSignBytes, Nat.add_assoc] <;> omega
          · by_cases hc2b : c = 0x2B
            · subst c
              have hkeq : k = k0 + 1 := by
                rw [hk]
                simp [hs]
              rw [hj3k, hkeq, hk0]
              simp [esignOpt, hs, hc2d, tinyExpSignBytes, Nat.add_assoc] <;> omega
            · have hkeq : k = k0 := by
                rw [hk]
                simp [hs, hc2d, hc2b]
              rw [hj3k, hkeq, hk0]
              simp [esignOpt, hs, hc2d, hc2b, tinyExpSignBytes,
                Nat.add_assoc] <;> omega
    refine ⟨expD, e, esignOpt, he, ?_, takeWhile_isDigit_bounds ((bs.drop k).toList),
      hj2lej3, hesignOpt, hexpI, hj3rel, ?_⟩
    · intro hnil
      rw [hnil] at hpos
      simp at hpos
    · simpa [List.cons_append] using htail

private theorem tinyNumber_lex_decomp
    {bs : Bytes} {start : Nat} {lex : Bytes}
    {neg : Bool} {j0 : Nat} {c0 : UInt8} {st1 : NumState} {j1 : Nat}
    {st2 : NumState} {j2 : Nat} {j3 : Nat} {expI : Int}
    {big hasExp : Bool}
    (hneg : neg = decide (bs[start]? = some 0x2D))
    (hj0 : j0 = (if neg then start + 1 else start))
    (hc0 : bs[j0]? = some c0)
    (hint : tinyIntScan bs j0 c0 = some (st1, j1))
    (hfrac : tinyFracScan bs st1 j1 = some (st2, j2))
    (hexp : tinyExpScan bs j2 = some (j3, expI, big, hasExp))
    (hlex : lex = (bs.drop start).take (j3 - start))
    (hovers : st2.overflow = false)
    (hbig_of_exp : hasExp = true → big = false)
    (hbound : bs.length ≤ tinyBoundBytes) :
    ∃ (intD fracD expD : List UInt8) (hasDot : Bool)
      (eChar : UInt8) (esignOpt : Option UInt8),
      intD ≠ [] ∧
      (∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      (∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      (∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
      (hasDot = false → fracD = []) ∧
      (hasDot = true → fracD ≠ []) ∧
      (hasExp = false → expD = [] ∧ esignOpt = none ∧ eChar = 0x65) ∧
      (hasExp = true →
        (eChar = 0x65 ∨ eChar = 0x45) ∧ expD ≠ [] ∧
          esignOpt = bs[j2 + 1]?) ∧
      lex.toList =
        tinyNumLexList neg hasDot hasExp eChar esignOpt intD fracD expD ∧
      lex ≠ ByteString.empty ∧
      j3 ≤ bs.length ∧
      st2.mant = tinyNumMant intD fracD ∧
      st2.frac = fracD.length ∧
      st2.nd = intD.length + fracD.length ∧
      intD.length ≤ maxDecimalDigits ∧
      expI = (if hasExp = true then
        tinyExpSignValue esignOpt (decimalDigitsValue expD) else 0) ∧
      st2.overflow = false := by
  obtain ⟨intD, hintNe, hintDig, hintJ1, hintSplit, hintImp⟩ :=
    tinyIntScan_decomp hc0 hint
  obtain ⟨fracD, hasDot, hfracDig, hfracNil, hfracNe, hfracJ2, hfracSplit,
    hst1ov, hfracMant, hfracNd, hfracFrac⟩ :=
    tinyFracScan_decomp hfrac hovers
  obtain ⟨hintMant, hintNd, hintFrac⟩ := hintImp hst1ov
  have hExpPack :
      ∃ (expD : List UInt8) (eChar : UInt8) (esignOpt : Option UInt8),
        (∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39) ∧
        (hasExp = false → expD = [] ∧ esignOpt = none ∧ eChar = 0x65) ∧
        (hasExp = true →
          (eChar = 0x65 ∨ eChar = 0x45) ∧ expD ≠ [] ∧
            esignOpt = bs[j2 + 1]?) ∧
        j2 ≤ j3 ∧
        j3 = (if hasExp = true then
          j2 + (eChar :: (tinyExpSignBytes esignOpt ++ expD)).length else j2) ∧
        (bs.drop j2).toList =
          (if hasExp = true then
            (eChar :: (tinyExpSignBytes esignOpt ++ expD)) else []) ++
            (bs.drop j3).toList ∧
        expI = (if hasExp = true then
          tinyExpSignValue esignOpt (decimalDigitsValue expD) else 0) := by
    by_cases hhasT : hasExp = true
    · have hbigF : big = false := hbig_of_exp hhasT
      have hexpT : tinyExpScan bs j2 = some (j3, expI, big, true) := by
        simpa [hhasT] using hexp
      obtain ⟨expD, eChar, esignOpt, heChar, hne, hdig, hj2le, hesignOpt,
        hexpI, hj3rel, hsplitE⟩ := tinyExpScan_decomp_exp hexpT hbigF
      refine ⟨expD, eChar, esignOpt, hdig, ?_, ?_, hj2le, ?_, ?_, ?_⟩
      · intro hf
        rw [hhasT] at hf
        cases hf
      · intro _
        exact ⟨heChar, hne, hesignOpt⟩
      · simpa [hhasT] using hj3rel
      · simpa [hhasT] using hsplitE
      · simpa [hhasT] using hexpI
    · have hhasF : hasExp = false := by cases hasExp <;> simp_all
      have hexpF : tinyExpScan bs j2 = some (j3, expI, big, false) := by
        simpa [hhasF] using hexp
      obtain ⟨hj3eq, hexpI0, hbigF, hsplitE⟩ :=
        tinyExpScan_decomp_noexp hexpF
      refine ⟨[], 0x65, none, by simp, ?_, ?_, by omega, ?_, ?_, ?_⟩
      · intro _
        exact ⟨rfl, rfl, rfl⟩
      · intro h
        rw [hhasF] at h
        cases h
      · simpa [hhasF] using hj3eq
      · simpa [hhasF] using hsplitE
      · simpa [hhasF] using hexpI0
  obtain ⟨expD, eChar, esignOpt, hExpDig, hExpFalse, hExpTrue, hj2lej3,
    hExpJ3, hExpSplit, hExpI⟩ := hExpPack
  have hj0ge : start ≤ j0 := by
    by_cases hb : neg = true
    · rw [hj0, hb]
      simp
    · have hbf : neg = false := by cases neg <;> simp_all
      rw [hj0, hbf]
      simp
  have hj0lt : j0 < bs.length := (ByteString.getElem?_eq_some_iff.mp hc0).1
  have hintLenLe : intD.length ≤ bs.length := by
    have hlen := congrArg List.length hintSplit
    have h0 : (bs.drop j0).toList.length = bs.length - j0 :=
      toList_drop_length_eq bs j0 (Nat.le_of_lt hj0lt)
    rw [h0, List.length_append] at hlen
    omega
  have hj1lej2 : j1 ≤ j2 := by
    by_cases hd : hasDot = true
    · rw [hfracJ2, hd]
      simp
      omega
    · have hdf : hasDot = false := by cases hasDot <;> simp_all
      rw [hfracJ2, hdf]
      simp
  have hstart_le : start ≤ j3 := by
    have h1 : j0 < j1 := by
      have hne := hintNe
      have hpos : 0 < intD.length := by
        cases intD with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      rw [hintJ1]
      omega
    omega
  have hsignSplit : (bs.drop start).toList =
      (if neg = true then [0x2D] else []) ++ (bs.drop j0).toList := by
    by_cases hb : neg = true
    · have hdec : decide (bs[start]? = some 0x2D) = true := by
        rw [← hneg]
        exact hb
      have hP : bs[start]? = some 0x2D := of_decide_eq_true hdec
      have hj0eq : j0 = start + 1 := by
        rw [hj0, hb]
        rfl
      rw [if_pos hb]
      rw [ByteString.drop_eq_getElem_cons hP, ByteString.toList_cons]
      rw [hj0eq]
      simp
    · have hbf : neg = false := by cases neg <;> simp_all
      have hj0eq : j0 = start := by
        rw [hj0, hbf]
        rfl
      rw [hbf, hj0eq]
      simp
  have hExpSplit' : (bs.drop j2).toList =
      (if hasExp = true then
        (eChar :: (tinyExpSignBytes esignOpt ++ expD)) else []) ++
        (bs.drop j3).toList := hExpSplit
  have hdecomp : (bs.drop start).toList =
      tinyNumLexList neg hasDot hasExp eChar esignOpt intD fracD expD ++
        (bs.drop j3).toList := by
    rw [hsignSplit, hintSplit, hfracSplit, hExpSplit']
    simp only [tinyNumLexList, List.append_assoc, List.nil_append]
  have hlexSplit := toList_drop_split bs start (j3 - start)
  have hsub : start + (j3 - start) = j3 := by omega
  rw [hsub, ← hlex, hdecomp] at hlexSplit
  have hlexList := list_append_cancel_right_l hlexSplit
  have hlexList_ne :
      tinyNumLexList neg hasDot hasExp eChar esignOpt intD fracD expD ≠ [] := by
    let s := if neg = true then ([0x2D] : List UInt8) else []
    let f := if hasDot = true then (0x2E :: fracD : List UInt8) else []
    let e := if hasExp = true then
      (eChar :: (tinyExpSignBytes esignOpt ++ expD) : List UInt8) else []
    have hform : tinyNumLexList neg hasDot hasExp eChar esignOpt intD fracD expD =
        s ++ intD ++ f ++ e := by
      simp [tinyNumLexList, s, f, e, List.append_assoc]
    have hlen : intD.length ≤
        (tinyNumLexList neg hasDot hasExp eChar esignOpt intD fracD expD).length := by
      rw [hform]
      simp only [List.append_assoc, List.length_append]
      omega
    intro hnil
    have hlenpos : 0 < intD.length := by
      cases intD with
      | nil => exact absurd rfl hintNe
      | cons _ _ => simp
    rw [hnil, List.length_nil] at hlen
    omega
  have hlexNe : lex ≠ ByteString.empty := by
    intro hnil
    apply hlexList_ne
    rw [← hlexList, hnil]
    simp [ByteString.toList_empty]
  have hsize : ByteString.length bs = ByteArray.size bs :=
    ByteString.length_eq_size bs
  have hj1le : j1 ≤ bs.length := by
    have hlen := congrArg List.length hintSplit
    rw [List.length_append] at hlen
    rw [toList_drop_length_any bs j0, toList_drop_length_any bs j1] at hlen
    omega
  have hj2le : j2 ≤ bs.length := by
    have hlen := congrArg List.length hfracSplit
    rw [List.length_append] at hlen
    rw [toList_drop_length_any bs j1, toList_drop_length_any bs j2] at hlen
    by_cases hd : hasDot = true
    · rw [hd] at hlen hfracJ2
      simp at hlen hfracJ2
      omega
    · have hdf : hasDot = false := by cases hasDot <;> simp_all
      rw [hdf] at hlen hfracJ2
      simp at hlen hfracJ2
      omega
  have hj3le : j3 ≤ bs.length := by
    have hlen := congrArg List.length hExpSplit
    rw [List.length_append] at hlen
    rw [toList_drop_length_any bs j2, toList_drop_length_any bs j3] at hlen
    by_cases hh : hasExp = true
    · rw [hh] at hlen hExpJ3
      simp at hlen hExpJ3
      omega
    · have hhf : hasExp = false := by cases hasExp <;> simp_all
      rw [hhf] at hlen hExpJ3
      simp at hlen hExpJ3
      omega
  have hintLenMax : intD.length ≤ maxDecimalDigits := by
    have hbound' : bs.length ≤ 64 := by simpa [tinyBoundBytes_eq] using hbound
    unfold maxDecimalDigits
    omega
  have hmant : st2.mant = tinyNumMant intD fracD := by
    rw [hfracMant, digitFold_shift, ← decimalDigitsValue_eq_foldl', hintMant]
    unfold tinyNumMant
    rw [Nat.add_comm]
  have hfracEqLen : st2.frac = fracD.length := by
    rw [hfracFrac, hintFrac]
    simp
  have hndEq : st2.nd = intD.length + fracD.length := by
    rw [hfracNd, hintNd]
  have hexpI' : expI = (if hasExp = true then
      tinyExpSignValue esignOpt (decimalDigitsValue expD) else 0) := hExpI
  refine ⟨intD, fracD, expD, hasDot, eChar, esignOpt, hintNe, hintDig,
    hfracDig, hExpDig, hfracNil, hfracNe, hExpFalse, hExpTrue, hlexList,
    hlexNe, hj3le, hmant, hfracEqLen, hndEq, hintLenMax, hexpI', hovers⟩

/-! ## Tiny number constructor denotation helpers -/

private theorem tinyKeyInvariant_advance {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (h : TinyKeyInvariant S m0 ks) {i' : Nat}
    (hle : i' ≤ ks.st.cur.n) :
    TinyKeyInvariant S m0
      { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } } := by
  refine ⟨h.tiny.cursorPos hle, ?_, ?_⟩
  · simpa using h.cache
  · intro x
    simpa using h.combined x

private theorem tinyPow10At_eq_pow10 {e : Nat} (he : e < 23) :
    tinyPow10At e = some (pow10 e) := by
  rw [tinyPow10At_of_lt he]
  rfl

private theorem tinyFloat_ofBits_tinyBitsInt (f : Float) :
    Float.ofBits (UInt64.ofNat (tinyFloatBitsInt f).toNat) = f := by
  unfold tinyFloatBitsInt
  simp only [Int.toNat_natCast, UInt64.ofNat_toNat]
  rcases f with ⟨m⟩
  show Float.ofModel (Float.Model.ofBits m.toBits) = Float.ofModel m
  congr 1
  show Float.Model.ofBits m.toBits = m
  unfold Float.Model.ofBits
  change Float.Model.pack m.unpack = m
  exact Zjson.Python.FloatGlue.model_pack_unpack m

private theorem float_ofBits_toBits (f : Float) :
    Float.ofBits (Float.toBits f) = f := by
  have h := tinyFloat_ofBits_tinyBitsInt f
  unfold tinyFloatBitsInt at h
  have hcast : ((Float.toBits f).toNat : Int).toNat = (Float.toBits f).toNat := by
    simp
  rw [hcast] at h
  have hu : UInt64.ofNat (Float.toBits f).toNat = Float.toBits f := by
    simp
  rw [hu] at h
  exact h

private theorem tinyNewFloat_ok {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (v : Float)
    {k : ObjId} {ks' : TinyKeyClientState}
    (heq : ops.newFloat ks (tinyFloatBitsInt v) = (.ok k, ks')) :
    TinyConstructorOkFrame S m0 ks ks' k ∧
      CellIs ks'.st.inv k (.float v) := by
  obtain ⟨hframe, hden⟩ := hspec.newFloat_ok hkey heq
  obtain ⟨-, hshape⟩ := newFloat_denotation_multiSafe hkey.tiny.multiSafe hden
  rcases hshape with ⟨o, hr, hcell, -⟩ | ⟨hr, -⟩
  · have hko : k = o := by
      cases hr
      rfl
    subst o
    refine ⟨hframe, ?_⟩
    have hcell' : CellIs ks'.st.inv k
        (.float (Float.ofBits (UInt64.ofNat (tinyFloatBitsInt v).toNat))) := hcell
    rw [tinyFloat_ofBits_tinyBitsInt v] at hcell'
    exact hcell'
  · cases hr

private theorem tinyNewSigned_ok {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (v : Int)
    {k : ObjId} {ks' : TinyKeyClientState}
    (heq : ops.newSigned ks v = (.ok k, ks')) :
    TinyConstructorOkFrame S m0 ks ks' k ∧
      CellIs ks'.st.inv k (.int (PyLong.ofInt v)) := by
  obtain ⟨hframe, hden⟩ := hspec.newSigned_ok hkey heq
  obtain ⟨-, hshape⟩ := newSigned_denotation_multiSafe hkey.tiny.multiSafe hden
  rcases hshape with ⟨o, hr, hcell, -⟩ | ⟨hr, -⟩
  · have hko : k = o := by
      cases hr
      rfl
    subst o
    exact ⟨hframe, hcell⟩
  · cases hr

private theorem tinyNewUnsigned_ok {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (v : Nat)
    {k : ObjId} {ks' : TinyKeyClientState}
    (heq : ops.newUnsigned ks v = (.ok k, ks')) :
    TinyConstructorOkFrame S m0 ks ks' k ∧
      CellIs ks'.st.inv k (.int (PyLong.ofNat v)) := by
  obtain ⟨hframe, hden⟩ := hspec.newUnsigned_ok hkey heq
  obtain ⟨-, hshape⟩ := newUnsigned_denotation_multiSafe hkey.tiny.multiSafe hden
  rcases hshape with ⟨o, hr, hcell, -⟩ | ⟨hr, -⟩
  · have hko : k = o := by
      cases hr
      rfl
    subst o
    refine ⟨hframe, ?_⟩
    simpa using hcell
  · cases hr

private theorem tinyNumberFinish_runEnd_ok
    {ks : TinyKeyClientState} {bs : Bytes} {j3 : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hrunend : j3 ≥ bs.length ∨
      ∃ b : UInt8, bs[j3]? = some b ∧ isRunEnd b = true) :
    ¬ (j3 < ks.st.cur.n ∧ tinyIsRunEnd (ks.st.cur.bytes j3) = false) := by
  intro h
  rcases hrunend with hge | ⟨b, hbj, hrend⟩
  · have := h.1
    rw [hn] at this
    omega
  · have hbyte : ks.st.cur.bytes j3 = b := by
      rw [hbytes]
      exact tinyByteAt_eq_of_getElem? hbj
    have ht : tinyIsRunEnd (ks.st.cur.bytes j3) = true := by
      rw [hbyte]
      exact hrend
    rw [ht] at h
    cases h.2

private theorem shippedTinyValueOps_newFloat (ks : TinyKeyClientState) (bits : Int) :
    shippedTinyValueOps.newFloat ks bits =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
         inv := ks.st.inv.alloc (freshObjId ks.st.inv)
           (.float (Float.ofBits (UInt64.ofNat bits.toNat))) } }) := by
  rfl

private theorem shippedTinyValueOps_newSigned (ks : TinyKeyClientState) (v : Int) :
    shippedTinyValueOps.newSigned ks v =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
         inv := ks.st.inv.alloc (freshObjId ks.st.inv) (.int (PyLong.ofInt v)) } }) := by
  rfl

private theorem shippedTinyValueOps_newUnsigned (ks : TinyKeyClientState) (v : Nat) :
    shippedTinyValueOps.newUnsigned ks v =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
         inv := ks.st.inv.alloc (freshObjId ks.st.inv) (.int (PyLong.ofNat v)) } }) := by
  rfl

private theorem tinyFloatFinish_vOpt_eq (m : Nat) (e : Int)
    (hm : m < 2 ^ 53) (hlo : (-22 : Int) ≤ e) (hhi : e ≤ (22 : Int)) :
    (if e > 0 then
       (tinyPow10At e.toNat).map (fun p => Float.mul (Float.ofNat m) p)
     else if e < 0 then
       (tinyPow10At (-e).toNat).map (fun p => Float.div (Float.ofNat m) p)
     else some (Float.ofNat m)) =
      some (Float.ofModel (Float.Model.ofScientific m e)) := by
  have h := float_ofNat_pow10_scientific_eq m e hm hlo hhi
  by_cases hp : e > 0
  · have hlt : e.toNat < 23 := by
      have : e.toNat ≤ 22 := Int.ofNat_le.mp (by omega)
      omega
    rw [if_pos hp, tinyPow10At_eq_pow10 hlt]
    simp only [Option.map_some]
    rw [if_pos hp] at h
    exact h
  · rw [if_neg hp]
    by_cases hn : e < 0
    · have hlt : (-e).toNat < 23 := by
        have : (-e).toNat ≤ 22 := Int.ofNat_le.mp (by omega)
        omega
      rw [if_pos hn, tinyPow10At_eq_pow10 hlt]
      simp only [Option.map_some]
      rw [if_neg hp, if_pos hn] at h
      exact h
    · rw [if_neg hn]
      have he0 : e = 0 := by omega
      subst e
      rw [if_neg hp, if_neg hn] at h
      exact h

private def tinyNumFloatValue (neg : Bool) (mant frac : Nat) (expI : Int) : Float :=
  let v : Float := Float.ofModel
    (Float.Model.ofScientific mant (expI - Int.ofNat frac))
  if neg then -v else v

private theorem tinyNumberFinish_float_source
    {ks : TinyKeyClientState} {bs : Bytes} {neg : Bool}
    {j3 : Nat} {st2 : NumState} {expI : Int} {big hasExp : Bool}
    {lex : Bytes} {v : Float}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hj3le : j3 ≤ bs.length)
    (hifloat : (decide (st2.frac > 0) || hasExp) = true)
    (hfloatcond : st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
      (-22 : Int) ≤ expI - Int.ofNat st2.frac ∧
      expI - Int.ofNat st2.frac ≤ (22 : Int))
    (hmant53 : st2.mant < 2 ^ 53)
    (hrunend : j3 ≥ bs.length ∨
      ∃ b : UInt8, bs[j3]? = some b ∧ isRunEnd b = true)
    (hlexNe : lex ≠ ByteString.empty)
    (hconv : floatOfDecimalBytes (lex.toList ++ [0]) = some v)
    (hvsrc : v = tinyNumFloatValue neg st2.mant st2.frac expI) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg j3
          st2.mant st2.nd st2.frac st2.overflow expI big
          (decide (st2.frac > 0) || hasExp) = (.ok o, ks') ∧
      ks'.st.cur.i = j3 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.number lex) ∧
      TinyHeapPreserved ks ks' ∧
      ks'.kc = ks.kc ∧
      TinyResultRoot ks o := by
  have hrunOK := tinyNumberFinish_runEnd_ok hbytes hn hrunend
  let ksPos : TinyKeyClientState :=
    { ks with st := { ks.st with cur := { ks.st.cur with i := j3 } } }
  let vModel : Float := Float.ofModel
    (Float.Model.ofScientific st2.mant (expI - Int.ofNat st2.frac))
  let k := freshObjId ks.st.inv
  let ksOut : TinyKeyClientState :=
    { ks with st := { ks.st with
        cur := { ks.st.cur with i := j3 },
        inv := ks.st.inv.alloc k (.float v) } }
  have hbits : (if neg then -vModel else vModel) = v := by
    rw [hvsrc]
    unfold tinyNumFloatValue
    rfl
  have hfin : tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg j3
        st2.mant st2.nd st2.frac st2.overflow expI big
        (decide (st2.frac > 0) || hasExp) =
      tinyKeyLiftFail (shippedTinyValueOps.newFloat ksPos
        (tinyFloatBitsInt (if neg then -vModel else vModel))) := by
    unfold tinyNumberFinish
    dsimp only
    rw [if_neg hrunOK]
    rw [hifloat]
    rw [if_pos rfl]
    rw [if_pos hfloatcond]
    rw [tinyFloatFinish_vOpt_eq st2.mant (expI - Int.ofNat st2.frac)
      hmant53 hfloatcond.2.2.2.1 hfloatcond.2.2.2.2]
  have hnew : shippedTinyValueOps.newFloat ksPos
        (tinyFloatBitsInt (if neg then -vModel else vModel)) =
      (.ok k, ksOut) := by
    rw [shippedTinyValueOps_newFloat]
    simp only [ksPos, ksOut, k]
    have hobj : Float.ofBits (UInt64.ofNat
        (tinyFloatBitsInt (if neg then -vModel else vModel)).toNat) = v := by
      rw [hbits]
      exact tinyFloat_ofBits_tinyBitsInt v
    rw [hobj]
  have hsrc : tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg j3
        st2.mant st2.nd st2.frac st2.overflow expI big
        (decide (st2.frac > 0) || hasExp) = (.ok k, ksOut) := by
    rw [hfin, hnew]
    rfl
  refine ⟨k, ksOut, hsrc, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ksOut.st.cur.n = bs.length
    rw [show ksOut.st.cur.n = ks.st.cur.n from rfl, hn]
  · show ksOut.st.cur.bytes = tinyByteAt bs
    rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from rfl, hbytes]
  · unfold TinyValueDenotes
    refine ParserValueDenotes.number (o := k) (lex := lex) (py := .float v) ?_ ?_
    · unfold CellIs
      refine ⟨{ obj := .float v, refcnt := 1, immortal := false }, ?_, rfl⟩
      simpa [ksOut, k, tinyInvState] using
        heap_lookup_fresh_alloc ks.st.inv (.float v)
    · exact ParserNumberObjectDenotes.floatLexeme lex v hlexNe hconv
  · exact TinyHeapPreserved.of_alloc_fresh (.float v)
      (by simp [PyObject.children]) (by simpa [ksOut, k] using rfl) rfl
  · rfl
  · simpa [k] using tinyResultRoot_fresh ks

private theorem tinyNumberFinish_commit_signed
    {ks : TinyKeyClientState} {bs : Bytes} {j3 : Nat} {v : Int} {lex : Bytes}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hlexNe : lex ≠ ByteString.empty)
    (hparse : parseDecimalLong (lex.toList ++ [0]) = .ok v)
    (hvlo : -(Int.ofNat (2 ^ 63)) ≤ v)
    (hvhi : v < Int.ofNat (2 ^ 63)) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyKeyLiftFail (shippedTinyValueOps.newSigned
          { ks with st := { ks.st with
            cur := { ks.st.cur with i := j3 } } } v) = (.ok o, ks') ∧
      ks'.st.cur.i = j3 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.number lex) ∧
      TinyHeapPreserved ks ks' ∧
      ks'.kc = ks.kc ∧
      TinyResultRoot ks o := by
  let ksPos : TinyKeyClientState :=
    { ks with st := { ks.st with cur := { ks.st.cur with i := j3 } } }
  let k := freshObjId ks.st.inv
  let ksOut : TinyKeyClientState :=
    { ks with st := { ks.st with
        cur := { ks.st.cur with i := j3 },
        inv := ks.st.inv.alloc k (.int (PyLong.ofInt v)) } }
  have hnew : tinyKeyLiftFail (shippedTinyValueOps.newSigned ksPos v) =
      (.ok k, ksOut) := by
    rw [shippedTinyValueOps_newSigned]
    rfl
  refine ⟨k, ksOut, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ksPos] using hnew
  · show ksOut.st.cur.n = bs.length
    rw [show ksOut.st.cur.n = ks.st.cur.n from rfl, hn]
  · show ksOut.st.cur.bytes = tinyByteAt bs
    rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from rfl, hbytes]
  · unfold TinyValueDenotes
    refine ParserValueDenotes.number (o := k) (lex := lex)
      (py := .int (PyLong.ofInt v)) ?_ ?_
    · unfold CellIs
      refine ⟨{ obj := .int (PyLong.ofInt v), refcnt := 1, immortal := false },
        ?_, rfl⟩
      simpa [ksOut, k, tinyInvState] using
        heap_lookup_fresh_alloc ks.st.inv (.int (PyLong.ofInt v))
    · exact ParserNumberObjectDenotes.signed lex v hlexNe hparse ⟨hvlo, hvhi⟩
  · exact TinyHeapPreserved.of_alloc_fresh (.int (PyLong.ofInt v))
      (by simp [PyObject.children]) (by simpa [ksOut, k] using rfl) rfl
  · rfl
  · simpa [k] using tinyResultRoot_fresh ks

private theorem tinyNumberFinish_commit_unsigned
    {ks : TinyKeyClientState} {bs : Bytes} {j3 v : Nat} {lex : Bytes}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hlexNe : lex ≠ ByteString.empty)
    (hparse : parseDecimalLong (lex.toList ++ [0]) = .ok (Int.ofNat v))
    (hvge : (2 ^ 63 : Nat) ≤ v) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyKeyLiftFail (shippedTinyValueOps.newUnsigned
          { ks with st := { ks.st with
            cur := { ks.st.cur with i := j3 } } } v) = (.ok o, ks') ∧
      ks'.st.cur.i = j3 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.number lex) ∧
      TinyHeapPreserved ks ks' ∧
      ks'.kc = ks.kc ∧
      TinyResultRoot ks o := by
  let ksPos : TinyKeyClientState :=
    { ks with st := { ks.st with cur := { ks.st.cur with i := j3 } } }
  let k := freshObjId ks.st.inv
  let ksOut : TinyKeyClientState :=
    { ks with st := { ks.st with
        cur := { ks.st.cur with i := j3 },
        inv := ks.st.inv.alloc k (.int (PyLong.ofNat v)) } }
  have hnew : tinyKeyLiftFail (shippedTinyValueOps.newUnsigned ksPos v) =
      (.ok k, ksOut) := by
    rw [shippedTinyValueOps_newUnsigned]
    rfl
  refine ⟨k, ksOut, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ksPos] using hnew
  · show ksOut.st.cur.n = bs.length
    rw [show ksOut.st.cur.n = ks.st.cur.n from rfl, hn]
  · show ksOut.st.cur.bytes = tinyByteAt bs
    rw [show ksOut.st.cur.bytes = ks.st.cur.bytes from rfl, hbytes]
  · unfold TinyValueDenotes
    refine ParserValueDenotes.number (o := k) (lex := lex)
      (py := .int (PyLong.ofNat v)) ?_ ?_
    · unfold CellIs
      refine ⟨{ obj := .int (PyLong.ofNat v), refcnt := 1, immortal := false },
        ?_, rfl⟩
      simpa [ksOut, k, tinyInvState] using
        heap_lookup_fresh_alloc ks.st.inv (.int (PyLong.ofNat v))
    · exact ParserNumberObjectDenotes.unsigned lex v hlexNe hparse hvge
  · exact TinyHeapPreserved.of_alloc_fresh (.int (PyLong.ofNat v))
      (by simp [PyObject.children]) (by simpa [ksOut, k] using rfl) rfl
  · rfl
  · simpa [k] using tinyResultRoot_fresh ks

private theorem tinyIntScan_frac_zero {bs : Bytes} {j0 : Nat} {c0 : UInt8}
    {st1 : NumState} {j1 : Nat}
    (h : tinyIntScan bs j0 c0 = some (st1, j1)) : st1.frac = 0 := by
  rcases tinyIntScan_some h with ⟨h0, hst, hj1⟩ | ⟨hlo, hhi, hscan⟩
  · subst hst; rfl
  · have hscanGo : scanMantGo j0
        ({ mant := 0, nd := 0, overflow := false, frac := 0 } : NumState)
        (bs.drop j0).toList = (st1, j1) := by
      simpa [scanMant] using hscan
    have hf := congrArg (fun p : NumState × Nat => p.1.frac) hscanGo
    dsimp only at hf
    rw [scanMantGo_frac] at hf
    simpa using hf.symm

private theorem tinyNumMant_lt_pow10 (intD fracD : List UInt8)
    (hint : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfrac : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hnd : intD.length + fracD.length ≤ 15) :
    tinyNumMant intD fracD < 2 ^ 53 := by
  have hx : decimalDigitsValue intD < 10 ^ intD.length :=
    decimalDigitsValue_lt_pow10 intD hint
  have hy : decimalDigitsValue fracD < 10 ^ fracD.length :=
    decimalDigitsValue_lt_pow10 fracD hfrac
  have hmul : (decimalDigitsValue intD + 1) * 10 ^ fracD.length ≤
      10 ^ intD.length * 10 ^ fracD.length :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hpow : 10 ^ intD.length * 10 ^ fracD.length =
      10 ^ (intD.length + fracD.length) := by
    rw [← Nat.pow_add]
  have hle : 10 ^ (intD.length + fracD.length) ≤ 10 ^ 15 :=
    Nat.pow_le_pow_right (by decide) hnd
  have h15 : (10 : Nat) ^ 15 < 2 ^ 53 := by decide
  unfold tinyNumMant
  omega

private theorem tinyNumberFinish_int_source
    {ks : TinyKeyClientState} {bs : Bytes} {neg : Bool}
    {j3 : Nat} {st2 : NumState} {expI : Int} {big hasExp : Bool}
    {lex : Bytes} {intD : List UInt8}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hlexNe : lex ≠ ByteString.empty)
    (hintNe : intD ≠ [])
    (hintDig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hintLenMax : intD.length ≤ maxDecimalDigits)
    (hmantEq : st2.mant = decimalDigitsValue intD)
    (hfrac0 : st2.frac = 0)
    (hovers : st2.overflow = false)
    (hhasF : hasExp = false)
    (hlexEq : lex.toList = (if neg then [0x2D] else []) ++ intD)
    (hrunend : j3 ≥ bs.length ∨
      ∃ b : UInt8, bs[j3]? = some b ∧ isRunEnd b = true)
    (hmodel : ¬ (st2.frac > 0 ∨ hasExp = true) ∧
      (neg = true → st2.mant ≤ 2 ^ 63)) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg j3
          st2.mant st2.nd st2.frac st2.overflow expI big
          (decide (st2.frac > 0) || hasExp) = (.ok o, ks') ∧
      ks'.st.cur.i = j3 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.number lex) ∧
      TinyHeapPreserved ks ks' ∧
      ks'.kc = ks.kc ∧
      TinyResultRoot ks o := by
  have hrunOK := tinyNumberFinish_runEnd_ok hbytes hn hrunend
  let ksPos : TinyKeyClientState :=
    { ks with st := { ks.st with cur := { ks.st.cur with i := j3 } } }
  have hparse : parseDecimalLong (lex.toList ++ [0]) =
      .ok (if neg then -Int.ofNat st2.mant else Int.ofNat st2.mant) := by
    rw [hlexEq]
    have h := parseDecimalLong_digits neg intD hintNe hintDig hintLenMax
    rw [← hmantEq] at h
    simpa [List.append_assoc] using h
  have hifloatF : (decide (st2.frac > 0) || hasExp) = false := by
    rcases hmodel with ⟨hm, -⟩
    have hf : ¬ st2.frac > 0 := fun h => hm (Or.inl h)
    simp [hf, hhasF]
  have hifloatNF : ¬ ((decide (st2.frac > 0) || hasExp) = true) := by
    rw [hifloatF]; decide
  have hovNF : ¬ (st2.overflow = true) := by rw [hovers]; decide
  have hbase : tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg
        j3 st2.mant st2.nd st2.frac st2.overflow expI big
        (decide (st2.frac > 0) || hasExp) =
      (if neg then
        (if tinyI64Limit < st2.mant then
          (.error .fallback, ksPos)
         else if st2.mant = tinyI64Limit then
          tinyKeyLiftFail (shippedTinyValueOps.newSigned ksPos tinyMinI64)
         else
          tinyKeyLiftFail (shippedTinyValueOps.newSigned ksPos
            (-(Int.ofNat st2.mant))))
       else
        (if st2.mant ≤ tinyI64Max then
          tinyKeyLiftFail (shippedTinyValueOps.newSigned ksPos
            (Int.ofNat st2.mant))
         else
          tinyKeyLiftFail (shippedTinyValueOps.newUnsigned ksPos st2.mant))) := by
    unfold tinyNumberFinish
    dsimp only
    rw [if_neg hrunOK]
    rw [if_neg hifloatNF]
    rw [if_neg hovNF]
  cases neg with
  | true =>
      have hle : st2.mant ≤ 2 ^ 63 := hmodel.2 rfl
      have hltFalse : ¬ tinyI64Limit < st2.mant := by
        unfold tinyI64Limit
        omega
      have hparseV : parseDecimalLong (lex.toList ++ [0]) =
          .ok (-(Int.ofNat st2.mant)) := by
        rw [hparse, if_pos rfl]
      by_cases heq : st2.mant = tinyI64Limit
      · have hparseMin : parseDecimalLong (lex.toList ++ [0]) = .ok tinyMinI64 := by
          rw [hparseV, heq]
          unfold tinyMinI64 tinyI64Limit
          rfl
        have hvlo : -(Int.ofNat (2 ^ 63)) ≤ tinyMinI64 := by
          unfold tinyMinI64
          exact Int.le_refl _
        have hvhi : tinyMinI64 < Int.ofNat (2 ^ 63) := by
          unfold tinyMinI64
          decide
        obtain ⟨o, ks', hok, hci, hcn, hcb, hden, hpres, hkc, hroot⟩ :=
          tinyNumberFinish_commit_signed (ks := ks) (bs := bs) (j3 := j3)
            (v := tinyMinI64) (lex := lex) hbytes hn hlexNe hparseMin hvlo hvhi
        refine ⟨o, ks', ?_, hci, hcn, hcb, hden, hpres, hkc, hroot⟩
        rw [hbase]
        simp only [if_pos rfl, if_neg hltFalse, if_pos heq]
        exact hok
      · have hvlo : -(Int.ofNat (2 ^ 63)) ≤ -(Int.ofNat st2.mant) :=
          Int.neg_le_neg (Int.ofNat_le.mpr hle)
        have hvhi : -(Int.ofNat st2.mant) < Int.ofNat (2 ^ 63) := by
          have hpos : (0 : Int) < Int.ofNat (2 ^ 63) := by decide
          have hneg : -(Int.ofNat st2.mant) ≤ 0 :=
            Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
          omega
        obtain ⟨o, ks', hok, hci, hcn, hcb, hden, hpres, hkc, hroot⟩ :=
          tinyNumberFinish_commit_signed (ks := ks) (bs := bs) (j3 := j3)
            (v := -(Int.ofNat st2.mant)) (lex := lex) hbytes hn hlexNe
            hparseV hvlo hvhi
        refine ⟨o, ks', ?_, hci, hcn, hcb, hden, hpres, hkc, hroot⟩
        rw [hbase]
        simp only [if_pos rfl, if_neg hltFalse, if_neg heq]
        exact hok
  | false =>
      have hnegNF : ¬ (false = true) := by decide
      have hparseV : parseDecimalLong (lex.toList ++ [0]) =
          .ok (Int.ofNat st2.mant) := by
        rw [hparse, if_neg hnegNF]
      by_cases hle : st2.mant ≤ tinyI64Max
      · have hvlo : -(Int.ofNat (2 ^ 63)) ≤ Int.ofNat st2.mant := by
          have hnonneg : (0 : Int) ≤ Int.ofNat st2.mant :=
            Int.natCast_nonneg _
          have hneg : -(Int.ofNat (2 ^ 63)) ≤ 0 := by
            have := Int.neg_nonpos_of_nonneg
              (Int.natCast_nonneg (2 ^ 63) : (0 : Int) ≤ (2 ^ 63 : Int))
            exact this
          omega
        have hvhi : Int.ofNat st2.mant < Int.ofNat (2 ^ 63) := by
          unfold tinyI64Max at hle
          exact Int.ofNat_lt.mpr (by omega)
        obtain ⟨o, ks', hok, hci, hcn, hcb, hden, hpres, hkc, hroot⟩ :=
          tinyNumberFinish_commit_signed (ks := ks) (bs := bs) (j3 := j3)
            (v := Int.ofNat st2.mant) (lex := lex) hbytes hn hlexNe
            hparseV hvlo hvhi
        refine ⟨o, ks', ?_, hci, hcn, hcb, hden, hpres, hkc, hroot⟩
        rw [hbase]
        simp only [if_neg hnegNF, if_pos hle]
        exact hok
      · have hvge : (2 ^ 63 : Nat) ≤ st2.mant := by
          unfold tinyI64Max at hle
          omega
        obtain ⟨o, ks', hok, hci, hcn, hcb, hden, hpres, hkc, hroot⟩ :=
          tinyNumberFinish_commit_unsigned (ks := ks) (bs := bs) (j3 := j3)
            (v := st2.mant) (lex := lex) hbytes hn hlexNe hparseV hvge
        refine ⟨o, ks', ?_, hci, hcn, hcb, hden, hpres, hkc, hroot⟩
        rw [hbase]
        simp only [if_neg hnegNF, if_neg hle]
        exact hok

private theorem tinyNumberFinish_source
    {ks : TinyKeyClientState} {bs : Bytes} {neg : Bool}
    {j3 : Nat} {st2 : NumState} {expI : Int} {big hasExp : Bool}
    {lex : Bytes} {intD fracD expD : List UInt8} {hasDot : Bool}
    {eChar : UInt8} {esignOpt : Option UInt8}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hlexNe : lex ≠ ByteString.empty)
    (hintNe : intD ≠ [])
    (hintDig : ∀ b ∈ intD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfracDig : ∀ b ∈ fracD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hexpDig : ∀ b ∈ expD, 0x30 ≤ b ∧ b ≤ 0x39)
    (hfracNil : hasDot = false → fracD = [])
    (hfracNe : hasDot = true → fracD ≠ [])
    (hExpFalse : hasExp = false → expD = [] ∧ esignOpt = none ∧ eChar = 0x65)
    (hExpTrue : hasExp = true →
      (eChar = 0x65 ∨ eChar = 0x45) ∧ expD ≠ [])
    (hlexList : lex.toList =
      tinyNumLexList neg hasDot hasExp eChar esignOpt intD fracD expD)
    (hj3le : j3 ≤ bs.length)
    (hmant : st2.mant = tinyNumMant intD fracD)
    (hfracEqLen : st2.frac = fracD.length)
    (hndEq : st2.nd = intD.length + fracD.length)
    (hintLenMax : intD.length ≤ maxDecimalDigits)
    (hexpI : expI = (if hasExp = true then
      tinyExpSignValue esignOpt (decimalDigitsValue expD) else 0))
    (hovers : st2.overflow = false)
    (hrunend : j3 ≥ bs.length ∨
      ∃ b : UInt8, bs[j3]? = some b ∧ isRunEnd b = true)
    (hdisj : ((st2.frac > 0 ∨ hasExp = true) ∧
        st2.overflow = false ∧ big = false ∧ st2.nd ≤ 15 ∧
        (-22 : Int) ≤ expI - (st2.frac : Int) ∧
        expI - (st2.frac : Int) ≤ (22 : Int)) ∨
      (¬ (st2.frac > 0 ∨ hasExp = true) ∧
        st2.overflow = false ∧
        (neg = true → st2.mant ≤ 2 ^ 63))) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg j3
          st2.mant st2.nd st2.frac st2.overflow expI big
          (decide (st2.frac > 0) || hasExp) = (.ok o, ks') ∧
      ks'.st.cur.i = j3 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.number lex) ∧
      TinyHeapPreserved ks ks' ∧
      ks'.kc = ks.kc ∧
      TinyResultRoot ks o := by
  by_cases hfl : st2.frac > 0 ∨ hasExp = true
  · rcases hdisj with ⟨-, hovf, hbig, hnd, hlo, hhi⟩ | ⟨hnfl, -⟩
    · have hifloat : (decide (st2.frac > 0) || hasExp) = true := by
        rcases hfl with h | h
        · simp [h]
        · simp [h]
      have hmant53 : st2.mant < 2 ^ 53 := by
        rw [hmant]
        exact tinyNumMant_lt_pow10 intD fracD hintDig hfracDig
          (by rw [← hndEq]; exact hnd)
      have heChar : hasExp = true → (eChar = 0x65 ∨ eChar = 0x45) :=
        fun hh => (hExpTrue hh).1
      have hexpNe : hasExp = true → expD ≠ [] :=
        fun hh => (hExpTrue hh).2
      have hE : tinyNumE10 hasExp esignOpt expD fracD =
          expI - Int.ofNat st2.frac := by
        unfold tinyNumE10
        rw [hexpI, hfracEqLen]
      have hconv : floatOfDecimalBytes (lex.toList ++ [0]) =
          some (tinyNumFloatValue neg st2.mant st2.frac expI) := by
        unfold floatOfDecimalBytes
        rw [hlexList]
        simpa [tinyNumFloatValue, hE, hmant] using
          (parseDecimalFloatList_tiny neg hasDot hasExp eChar esignOpt
            intD fracD expD hintNe hintDig hfracDig hexpDig hfracNil hfracNe
            heChar hexpNe)
      exact tinyNumberFinish_float_source hbytes hn hj3le hifloat
        ⟨hovf, hbig, hnd, hlo, hhi⟩ hmant53 hrunend hlexNe hconv rfl
    · exact absurd hfl hnfl
  · rcases hdisj with ⟨hfl', -⟩ | ⟨_, hovf, himp⟩
    · exact absurd hfl' hfl
    · have hfrac0 : st2.frac = 0 := by omega
      have hhasF : hasExp = false := by
        cases hasExp with
        | false => rfl
        | true => exact absurd (Or.inr rfl) hfl
      have hdotF : hasDot = false := by
        cases hd : hasDot with
        | false => rfl
        | true =>
            have hne := hfracNe hd
            have hposLen : 0 < fracD.length := by
              cases fracD with
              | nil => exact absurd rfl hne
              | cons _ _ => simp
            have : st2.frac > 0 := by rw [hfracEqLen]; omega
            exact absurd (Or.inl this) hfl
      have hfracNilF : fracD = [] := hfracNil hdotF
      have hmantEq : st2.mant = decimalDigitsValue intD := by
        rw [hmant, tinyNumMant, hfracNilF]
        simp [decimalDigitsValue_nil]
      have hlexEq : lex.toList = (if neg then [0x2D] else []) ++ intD := by
        rw [hlexList]
        simp [tinyNumLexList, hdotF, hhasF]
      exact tinyNumberFinish_int_source hbytes hn hlexNe hintNe hintDig
        hintLenMax hmantEq hfrac0 hovers hhasF hlexEq hrunend ⟨hfl, himp⟩

private theorem tinyNumberStep_source
    {ks : TinyKeyClientState} {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (hbytes : ks.st.cur.bytes = tinyByteAt bs)
    (hn : ks.st.cur.n = bs.length)
    (hi : ks.st.cur.i = i)
    (hbound : bs.length ≤ tinyBoundBytes)
    (hstart : TinyNumberStart bs i)
    (hnum : tinyNumber bs i = some (v, j)) :
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyNumberStep tinySingletons dictEnv shippedTinyValueOps ks =
        (.ok o, ks') ∧
      ks'.st.cur.i = j ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      TinyValueDenotes tinySingletons ks'.st.inv o v ∧
      TinyHeapPreserved ks ks' ∧
      ks'.kc = ks.kc ∧
      TinyResultRoot ks o := by
  obtain ⟨lex, neg, j0, c0, st1, j1, st2, j2, j3, expI, big, hasExp,
    hv, hneg, hj0, hc0, hint, hfrac, hexp, hlex, hj, hrunend, hdisj⟩ :=
    tinyNumber_some_components hnum
  subst v
  have hlt : i < bs.length := by
    rcases hstart with h | ⟨b, h, hdig⟩
    · exact (ByteString.getElem?_eq_some_iff.mp h).1
    · exact (ByteString.getElem?_eq_some_iff.mp h).1
  have hbyteAt : tinyByteAt bs i = bs[i] := tinyByteAt_eq_getElem_of_lt hlt
  have hcondIff : (tinyByteAt bs i = 0x2D) ↔ (neg = true) := by
    rw [hneg, hbyteAt]
    have hsome : bs[i]? = some (bs[i]) := ByteString.getElem?_eq_getElem hlt
    rw [hsome]
    by_cases hb : bs[i] = 0x2D <;> simp [hb]
  have hdecEq : decide (tinyByteAt bs i = 0x2D) = neg := by
    rw [hneg, hbyteAt]
    have hsome : bs[i]? = some (bs[i]) := ByteString.getElem?_eq_getElem hlt
    rw [hsome]
    by_cases hb : bs[i] = 0x2D <;> simp [hb]
  have hj0' : (if neg = true then i + 1 else i) = j0 := by
    simpa [hi] using hj0.symm
  have hj0lt : j0 < bs.length := (ByteString.getElem?_eq_some_iff.mp hc0).1
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  have hovers : st2.overflow = false := by
    rcases hdisj with ⟨-, hov, -⟩ | ⟨-, hov, -⟩ <;> exact hov
  have hbig_of_exp : hasExp = true → big = false := by
    intro hh
    rcases hdisj with ⟨-, -, hbig, -⟩ | ⟨hnfl, -⟩
    · exact hbig
    · exact absurd (Or.inr hh) hnfl
  have hstep : tinyNumberStep tinySingletons dictEnv shippedTinyValueOps ks =
      tinyNumberFinish tinySingletons dictEnv shippedTinyValueOps ks neg j3
        st2.mant st2.nd st2.frac st2.overflow expI big
        (decide (st2.frac > 0) || hasExp) := by
    unfold tinyNumberStep
    dsimp only
    rw [if_neg hguard]
    rw [hbytes, hi, hn]
    rw [hdecEq]
    simp only [hcondIff]
    rw [hj0']
    rw [if_neg (by omega : ¬ j0 ≥ bs.length)]
    rw [tinyNumberIntPhase_source hbytes hn (by rw [hn]; exact hj0lt) hc0 hint]
    rw [tinyNumberFracPhase_source hbytes hn (tinyIntScan_frac_zero hint) hfrac]
    rw [tinyNumberExpPhase_source hbytes hn hexp]
  obtain ⟨intD, fracD, expD, hasDot, eChar, esignOpt,
    hintNe, hintDig, hfracDig, hexpDig, hfracNil, hfracNe,
    hExpFalse, hExpTrue, hlexList, hlexNe, hj3le, hmant, hfracEqLen,
    hndEq, hintLenMax, hexpI, hovers'⟩ :=
    tinyNumber_lex_decomp hneg hj0 hc0 hint hfrac hexp hlex hovers
      hbig_of_exp hbound
  obtain ⟨o, ks', hok, hci, hcn, hcb, hden, hpres, hkc, hroot⟩ :=
    tinyNumberFinish_source hbytes hn hlexNe hintNe hintDig hfracDig hexpDig
      hfracNil hfracNe hExpFalse
      (fun hh => ⟨(hExpTrue hh).1, (hExpTrue hh).2.1⟩)
      hlexList hj3le hmant hfracEqLen
      hndEq hintLenMax hexpI hovers' hrunend hdisj
  refine ⟨o, ks', hstep.trans hok, hci.trans hj.symm, hcn, hcb, hden, hpres,
    hkc, hroot⟩

private theorem tinyValueFuel_number_dispatch
    {fuel : Nat} {ks : TinyKeyClientState}
    (hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n)
    (hbyte : ks.st.cur.bytes ks.st.cur.i = 0x2D ∨
      (0x30 ≤ ks.st.cur.bytes ks.st.cur.i ∧
        ks.st.cur.bytes ks.st.cur.i ≤ 0x39)) :
    tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
      tinyNumberStep tinySingletons dictEnv shippedTinyValueOps ks := by
  have h77 : ks.st.cur.bytes ks.st.cur.i ≠ 0x7B := by
    rcases hbyte with h | ⟨hlo, hhi⟩
    · rw [h]; decide
    · intro h'; rw [h'] at hhi; exact absurd hhi (by decide)
  have h5B : ks.st.cur.bytes ks.st.cur.i ≠ 0x5B := by
    rcases hbyte with h | ⟨hlo, hhi⟩
    · rw [h]; decide
    · intro h'; rw [h'] at hhi; exact absurd hhi (by decide)
  have h22 : ks.st.cur.bytes ks.st.cur.i ≠ 0x22 := by
    rcases hbyte with h | ⟨hlo, hhi⟩
    · rw [h]; decide
    · intro h'; rw [h'] at hlo; exact absurd hlo (by decide)
  unfold tinyValueFuel
  rw [if_neg hguard]
  rw [if_neg h77, if_neg h5B, if_neg h22]
  rw [if_pos hbyte]

/-! ## Number branch discharge and concrete witnesses -/

theorem tinyValueFuel_number_branch (fuel : Nat) :
    TinyNumberBranch fuel := by
  intro m0 ks bs i v j hinv hitems herr hn hbytes hi hbound hstart hnum
  have hilt : i < bs.length := by
    rcases hstart with h | ⟨b, h, hdig⟩
    · exact (ByteString.getElem?_eq_some_iff.mp h).1
    · exact (ByteString.getElem?_eq_some_iff.mp h).1
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  have hbyteNum : ks.st.cur.bytes ks.st.cur.i = 0x2D ∨
      (0x30 ≤ ks.st.cur.bytes ks.st.cur.i ∧
        ks.st.cur.bytes ks.st.cur.i ≤ 0x39) := by
    rw [hbytes, hi]
    have hbEq : tinyByteAt bs i = bs[i] :=
      tinyByteAt_eq_getElem_of_lt hilt
    rw [hbEq]
    rcases hstart with h | ⟨b, h, hdig⟩
    · left
      have hget := ByteString.getElem?_eq_getElem (bs := bs) hilt
      rw [hget] at h
      exact Option.some.inj h
    · right
      have hget := ByteString.getElem?_eq_getElem (bs := bs) hilt
      rw [hget] at h
      have hbval : bs[i] = b := Option.some.inj h
      rw [hbval]
      simpa [isDigit] using hdig
  rw [tinyValueFuel_number_dispatch hguard hbyteNum]
  obtain ⟨o, ks', hrunStep, hci, hcn, hcb, hden, hpresNum, hkcNum,
    hrootNum⟩ :=
    tinyNumberStep_source hbytes hn hi hbound hstart hnum
  have hpostNum : TinyMethodOkPost tinySingletons m0 ks o ks' := by
    have hfull := tinyNumberStep_contract (S := tinySingletons) (E := dictEnv)
      (ops := shippedTinyValueOps) shippedTinyValueOps_spec m0
    have h := (hfull ks hinv hitems herr (by rw [hi, hn]; exact hilt)
      (by rw [hn]; exact hbound)).1 o (by rw [hrunStep])
    simpa [hrunStep] using h
  refine ⟨o, ks', hrunStep, hci, hcn, hcb, hden, hpostNum,
    ⟨hpresNum, ?_, hrootNum⟩⟩
  intro hcont
  have hcont' := TinyKeyCacheContent.transport_inv (S := tinySingletons)
    (m0 := m0) hinv hpostNum.1 rfl hkcNum.symm hcont hpresNum
  rw [hkcNum]
  exact hcont'

private theorem ParserValuesDenote.append {S : Singletons} {m : Mem}
    {st : FusedDomState} {ids₁ : List ObjId} {vs₁ : List Value}
    {ids₂ : List ObjId} {vs₂ : List Value}
    (h₁ : ParserValuesDenote S m st ids₁ vs₁)
    (h₂ : ParserValuesDenote S m st ids₂ vs₂) :
    ParserValuesDenote S m st (ids₁ ++ ids₂) (vs₁ ++ vs₂) := by
  revert vs₁
  induction ids₁ with
  | nil =>
      intro vs₁ h₁
      cases h₁
      simpa using h₂
  | cons id idsTail ih =>
      intro vs₁ h₁
      cases h₁ with
      | cons hv hrest =>
          have hrec := ih hrest
          simpa using ParserValuesDenote.cons hv hrec

private theorem ParserValuesDenote.snocSome {S : Singletons} {m : Mem}
    {st : FusedDomState} {ids : List ObjId} {vs : List Value}
    {o : ObjId} {v : Value}
    (h : ParserValuesDenote S m st ids vs)
    (hv : ParserValueDenotes S m st (some o) v) :
    ParserValuesDenote S m st (ids ++ [o]) (vs ++ [v]) := by
  simpa using ParserValuesDenote.append h
    (ParserValuesDenote.cons hv ParserValuesDenote.nil)

private theorem tinySlotBound_residual {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    ∀ x : ObjId, (slotIds ks.st.items).occurs x ≤ tinyResidualOwned ks x := by
  intro x
  have hc := hinv.combined x
  have hkc := hinv.cache.owned_bound x
  unfold tinyResidualOwned
  omega

private theorem list_mem_of_occurs_pos_local {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hm : o ∈ l
  · exact hm
  · have hz := List.occurs_eq_zero_of_not_mem hm
    omega

private theorem freshObjId_notMem_of_inv {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {l : List ObjId} (hbound : ∀ x, l.occurs x ≤ ks.st.inv.owned.occurs x) :
    freshObjId ks.st.inv ∉ l := by
  intro hmem
  have hpos : 0 < l.occurs (freshObjId ks.st.inv) := List.occurs_pos_of_mem hmem
  have hown : 0 < ks.st.inv.owned.occurs (freshObjId ks.st.inv) := by
    have := hbound (freshObjId ks.st.inv); omega
  have hmemOwned : freshObjId ks.st.inv ∈ ks.st.inv.owned :=
    list_mem_of_occurs_pos_local hown
  have hall := hinv.tiny.multiSafe.2.2.1
  have hlive := List.all_eq_true.mp hall (freshObjId ks.st.inv) hmemOwned
  unfold Heap.live at hlive
  cases hl : ks.st.inv.heap.lookup (freshObjId ks.st.inv) with
  | none => rw [hl] at hlive; cases hlive
  | some c =>
      have hmemHeap : freshObjId ks.st.inv ∈ ks.st.inv.heap.objects :=
        List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hl)
      exact tinyFreshObjId_notMemObjects_local hmemHeap

private theorem tinyKey_suspend_invariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    TinyKeyInvariant S m0 (tinyContainerSuspendItems ks) := by
  have htiny : TinyInvariant S m0 { ks.st with items := [] } :=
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
  · simpa [tinyContainerSuspendItems] using htiny
  · simpa [tinyContainerSuspendItems] using hinv.cache
  · intro x
    have hb := hinv.cache.owned_bound x
    have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
    simpa [tinyContainerSuspendItems, hz] using hb

private theorem tinyKey_restorePush_invariant {S : Singletons} {m0 : Mem}
    {cur : TinyKeyClientState} {ksChild : TinyKeyClientState}
    {saved : List (Option ObjId)} {o : ObjId}
    (hcur : TinyKeyInvariant S m0 cur)
    (hitems : cur.st.items = saved)
    (hkey : TinyKeyInvariant S m0 ksChild)
    (hres : ∀ x, tinyResidualOwned ksChild x =
      tinyResidualOwned cur x + (if x = o then 1 else 0))
    (hcap : saved.length < tinyItemCapacity)
    (herrs : ksChild.st.inv.err = none) :
    TinyKeyInvariant S m0 (tinyContainerRestorePush ksChild saved o) := by
  have hslotCur : ∀ x, (slotIds saved).occurs x ≤ tinyResidualOwned cur x := by
    intro x
    have hc := hcur.combined x
    rw [hitems] at hc
    have hkc := hcur.cache.owned_bound x
    unfold tinyResidualOwned
    omega
  have hoccNew : ∀ x, (slotIds (saved ++ [some o])).occurs x =
      (slotIds saved).occurs x + (if x = o then 1 else 0) := by
    intro x
    rw [slotIds_append, slotIds_singleton, occurs_append_local,
      occurs_singleton_local]
    by_cases hxo : x = o
    · simp [hxo]
    · have ho : ¬ o = x := fun hh => hxo hh.symm
      simp [hxo, ho]
  have hslotOwn : ∀ x, (slotIds (saved ++ [some o])).occurs x ≤
      ksChild.st.inv.owned.occurs x := by
    intro x
    have hnew := hoccNew x
    have hcurB := hslotCur x
    have hresx := hres x
    have hresLe : tinyResidualOwned ksChild x ≤ ksChild.st.inv.owned.occurs x := by
      unfold tinyResidualOwned
      omega
    rw [hnew]
    omega
  have hcomb : ∀ x, (slotIds (saved ++ [some o])).occurs x +
      ksChild.kc.ids.occurs x ≤ ksChild.st.inv.owned.occurs x := by
    intro x
    have hnew := hoccNew x
    have hcurB := hslotCur x
    have hresx := hres x
    have hkc := hkey.cache.owned_bound x
    have hresOwn : tinyResidualOwned ksChild x + ksChild.kc.ids.occurs x =
        ksChild.st.inv.owned.occurs x := by
      unfold tinyResidualOwned
      omega
    rw [hnew]
    omega
  have hcapNew : (saved ++ [some o]).length ≤ tinyItemCapacity := by
    rw [List.length_append]
    simp
    omega
  have herrRefs : ksChild.st.inv.errRefs = [] := by
    unfold Invocation.errRefs
    rw [herrs]
  have htiny : TinyInvariant S m0
      { ksChild.st with items := saved ++ [some o] } :=
    hkey.tiny.itemsFrame (items' := saved ++ [some o]) hcapNew
      hslotOwn (fun x _ => by rw [herrRefs]; simp)
  refine ⟨?_, ?_, ?_⟩
  · simpa [tinyContainerRestorePush] using htiny
  · simpa [tinyContainerRestorePush] using hkey.cache
  · simpa [tinyContainerRestorePush] using hcomb

private theorem shipped_newList_post {m0 : Mem} {ks : TinyKeyClientState}
    (hinv : TinyKeyInvariant tinySingletons m0 ks) :
    let o := freshObjId ks.st.inv
    let ks' : TinyKeyClientState :=
      { ks with st := { ks.st with
          inv := listInstall (ks.st.inv.alloc o (.list [])) o ks.st.items,
          items := [] } }
    shippedTinyValueOps.newList ks ks.st.items = (.ok o, ks') ∧
    TinyKeyInvariant tinySingletons m0 ks' ∧
    ks'.st.mem = ks.st.mem ∧
    ks'.st.doc = ks.st.doc ∧
    ks'.st.cur = ks.st.cur ∧
    ks'.st.codes = ks.st.codes ∧
    ks'.st.inv.err = ks.st.inv.err ∧
    (∀ x : ObjId, ks'.st.inv.owned.occurs x =
      ks.st.inv.owned.occurs x - (slotIds ks.st.items).occurs x +
        (if x = o then 1 else 0)) ∧
    TinyHeapPreserved ks ks' := by
  dsimp only
  have heq : shippedTinyValueOps.newList ks ks.st.items =
      (.ok (freshObjId ks.st.inv),
       { ks with st := { ks.st with
           inv := listInstall
             (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
             (freshObjId ks.st.inv) ks.st.items,
           items := [] } }) := shipped_newList_eq ks ks.st.items
  obtain ⟨hcall, -⟩ := shippedTinyValueOps_spec.newList_ok
    (m0 := m0) (ks := ks)
    (ks' := { ks with st := { ks.st with
        inv := listInstall (ks.st.inv.alloc (freshObjId ks.st.inv) (.list []))
          (freshObjId ks.st.inv) ks.st.items,
        items := [] } })
    (slots := ks.st.items) (k := freshObjId ks.st.inv) hinv rfl heq
  obtain ⟨hKF, -, hres⟩ := hcall
  obtain ⟨hinv', hmem, hdoc, hcur, hcodes, -⟩ := hKF
  obtain ⟨-, hocc⟩ := hres
  exact ⟨heq, hinv', hmem, hdoc, hcur, hcodes, rfl, hocc,
    TinyHeapPreserved.of_newList ks.st.items
      (fun x => hinv.tiny.slotBound x) rfl rfl⟩

private theorem tinyResidual_newList {m0 : Mem} {ks : TinyKeyClientState}
    (hinv : TinyKeyInvariant tinySingletons m0 ks) :
    let o := freshObjId ks.st.inv
    let ks' : TinyKeyClientState :=
      { ks with st := { ks.st with
          inv := listInstall (ks.st.inv.alloc o (.list [])) o ks.st.items,
          items := [] } }
    ∀ x : ObjId, tinyResidualOwned ks' x =
      tinyResidualOwned ks x - (slotIds ks.st.items).occurs x +
        (if x = o then 1 else 0) := by
  dsimp only
  intro x
  obtain ⟨-, -, -, -, -, -, -, hocc, -⟩ := shipped_newList_post hinv
  have hoccx := hocc x
  dsimp only at hoccx
  have hcomb := hinv.combined x
  have hkc := hinv.cache.owned_bound x
  have hfreshSlots : (slotIds ks.st.items).occurs (freshObjId ks.st.inv) = 0 := by
    have hnot : freshObjId ks.st.inv ∉ slotIds ks.st.items :=
      freshObjId_notMem_of_inv hinv hinv.tiny.slotBound
    exact List.occurs_eq_zero_of_not_mem hnot
  have hfreshKc : ks.kc.ids.occurs (freshObjId ks.st.inv) = 0 := by
    by_cases hm : freshObjId ks.st.inv ∈ ks.kc.ids
    · have hlive := hinv.cache.live (freshObjId ks.st.inv) hm
      unfold Heap.live at hlive
      cases hl : ks.st.inv.heap.lookup (freshObjId ks.st.inv) with
      | none => rw [hl] at hlive; cases hlive
      | some c =>
          have hmemHeap : freshObjId ks.st.inv ∈ ks.st.inv.heap.objects :=
            List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hl)
          exact absurd hmemHeap tinyFreshObjId_notMemObjects_local
    · exact List.occurs_eq_zero_of_not_mem hm
  unfold tinyResidualOwned
  dsimp only
  by_cases hxo : x = freshObjId ks.st.inv
  · rw [hxo] at hoccx ⊢
    simp only [if_pos rfl, hfreshSlots, hfreshKc, Nat.sub_zero] at hoccx ⊢
    omega
  · have hif : (if x = freshObjId ks.st.inv then 1 else 0) = 0 := if_neg hxo
    simp only [hif, Nat.add_zero] at hoccx ⊢
    omega
private theorem freshObjId_owned_occurs_zero {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) :
    ks.st.inv.owned.occurs (freshObjId ks.st.inv) = 0 := by
  by_cases hpos : 0 < ks.st.inv.owned.occurs (freshObjId ks.st.inv)
  · have hmem : freshObjId ks.st.inv ∈ ks.st.inv.owned :=
      list_mem_of_occurs_pos_local hpos
    have hall := hinv.tiny.multiSafe.2.2.1
    have hlive := List.all_eq_true.mp hall (freshObjId ks.st.inv) hmem
    unfold Heap.live at hlive
    cases hl : ks.st.inv.heap.lookup (freshObjId ks.st.inv) with
    | none => rw [hl] at hlive; cases hlive
    | some c =>
        have hmemHeap : freshObjId ks.st.inv ∈ ks.st.inv.heap.objects :=
          List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hl)
        exact absurd hmemHeap tinyFreshObjId_notMemObjects_local
  · omega

private theorem livePairSlots_cons_local2 (k v : ObjId)
    (rest : List (ObjId × ObjId)) :
    livePairSlots ((k, v) :: rest) =
      some k :: some v :: livePairSlots rest := by
  unfold livePairSlots
  rw [List.flatMap_cons]
  rfl

private theorem livePairSlots_length_local2 :
    ∀ pairs : List (ObjId × ObjId),
      (livePairSlots pairs).length = 2 * pairs.length
  | [] => rfl
  | (k, v) :: rest => by
      rw [livePairSlots_cons_local2]
      simp only [List.length_cons]
      rw [livePairSlots_length_local2 rest]
      omega

private theorem livePairSlots_injective_local2 :
    ∀ {pairs pairs' : List (ObjId × ObjId)},
      livePairSlots pairs = livePairSlots pairs' → pairs = pairs' := by
  intro pairs
  induction pairs with
  | nil =>
      intro pairs' h
      cases pairs' with
      | nil => rfl
      | cons q rest =>
          obtain ⟨k, v⟩ := q
          rw [livePairSlots_cons_local2] at h
          cases h
  | cons p rest ih =>
      intro pairs' h
      cases pairs' with
      | nil =>
          obtain ⟨k, v⟩ := p
          rw [livePairSlots_cons_local2] at h
          cases h
      | cons q rest' =>
          obtain ⟨k, v⟩ := p
          obtain ⟨k', v'⟩ := q
          rw [livePairSlots_cons_local2, livePairSlots_cons_local2] at h
          injection h with hk htail
          injection htail with hv hrest
          injection hk with hkeq
          injection hv with hveq
          subst hkeq
          subst hveq
          rw [ih hrest]

private theorem slotIds_livePairSlots_local2 :
    ∀ pairs : List (ObjId × ObjId),
      slotIds (livePairSlots pairs) = pairIds pairs
  | [] => rfl
  | (k, v) :: rest => by
      rw [livePairSlots_cons_local2]
      change k :: v :: slotIds (livePairSlots rest) = pairIds ((k, v) :: rest)
      rw [slotIds_livePairSlots_local2 rest]
      rfl

private theorem slotIds_clearedPairsSlots_local2 :
    ∀ pairs : List (ObjId × ObjId),
      slotIds (clearedPairsSlots pairs) = []
  | [] => rfl
  | (k, v) :: rest => by
      have hflat : clearedPairsSlots ((k, v) :: rest) =
          none :: none :: clearedPairsSlots rest := by
        unfold clearedPairsSlots
        rw [List.flatMap_cons]
        rfl
      rw [hflat]
      change slotIds (none :: none :: clearedPairsSlots rest) = []
      rw [show slotIds (none :: none :: clearedPairsSlots rest) =
        slotIds (clearedPairsSlots rest) from rfl]
      exact slotIds_clearedPairsSlots_local2 rest


private theorem mem_pairIds_append_p24 {pairs₁ pairs₂ : List (ObjId × ObjId)}
    {x : ObjId} :
    x ∈ pairIds (pairs₁ ++ pairs₂) ↔ x ∈ pairIds pairs₁ ∨ x ∈ pairIds pairs₂ := by
  unfold pairIds
  rw [List.flatMap_append]
  exact List.mem_append

private theorem mem_pairIds_snoc_p24 {pairs : List (ObjId × ObjId)} {p : ObjId × ObjId}
    {x : ObjId} (h : x ∈ pairIds pairs) : x ∈ pairIds (pairs ++ [p]) :=
  (mem_pairIds_append_p24).mpr (Or.inl h)

private def heapDictEntriesAt (inv : Invocation) (d : ObjId) :
    List (ObjId × ObjId) :=
  match inv.heap.lookup d with
  | some c => c.obj.dictEntries
  | none => []

private theorem findKeyEqualB_mem_key_p24 {h : Heap} {es : List (ObjId × ObjId)}
    {k old : ObjId} (hf : h.findKeyEqualB es k = some old) :
    ∃ p ∈ es, p.1 = old := by
  induction es with
  | nil => simp [Heap.findKeyEqualB] at hf
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [Heap.findKeyEqualB] at hf
      by_cases hq : h.keyEqualB k' k = true
      · rw [if_pos hq] at hf
        injection hf with hEq
        exact ⟨(k', v'), by simp, hEq⟩
      · rw [if_neg hq] at hf
        obtain ⟨p, hp, hpo⟩ := ih hf
        exact ⟨p, by simp [hp], hpo⟩

private theorem replaceKey_exists_of_mem_key_p24 {es : List (ObjId × ObjId)}
    {old : ObjId} (hmem : old ∈ es.map Prod.fst) (v : ObjId) :
    ∃ es' oldVal, List.replaceKey es old v = (es', some oldVal) := by
  induction es with
  | nil => cases hmem
  | cons q rest ih =>
      obtain ⟨k', v'⟩ := q
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with hk | hrest
      · have hk' : k' = old := hk.symm
        refine ⟨(old, v) :: rest, v', ?_⟩
        simp [List.replaceKey, hk']
      · by_cases h : k' = old
        · refine ⟨(old, v) :: rest, v', ?_⟩
          simp [List.replaceKey, h]
        · obtain ⟨es', oldVal, hrec⟩ := ih hrest
          refine ⟨(k', v') :: es', oldVal, ?_⟩
          simp only [List.replaceKey]
          rw [if_neg h, hrec]

private theorem dictUpsert_eq_self_of_lookup_none_p24
    (inv : Invocation) (d k v : ObjId)
    (hd : inv.heap.lookup d = none) :
    inv.dictUpsert d k v = inv := by
  unfold Invocation.dictUpsert
  rw [hd]

private theorem dictUpsert_eq_self_of_nondict_p24
    {inv : Invocation} {d k v : ObjId} {c : HeapObject}
    (hd : inv.heap.lookup d = some c)
    (hnd : ∀ es : List (ObjId × ObjId), c.obj ≠ .dict es) :
    inv.dictUpsert d k v = inv := by
  unfold Invocation.dictUpsert
  rw [hd]
  dsimp only
  cases h : c.obj with
  | dict es => exact absurd h (hnd es)
  | none => rfl
  | bool b => rfl
  | int n => rfl
  | float f => rfl
  | str st => rfl
  | bytes b => rfl
  | byteArray ba => rfl
  | memoryView mv => rfl
  | list xs => rfl
  | tuple xs => rfl
  | other name => rfl

private theorem heapDictEntriesAt_upsert_subset_p24
    (inv : Invocation) (d k v : ObjId) (pref : List (ObjId × ObjId))
    (hclosed : ∀ p ∈ heapDictEntriesAt inv d,
      p.1 ∈ pairIds pref ∧ p.2 ∈ pairIds pref)
    (hdPref : d ∉ pairIds pref) :
    ∀ p ∈ heapDictEntriesAt (inv.dictUpsert d k v) d,
      p.1 ∈ pairIds (pref ++ [(k, v)]) ∧
        p.2 ∈ pairIds (pref ++ [(k, v)]) := by
  intro p hp
  cases hd : inv.heap.lookup d with
  | none =>
      have hups := dictUpsert_eq_self_of_lookup_none_p24 inv d k v hd
      rw [hups] at hp
      have hcl := hclosed p hp
      exact ⟨mem_pairIds_snoc_p24 hcl.1, mem_pairIds_snoc_p24 hcl.2⟩
  | some c =>
      by_cases hdict : ∃ es : List (ObjId × ObjId), c.obj = .dict es
      · obtain ⟨es, hc⟩ := hdict
        cases hf : inv.heap.findKeyEqualB es k with
        | none =>
            have hups : inv.dictUpsert d k v = inv.dictInsert d k v := by
              unfold Invocation.dictUpsert
              rw [hd]
              dsimp only
              rw [hc]
              dsimp only
              rw [hf]
            have hentries : heapDictEntriesAt (inv.dictInsert d k v) d =
                es ++ [(k, v)] := by
              unfold heapDictEntriesAt
              rw [(dictInsert_lookup (s := inv) (d := d) (k := k)
                (v := v) (es := es) (c := c) hd hc).1]
              rfl
            rw [hups, hentries] at hp
            rw [List.mem_append] at hp
            rcases hp with hpOld | hpNew
            · have hmemOld : p ∈ heapDictEntriesAt inv d := by
                simpa [heapDictEntriesAt, hd, hc, PyObject.dictEntries] using hpOld
              have hcl := hclosed p hmemOld
              exact ⟨mem_pairIds_snoc_p24 hcl.1, mem_pairIds_snoc_p24 hcl.2⟩
            · rw [List.mem_singleton] at hpNew
              subst hpNew
              exact ⟨mem_pairIds_fst (pairs := pref ++ [(k, v)])
                  (p := (k, v)) (by simp),
                mem_pairIds_snd (pairs := pref ++ [(k, v)])
                  (p := (k, v)) (by simp)⟩
        | some old =>
            obtain ⟨q, hq, hqold⟩ := findKeyEqualB_mem_key_p24 (h := inv.heap) hf
            have holdMem : old ∈ es.map Prod.fst := by
              rw [← hqold]
              exact List.mem_map_of_mem (f := Prod.fst) hq
            obtain ⟨es', oldVal, hrep⟩ :=
              replaceKey_exists_of_mem_key_p24 holdMem v
            obtain ⟨pre, post, hes, hes'⟩ := List.replaceKey_spec_split hrep
            have holdEntry : (old, oldVal) ∈ heapDictEntriesAt inv d := by
              simp [heapDictEntriesAt, hd, hc, hes, PyObject.dictEntries]
            have holdValNeD : oldVal ≠ d := by
              intro hEq
              have hcl := hclosed (old, oldVal) holdEntry
              rw [hEq] at hcl
              exact hdPref hcl.2
            have hups : inv.dictUpsert d k v = inv.dictReplace d old v := by
              unfold Invocation.dictUpsert
              rw [hd]
              dsimp only
              rw [hc]
              dsimp only
              rw [hf]
            obtain ⟨cd, hlookD, hobjD⟩ :=
              Heap.dictReplace_lookup (s := inv) (d := d) (k := old)
                (v := v) (es := es) (es' := es') (old := oldVal)
                (c := c) hd hc hrep holdValNeD
            have hentries : heapDictEntriesAt (inv.dictReplace d old v) d = es' := by
              simp [heapDictEntriesAt, hlookD, hobjD, PyObject.dictEntries]
            rw [hups, hentries, hes'] at hp
            rw [List.mem_append] at hp
            rcases hp with hpPre | hpCons
            · have hpIn : p ∈ pre ++ (old, oldVal) :: post :=
                List.mem_append.mpr (Or.inl hpPre)
              have hmemOld : p ∈ heapDictEntriesAt inv d := by
                simpa [heapDictEntriesAt, hd, hc, hes, PyObject.dictEntries] using hpIn
              have hcl := hclosed p hmemOld
              exact ⟨mem_pairIds_snoc_p24 hcl.1, mem_pairIds_snoc_p24 hcl.2⟩
            · rw [List.mem_cons] at hpCons
              rcases hpCons with hpEq | hpPost
              · rw [hpEq]
                have hcl := hclosed (old, oldVal) holdEntry
                exact ⟨mem_pairIds_snoc_p24 hcl.1,
                  mem_pairIds_snd (pairs := pref ++ [(k, v)])
                    (p := (k, v)) (by simp)⟩
              · have hpIn : p ∈ pre ++ (old, oldVal) :: post :=
                  List.mem_append.mpr
                    (Or.inr (List.mem_cons_of_mem _ hpPost))
                have hmemOld : p ∈ heapDictEntriesAt inv d := by
                  simpa [heapDictEntriesAt, hd, hc, hes, PyObject.dictEntries] using hpIn
                have hcl := hclosed p hmemOld
                exact ⟨mem_pairIds_snoc_p24 hcl.1, mem_pairIds_snoc_p24 hcl.2⟩
      · have hups : inv.dictUpsert d k v = inv :=
          dictUpsert_eq_self_of_nondict_p24 hd
            (fun es h => hdict ⟨es, h⟩)
        rw [hups] at hp
        have hcl := hclosed p hp
        exact ⟨mem_pairIds_snoc_p24 hcl.1, mem_pairIds_snoc_p24 hcl.2⟩

private theorem dictUpsert_lookup_of_not_mem_p24
    {s : Invocation} {d k v x : ObjId} {c : HeapObject}
    {es : List (ObjId × ObjId)}
    (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hxd : x ≠ d) (hxk : x ≠ k) (hxv : x ≠ v)
    (hxe : ∀ p ∈ es, p.1 ≠ x ∧ p.2 ≠ x) :
    (s.dictUpsert d k v).heap.lookup x = s.heap.lookup x := by
  unfold Invocation.dictUpsert
  rw [hd]
  dsimp only
  rw [hc]
  dsimp only
  cases hf : s.heap.findKeyEqualB es k with
  | none =>
      simp only [hf]
      have hins := (dictInsert_lookup (s := s) (d := d) (k := k) (v := v)
        (es := es) (c := c) hd hc).2 x hxd
      rw [hins]
      simp [hxk, hxv]
  | some old =>
      simp only [hf]
      obtain ⟨q, hq, hqold⟩ := findKeyEqualB_mem_key_p24 (h := s.heap) hf
      have holdMem : old ∈ es.map Prod.fst := by
        rw [← hqold]
        exact List.mem_map_of_mem (f := Prod.fst) hq
      obtain ⟨es', oldVal, hrep⟩ :=
        replaceKey_exists_of_mem_key_p24 holdMem v
      obtain ⟨pre, post, hes, hes'⟩ := List.replaceKey_spec_split hrep
      have holdEntry : (old, oldVal) ∈ es := by
        rw [hes]
        exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      have hxold : oldVal ≠ x := (hxe (old, oldVal) holdEntry).2
      unfold Invocation.dictReplace Heap.dictReplace
      rw [hd]
      dsimp only
      rw [hc]
      dsimp only
      rw [hrep]
      dsimp only
      rw [Heap.lookup_dropEdge_of_ne
        (h := ((s.heap.modify d (fun e =>
          { e with obj := .dict es' })).incRef v))
        (o := oldVal) (x := x) (fun h => hxold h.symm)]
      rw [Heap.lookup_incRef_map]
      simp [hxv, Heap.lookup_modify_of_ne s.heap d _ hxd]

private theorem releaseOne_lookup_of_ne_p24 (s : Invocation) {o x : ObjId}
    (hxo : x ≠ o) :
    (s.releaseOne o).heap.lookup x = s.heap.lookup x := by
  unfold Invocation.releaseOne
  exact Heap.lookup_dropEdge_of_ne s.heap hxo

private theorem tinyDictInstall_lookup_aux_p24
    (d : ObjId) (rest : List (ObjId × ObjId)) :
    ∀ (pref : List (ObjId × ObjId)) (inv : Invocation),
      (∀ p ∈ heapDictEntriesAt inv d,
        p.1 ∈ pairIds pref ∧ p.2 ∈ pairIds pref) →
      d ∉ pairIds pref → d ∉ pairIds rest →
      ∀ x : ObjId, x ≠ d → x ∉ pairIds pref → x ∉ pairIds rest →
      (tinyDictInstall inv d rest).heap.lookup x = inv.heap.lookup x := by
  induction rest with
  | nil =>
      intro pref inv hclosed hdPref hdRest x hxd hxPref hxRest
      rfl
  | cons p rest ih =>
      intro pref inv hclosed hdPref hdRest x hxd hxPref hxRest
      obtain ⟨k, v⟩ := p
      have hxk : x ≠ k := by
        intro hEq
        apply hxRest
        rw [hEq, pairIds_cons]
        exact List.mem_cons_self ..
      have hxv : x ≠ v := by
        intro hEq
        apply hxRest
        rw [hEq, pairIds_cons]
        exact List.mem_cons.mpr (Or.inr (List.mem_cons_self ..))
      have hdK : d ≠ k := by
        intro hEq
        apply hdRest
        rw [hEq, pairIds_cons]
        exact List.mem_cons_self ..
      have hdV : d ≠ v := by
        intro hEq
        apply hdRest
        rw [hEq, pairIds_cons]
        exact List.mem_cons.mpr (Or.inr (List.mem_cons_self ..))
      have hxRest' : x ∉ pairIds rest := by
        intro hm
        apply hxRest
        rw [pairIds_cons]
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm)))
      have hdRest' : d ∉ pairIds rest := by
        intro hm
        apply hdRest
        rw [pairIds_cons]
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm)))
      let invU := inv.dictUpsert d k v
      have hUpsLook : invU.heap.lookup x = inv.heap.lookup x := by
        cases hd : inv.heap.lookup d with
        | none =>
            have hEq : invU = inv :=
              dictUpsert_eq_self_of_lookup_none_p24 inv d k v hd
            rw [hEq]
        | some c =>
            by_cases hdict : ∃ es : List (ObjId × ObjId), c.obj = .dict es
            · obtain ⟨es, hc⟩ := hdict
              exact dictUpsert_lookup_of_not_mem_p24 hd hc hxd hxk hxv
                (by
                  intro q hq
                  have hmem : q ∈ heapDictEntriesAt inv d := by
                    simpa [heapDictEntriesAt, hd, hc, PyObject.dictEntries] using hq
                  have hcl := hclosed q hmem
                  constructor
                  · intro hEq
                    apply hxPref
                    rw [← hEq]
                    exact hcl.1
                  · intro hEq
                    apply hxPref
                    rw [← hEq]
                    exact hcl.2)
            · have hEq : invU = inv :=
                dictUpsert_eq_self_of_nondict_p24 hd (fun es h => hdict ⟨es, h⟩)
              rw [hEq]
      have hKLook : (invU.releaseOne k).heap.lookup x = invU.heap.lookup x :=
        releaseOne_lookup_of_ne_p24 invU hxk
      have hVLook : ((invU.releaseOne k).releaseOne v).heap.lookup x =
          (invU.releaseOne k).heap.lookup x :=
        releaseOne_lookup_of_ne_p24 (invU.releaseOne k) hxv
      have hdKLook : (invU.releaseOne k).heap.lookup d = invU.heap.lookup d :=
        releaseOne_lookup_of_ne_p24 invU hdK
      have hdVLook : ((invU.releaseOne k).releaseOne v).heap.lookup d =
          (invU.releaseOne k).heap.lookup d :=
        releaseOne_lookup_of_ne_p24 (invU.releaseOne k) hdV
      let inv1 := (invU.releaseOne k).releaseOne v
      have hInv1Look : inv1.heap.lookup x = inv.heap.lookup x := by
        dsimp only [inv1]
        rw [hVLook, hKLook, hUpsLook]
      have hdInv1Look : inv1.heap.lookup d = invU.heap.lookup d := by
        dsimp only [inv1]
        rw [hdVLook, hdKLook]
      have hclosedU := heapDictEntriesAt_upsert_subset_p24 inv d k v pref
        hclosed hdPref
      have hclosed1 : ∀ q ∈ heapDictEntriesAt inv1 d,
          q.1 ∈ pairIds (pref ++ [(k, v)]) ∧
            q.2 ∈ pairIds (pref ++ [(k, v)]) := by
        intro q hq
        have hq' : q ∈ heapDictEntriesAt invU d := by
          simpa [heapDictEntriesAt, hdInv1Look] using hq
        exact hclosedU q hq'
      have hdPref' : d ∉ pairIds (pref ++ [(k, v)]) := by
        intro hm
        rcases (mem_pairIds_append_p24).mp hm with h1 | h2
        · exact hdPref h1
        · have h2' : d = k ∨ d = v := by simpa [pairIds] using h2
          rcases h2' with rfl | rfl
          · exact hdK rfl
          · exact hdV rfl
      have hxPref' : x ∉ pairIds (pref ++ [(k, v)]) := by
        intro hm
        rcases (mem_pairIds_append_p24).mp hm with h1 | h2
        · exact hxPref h1
        · have h2' : x = k ∨ x = v := by simpa [pairIds] using h2
          rcases h2' with rfl | rfl
          · exact hxk rfl
          · exact hxv rfl
      have hRec := ih (pref ++ [(k, v)]) inv1 hclosed1 hdPref' hdRest'
        x hxd hxPref' hxRest'
      have hOutEq : tinyDictInstall inv d ((k, v) :: rest) =
          tinyDictInstall inv1 d rest := rfl
      rw [hOutEq, hRec, hInv1Look]

private theorem tinyDictInstall_lookup_of_not_mem_pairIds_p24
    {inv : Invocation} {d : ObjId} {pairs : List (ObjId × ObjId)}
    {x : ObjId}
    (hclosed : ∀ p ∈ heapDictEntriesAt inv d,
      p.1 ∈ pairIds [] ∧ p.2 ∈ pairIds [])
    (hxd : x ≠ d) (hd : d ∉ pairIds pairs) (hx : x ∉ pairIds pairs) :
    (tinyDictInstall inv d pairs).heap.lookup x = inv.heap.lookup x :=
  tinyDictInstall_lookup_aux_p24 d pairs [] inv hclosed (by simp [pairIds])
    hd x hxd (by simp [pairIds]) hx

private theorem TinyDictPairKeys.of_entriesDenote
    {S : Singletons} {m : Mem} {st : FusedDomState}
    {pairs : List (ObjId × ObjId)}
    {members : List (List Nat × Value)}
    (h : ParserObjectEntriesDenote S m st pairs members) :
    TinyDictPairKeys st.base.refs.inv pairs := by
  induction pairs generalizing members with
  | nil =>
      intro p hp
      cases hp
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      cases members with
      | nil => cases h
      | cons mm ms =>
          obtain ⟨cs, val⟩ := mm
          cases h with
          | cons hk hv htail =>
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · rcases hk with ⟨ps, hcell, hcp⟩
                rcases hcell with ⟨c, hlook, hobj⟩
                exact ⟨c, hlook, ps, hobj⟩
              · exact ih htail q hq'

private theorem TinyKeyRoot.of_heapPreserved_p24 {base cur : TinyKeyClientState}
    (hpres : TinyHeapPreserved base cur) {x : ObjId}
    (hx : TinyKeyRoot cur x) : TinyKeyRoot base x := by
  rcases hx with hres | hkc
  · rcases hres with hnone | hNone | hTrue | hFalse
    · cases hlb : base.st.inv.heap.lookup x with
      | none => exact Or.inl (Or.inl hlb)
      | some c =>
          rcases hpres.cell x c hlb with hnoneCur | ⟨c', hlook', -⟩
          · exact Or.inr (hpres.del_cache x c hlb hnoneCur).1
          · rw [hnone] at hlook'
            cases hlook'
    · exact Or.inl (Or.inr (Or.inl hNone))
    · exact Or.inl (Or.inr (Or.inr (Or.inl hTrue)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr hFalse)))
  · rcases hpres.cacheFresh x hkc with hbasekc | hnone
    · exact Or.inr hbasekc
    · exact Or.inl (Or.inl hnone)

private theorem TinyCellProtected.of_slot_p24 {m0 : Mem} {ks : TinyKeyClientState}
    {x : ObjId} (hinv : TinyKeyInvariant tinySingletons m0 ks)
    (hx : x ∈ slotIds ks.st.items) : TinyCellProtected ks x := by
  by_cases hkc : x ∈ ks.kc.ids
  · right
    have hslotPos : 1 ≤ (slotIds ks.st.items).occurs x :=
      List.occurs_pos_of_mem hx
    have hkcPos : 1 ≤ ks.kc.ids.occurs x := List.occurs_pos_of_mem hkc
    have hcomb := hinv.combined x
    unfold TinyCellRefs
    omega
  · exact Or.inl hkc

private theorem Heap.lookup_det_p24 {h : Heap} {x : ObjId} {a b : HeapObject}
    (ha : h.lookup x = some a) (hb : h.lookup x = some b) : a = b := by
  induction h with
  | nil => simp [Heap.lookup] at ha
  | cons c rest ih =>
      obtain ⟨i, e⟩ := c
      simp only [Heap.lookup] at ha hb
      by_cases hix : i = x
      · rw [if_pos hix] at ha hb
        injection ha with ha'
        injection hb with hb'
        exact ha'.symm.trans hb'
      · rw [if_neg hix] at ha hb
        exact ih ha hb

private theorem Heap.WellFormed.children_nil_of_singleton_p24
    {S : Singletons} {h : Heap} (hwf : h.WellFormed S)
    {y : ObjId} {cy : HeapObject} (hlook : h.lookup y = some cy)
    (hy : y = S.none ∨ y = S.true ∨ y = S.false) :
    cy.obj.children = [] := by
  rcases hy with rfl | rfl | rfl
  · obtain ⟨e, he, hobj, -⟩ := Heap.singletonShape_some (hwf.singleton_none)
    have hEq := Heap.lookup_det_p24 he hlook
    subst hEq
    rw [hobj]
    rfl
  · obtain ⟨e, he, hobj, -⟩ := Heap.singletonShape_some (hwf.singleton_true)
    have hEq := Heap.lookup_det_p24 he hlook
    subst hEq
    rw [hobj]
    rfl
  · obtain ⟨e, he, hobj, -⟩ := Heap.singletonShape_some (hwf.singleton_false)
    have hEq := Heap.lookup_det_p24 he hlook
    subst hEq
    rw [hobj]
    rfl

private theorem keyCacheContent_cell_str_p24 {kc : GlobalKeyCache}
    {inv : Invocation} (hc : TinyKeyCacheContent kc inv)
    (hlen : kc.single.length = keyCacheSingleLen)
    {y : ObjId} (hy : y ∈ kc.ids) {cy : HeapObject}
    (hlook : inv.heap.lookup y = some cy) :
    ∃ ps : PyStr, cy.obj = .str ps := by
  unfold GlobalKeyCache.ids at hy
  rcases List.mem_append.mp hy with htab | hsingle
  · unfold GlobalKeyCache.tableIds at htab
    obtain ⟨slot, hslotMem, hslotEq⟩ := List.mem_filterMap.mp htab
    unfold KeyCacheSlot.objId at hslotEq
    cases hobj : slot.obj with
    | none =>
        rw [hobj] at hslotEq
        simp at hslotEq
    | some obj =>
        rw [hobj] at hslotEq
        injection hslotEq with hEq
        subst hEq
        obtain ⟨ps, hcell, -⟩ := hc.2.1 slot hslotMem obj hobj
        rcases hcell with ⟨c, hclook, hcobj⟩
        have hcEq := Heap.lookup_det_p24 hclook hlook
        subst hcEq
        exact ⟨ps, hcobj⟩
  · unfold GlobalKeyCache.singleIds at hsingle
    obtain ⟨oval, hmem, hval⟩ := List.mem_filterMap.mp hsingle
    cases oval with
    | none => simp at hval
    | some obj =>
        injection hval with hEq
        subst hEq
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        have hgetD : kc.single.getD j none = some obj := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hget]
        have hbj : j < keyCacheSingleLen := by
          rw [← hlen]
          exact hj
        obtain ⟨ps, hcell, -⟩ := hc.1 j obj hbj hgetD
        rcases hcell with ⟨c, hclook, hcobj⟩
        have hcEq := Heap.lookup_det_p24 hclook hlook
        subst hcEq
        exact ⟨ps, hcobj⟩

/-- The dictionary finish of a fully paired object slot frame: the source
`newDict` call succeeds on the exact key/value pairs, returns the fresh dict
object, preserves the method frame/ownership shape, constructs the last-wins
deduplicated object denotation, and preserves the outer-loop-base heap under
duplicate-key value-cell replacement and cache-only duplicate erasure. -/
private theorem shipped_newDict_post_data
    {m0 : Mem} {base : TinyKeyClientState} {ks : TinyKeyClientState}
    {pairs : List (ObjId × ObjId)}
    {members : List (List Nat × Value)}
    (hbaseInv : TinyKeyInvariant tinySingletons m0 base)
    (hbaseCont : TinyKeyCacheContent base.kc base.st.inv)
    (hpresBase : TinyHeapPreserved base ks)
    (hrootSlots : ∀ x ∈ pairIds pairs, TinyKeyRoot base x)
    (hresBase : ∀ x, tinyResidualOwned ks x =
      tinyResidualOwned base x + (slotIds ks.st.items).occurs x)
    (hinv : TinyKeyInvariant tinySingletons m0 ks)
    (hslots : ks.st.items = livePairSlots pairs)
    (herr : ks.st.inv.err = none)
    (hden : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState ks.st.inv) pairs members) :
    let oRoot := freshObjId ks.st.inv
    let invDict := tinyDictInstall
      (ks.st.inv.alloc oRoot (.dict [])) oRoot pairs
    let ksL : TinyKeyClientState :=
      { ks with st := { ks.st with
          inv := invDict, items := clearedPairsSlots pairs } }
    let ksFin : TinyKeyClientState :=
      { ks with st := { ks.st with
          inv := invDict, items := [] } }
    shippedTinyValueOps.newDict ks ks.st.items = (.ok oRoot, ksL) ∧
      TinyKeyInvariant tinySingletons m0 ksFin ∧
      ksFin.st.mem = ks.st.mem ∧
      ksFin.st.doc = ks.st.doc ∧
      ksFin.st.cur = ks.st.cur ∧
      ksFin.st.codes = ks.st.codes ∧
      ksFin.st.items = [] ∧
      ksFin.st.inv.err = none ∧
      (∀ x : ObjId, ksFin.st.inv.owned.occurs x =
        ks.st.inv.owned.occurs x - (slotIds ks.st.items).occurs x +
          (if x = oRoot then 1 else 0)) ∧
      (∀ x : ObjId, tinyResidualOwned ksFin x =
        tinyResidualOwned ks x - (slotIds ks.st.items).occurs x +
          (if x = oRoot then 1 else 0)) ∧
      oRoot ∈ ksFin.st.inv.owned ∧
      oRoot ∉ ksFin.st.inv.errRefs ∧
      TinyValueDenotes tinySingletons ksFin.st.inv oRoot (.object members) ∧
      (TinyKeyCacheContent ks.kc ks.st.inv →
        TinyKeyCacheContent ksFin.kc ksFin.st.inv) ∧
      TinyHeapPreserved base ksFin := by
  intro oRoot invDict ksL ksFin
  have hkeys : TinyDictPairKeys ks.st.inv pairs :=
    TinyDictPairKeys.of_entriesDenote hden
  have hcall0 := shippedNewDict_eq_livePairSlots ks pairs hkeys
  have hcall : shippedTinyValueOps.newDict ks ks.st.items = (.ok oRoot, ksL) := by
    rw [hslots]
    simpa [shippedTinyValueOps, shippedTinyConstructorOps,
      shippedTinyValueOps, oRoot, invDict, ksL] using hcall0
  obtain ⟨outSlots, hcallPost, hdenTiny⟩ :=
    shippedTinyValueOps_spec.newDict_ok
      (m0 := m0) (ks := ks) (ks' := ksL)
      (slots := ks.st.items) (k := oRoot) hinv rfl hcall
  rcases hcallPost with ⟨hKF, hitemsL, hoccCont⟩
  unfold TinyKeyFrame at hKF
  rcases hKF with ⟨hkeyL, hmemL, hdocL, hcurL, hcodesL, hkcL⟩
  have hitemsL' : ksL.st.items = clearedPairsSlots pairs := rfl
  rw [hitemsL'] at hitemsL
  have hkeyFin : TinyKeyInvariant tinySingletons m0 ksFin :=
    tinyKey_suspend_invariant hkeyL
  have hfinInvEq : ksFin.st.inv = ksL.st.inv := rfl
  have hdenNew0 := newDictFromRefsDenotes_of_tiny
    (S := tinySingletons) (E := dictEnv) hdenTiny
  have hdenNew : newDictFromRefsDenotes tinySingletons dictEnv
      ks.st.inv (livePairSlots pairs) (.newRef oRoot) ksL.st.inv outSlots := by
    simpa [hslots] using hdenNew0
  have hcount : ∀ x, (dictSlotIds (livePairSlots pairs)).occurs x ≤
      ks.st.inv.owned.occurs x := by
    intro x
    have h := hinv.tiny.slotBound x
    rw [hslots] at h
    change (slotIds (livePairSlots pairs)).occurs x ≤
      ks.st.inv.owned.occurs x at h
    simpa [dictSlotIds, slotIds] using h
  obtain ⟨sp, t0, t', cf, hMultiT, htEq, houtSlots, hlookf, hobjf,
    hneD, hback, hstrings⟩ :=
    newDictFromRefs_success_content (S := tinySingletons) (E := dictEnv)
      hinv.tiny.multiSafe hcount hdenNew
  have htailLen : sp.tail.length = 0 := by
    have hsplitLen := congrArg List.length sp.split
    rw [List.length_append, livePairSlots_length_local2,
      livePairSlots_length_local2] at hsplitLen
    have htl := sp.tailLen
    omega
  have htailNil : sp.tail = [] := by
    cases ht : sp.tail with
    | nil => rfl
    | cons _ _ =>
        have : 0 < sp.tail.length := by rw [ht]; simp
        omega
  have hspPairs : sp.pairs = pairs :=
    livePairSlots_injective_local2 (by simpa [htailNil] using sp.split.symm)
  have hobjf' : cf.obj = .dict (dictEntriesUpsert
      (fun o => heapKeyCodePoints ks.st.inv.heap o) pairs) := by
    simpa [hspPairs] using hobjf
  obtain ⟨entries0, hentries0, haligned⟩ :=
    ParserObjectEntriesDenote.to_upsertAligned hden
  have hentriesEq : entries0 = dictEntriesUpsert
      (fun o => heapKeyCodePoints ks.st.inv.heap o) pairs := hentries0
  have hlookFinal : ksFin.st.inv.heap.lookup oRoot = some cf := by
    have h : ksL.st.inv.heap.lookup oRoot = some cf := by
      rw [htEq]
      exact hlookf
    simpa [ksFin, ksL] using h
  have hcellFinal : CellIs ksFin.st.inv oRoot
      (.dict (dictEntriesUpsert
        (fun o => heapKeyCodePoints ks.st.inv.heap o) pairs)) := by
    refine ⟨cf, ?_, hobjf'⟩
    exact hlookFinal
  have hcellFinalEntries : CellIs ksFin.st.inv oRoot (.dict entries0) := by
    rw [hentriesEq]
    exact hcellFinal
  have hpay : ∀ (x : ObjId) (c c' : HeapObject),
      (tinyInvState ks.st.inv).base.refs.inv.heap.lookup x = some c →
      (tinyInvState ksFin.st.inv).base.refs.inv.heap.lookup x = some c' →
      c'.obj = c.obj := by
    intro x c c' hc hc'
    by_cases hxo : x = oRoot
    · subst hxo
      have hnone : ks.st.inv.heap.lookup oRoot = none :=
        Heap.lookup_eq_none_of_not_mem_objects tinyFreshObjId_notMemObjects_local
      simp only [tinyInvState, hnone] at hc
      cases hc
    · have hcT : t'.heap.lookup x = some c' := by
        have hEq : ksFin.st.inv = t' := htEq
        rw [← hEq]
        exact hc'
      obtain ⟨c0, hc0, hobj0⟩ := hback x hxo c' hcT
      have hEqc : c0 = c := by
        simp only [tinyInvState] at hc
        rw [hc] at hc0
        exact (Option.some.inj hc0).symm
      rw [hobj0, hEqc]
  have hwf : ksFin.st.inv.heap.WellFormed tinySingletons :=
    hkeyFin.tiny.multiSafe.1
  have hpend : (tinyInvState ksFin.st.inv).base.pending =
      (tinyInvState ks.st.inv).base.pending := rfl
  have hlive : ∀ k v, (k, v) ∈ entries0 →
      (tinyInvState ksFin.st.inv).base.refs.inv.heap.live k = true ∧
      (tinyInvState ksFin.st.inv).base.refs.inv.heap.live v = true := by
    intro k v hmem
    have hall := List.all_eq_true.mp
      (List.all_eq_true.mp (hwf.dict_live) (oRoot, cf)
        (Heap.mem_of_lookup hlookFinal)) (k, v)
    have hmem' : (k, v) ∈ (dictEntriesUpsert
        (fun o => heapKeyCodePoints ks.st.inv.heap o) pairs) := by
      rw [← hentriesEq]
      exact hmem
    have hmemDict : (k, v) ∈ cf.obj.dictEntries := by
      rw [hobjf']
      simpa [PyObject.dictEntries] using hmem'
    have hp := Bool.and_eq_true_iff.mp (hall hmemDict)
    exact ⟨by simpa [tinyInvState] using hp.1,
      by simpa [tinyInvState] using hp.2⟩
  have hkeysFinal : ∀ k v, (k, v) ∈ entries0 →
      ∃ ps : PyStr, CellIs (tinyInvState ksFin.st.inv).base.refs.inv k (.str ps) ∧
        (fun o => heapKeyCodePoints ks.st.inv.heap o) k = ps.codePoints := by
    intro k v hmem
    have hmemSp : (k, v) ∈ dictEntriesUpsert
        (fun o => heapKeyCodePoints ks.st.inv.heap o) sp.pairs := by
      rw [hspPairs, ← hentriesEq]
      exact hmem
    obtain ⟨sk, hcp, ck, hlookck, hobjck⟩ := hstrings (k, v) hmemSp
    have hlookT' : t'.heap.lookup k = some ck := hlookck
    have hlookFin : ksFin.st.inv.heap.lookup k = some ck := by
      have hEq : ksFin.st.inv = t' := htEq
      rw [hEq]
      exact hlookT'
    refine ⟨sk, ?_, hcp⟩
    exact ⟨ck, hlookFin, hobjck⟩
  have hdenEntries :=
    ParserObjectEntriesAligned.to_denote
      (S := tinySingletons) (m := Mem.empty) (m' := Mem.empty)
      (st := tinyInvState ks.st.inv) (st' := tinyInvState ksFin.st.inv)
      (keyCP := fun o => heapKeyCodePoints ks.st.inv.heap o)
      (entries := entries0) (members := dedupObjectMembers members)
      hpay hwf hpend hlive hkeysFinal haligned
  have hdenObj : ParserValueDenotes tinySingletons Mem.empty
      (tinyInvState ksFin.st.inv) (some oRoot) (.object members) :=
    ParserValueDenotes.object (S := tinySingletons) (m := Mem.empty)
      (st := tinyInvState ksFin.st.inv) (o := oRoot)
      (entries := entries0) (ms := members)
      hcellFinalEntries hdenEntries
  have herrFin : ksFin.st.inv.err = none := by
    have h1 : ksFin.st.inv.err = ksL.st.inv.err := rfl
    have h2 : ksL.st.inv.err = ks.st.inv.err := by
      change (tinyDictInstall (ks.st.inv.alloc oRoot (.dict [])) oRoot pairs).err =
        ks.st.inv.err
      rw [tinyDictInstall_err_eq]
      rfl
    rw [h1, h2, herr]
  have hownFin : ∀ x : ObjId, ksFin.st.inv.owned.occurs x =
      ks.st.inv.owned.occurs x - (slotIds ks.st.items).occurs x +
        (if x = oRoot then 1 else 0) := by
    intro x
    have h := hoccCont x
    have hzero : (slotIds (clearedPairsSlots pairs)).occurs x = 0 := by
      rw [slotIds_clearedPairsSlots_local2]
      rfl
    rw [← hitemsL, hzero, hslots, slotIds_livePairSlots_local2] at h
    simp only [Nat.add_zero] at h
    simpa [ksFin, ksL, hslots, slotIds_livePairSlots_local2] using h
  have hslotFresh : (slotIds ks.st.items).occurs oRoot = 0 := by
    rw [hslots, slotIds_livePairSlots_local2]
    have hnot : oRoot ∉ pairIds pairs := by
      intro hmem
      have hpos := List.occurs_pos_of_mem hmem
      have hcomb := hinv.combined oRoot
      rw [hslots, slotIds_livePairSlots_local2] at hcomb
      have hownPos : 0 < ks.st.inv.owned.occurs oRoot := by omega
      have hownedMem : oRoot ∈ ks.st.inv.owned :=
        mem_of_occurs_pos_local hownPos
      have hliveO := List.all_eq_true.mp hinv.tiny.multiSafe.2.2.1 oRoot hownedMem
      unfold Heap.live at hliveO
      cases hl : ks.st.inv.heap.lookup oRoot with
      | none => rw [hl] at hliveO; cases hliveO
      | some c =>
          have hmemHeap : oRoot ∈ ks.st.inv.heap.objects :=
            List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hl)
          exact tinyFreshObjId_notMemObjects_local hmemHeap
    exact List.occurs_eq_zero_of_not_mem hnot
  have hresFin : ∀ x : ObjId, tinyResidualOwned ksFin x =
      tinyResidualOwned ks x - (slotIds ks.st.items).occurs x +
        (if x = oRoot then 1 else 0) := by
    intro x
    have hresEqKc : ksFin.kc.ids = ks.kc.ids := by
      simp [ksFin, ksL, hkcL]
    have hcomb := hinv.combined x
    unfold tinyResidualOwned
    rw [hownFin x, hresEqKc]
    by_cases hxo : x = oRoot
    · subst hxo
      rw [hslotFresh] at hcomb
      rw [hslotFresh]
      omega
    · have hif : (if x = oRoot then (1 : Nat) else 0) = 0 := if_neg hxo
      rw [hif]
      omega
  have hownRootOcc : 0 < ksFin.st.inv.owned.occurs oRoot := by
    have hownBase : ks.st.inv.owned.occurs oRoot = 0 := by
      by_cases hpos : 0 < ks.st.inv.owned.occurs oRoot
      · have hownedMem : oRoot ∈ ks.st.inv.owned :=
          mem_of_occurs_pos_local hpos
        have hliveO := List.all_eq_true.mp hinv.tiny.multiSafe.2.2.1 oRoot hownedMem
        unfold Heap.live at hliveO
        cases hl : ks.st.inv.heap.lookup oRoot with
        | none => rw [hl] at hliveO; cases hliveO
        | some c =>
            have hmemHeap : oRoot ∈ ks.st.inv.heap.objects :=
              List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hl)
            exact absurd hmemHeap tinyFreshObjId_notMemObjects_local
      · omega
    rw [hownFin oRoot, hslotFresh, hownBase]
    simp
  have hownRootMem : oRoot ∈ ksFin.st.inv.owned :=
    mem_of_occurs_pos_local hownRootOcc
  have herrRefsFin : oRoot ∉ ksFin.st.inv.errRefs := by
    unfold Invocation.errRefs
    rw [herrFin]
    simp
  have hcontFin : TinyKeyCacheContent ks.kc ks.st.inv →
      TinyKeyCacheContent ksFin.kc ksFin.st.inv := by
    intro hcont
    have hmemSingle : ∀ (b : Nat) (obj : ObjId), b < keyCacheSingleLen →
        ks.kc.single.getD b none = some obj → obj ∈ ks.kc.ids := by
      intro b obj hb hget
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
      apply List.mem_append.mpr
      right
      have hm : ks.kc.single.getD b none ∈ ks.kc.single :=
        list_getD_mem (i := b) (d := none)
          (by rw [hinv.cache.single_len]; exact hb)
      rw [hget] at hm
      exact List.mem_filterMap.mpr ⟨some obj, hm, rfl⟩
    have hmemTable : ∀ (slot : KeyCacheSlot), slot ∈ ks.kc.table →
        ∀ obj : ObjId, slot.obj = some obj → obj ∈ ks.kc.ids := by
      intro slot hmem obj hobj
      unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
      apply List.mem_append.mpr
      left
      exact List.mem_filterMap.mpr ⟨slot, hmem,
        by simpa [KeyCacheSlot.objId] using hobj⟩
    have hcellFinal : ∀ (x : ObjId) (ps : PyStr),
        CellIs ks.st.inv x (.str ps) → x ∈ ks.kc.ids →
          CellIs ksFin.st.inv x (.str ps) := by
      intro x ps hcell hmemx
      have hlive := hkeyFin.cache.live x hmemx
      cases hl : ksFin.st.inv.heap.lookup x with
      | none =>
          unfold Heap.live at hlive
          rw [hl] at hlive
          cases hlive
      | some c' =>
          rcases hcell with ⟨c, hc, hobj⟩
          have hxne : x ≠ oRoot := by
            intro hx
            have hnone : ks.st.inv.heap.lookup oRoot = none :=
              Heap.lookup_eq_none_of_not_mem_objects
                tinyFreshObjId_notMemObjects_local
            have hcO : ks.st.inv.heap.lookup oRoot = some c := by
              simpa [hx] using hc
            rw [hnone] at hcO
            cases hcO
          have hlT' : t'.heap.lookup x = some c' := by
            have hEq : ksFin.st.inv = t' := htEq
            rw [← hEq]
            exact hl
          obtain ⟨c0, hc0, hobjSame⟩ := hback x hxne c' hlT'
          rw [hc] at hc0
          injection hc0 with hceq
          refine ⟨c', hl, ?_⟩
          rw [hobjSame, ← hceq]
          exact hobj
    refine ⟨?_, ?_, ?_⟩
    · intro b obj hb hget
      obtain ⟨ps, hcell, hcp⟩ := hcont.1 b obj hb hget
      exact ⟨ps, hcellFinal obj ps hcell (hmemSingle b obj hb hget), hcp⟩
    · intro slot hmem obj hobj
      obtain ⟨ps, hcell, hcp⟩ := hcont.2.1 slot hmem obj hobj
      exact ⟨ps, hcellFinal obj ps hcell (hmemTable slot hmem obj hobj), hcp⟩
    · intro x
      simpa [ksFin] using hcont.2.2 x
  have hxLtRoot : ∀ {x : ObjId} {c : HeapObject},
      base.st.inv.heap.lookup x = some c → x ≠ oRoot := by
    intro x c hx
    have hmem := List.mem_map_of_mem (f := fun p => p.1)
      (Heap.mem_of_lookup hx)
    have hlt := tinyFreshObjId_gt_local hmem
    have hle := hpresBase.freshMono
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle)
  have hpayRaw : ∀ (x : ObjId) (c c' : HeapObject),
      ks.st.inv.heap.lookup x = some c →
      ksFin.st.inv.heap.lookup x = some c' → c'.obj = c.obj := by
    intro x c c' hc hc'
    exact hpay x c c' (by simpa [tinyInvState] using hc)
      (by simpa [tinyInvState] using hc')
  have hbackFin : ∀ (x : ObjId), x ≠ oRoot → ∀ c' : HeapObject,
      ksFin.st.inv.heap.lookup x = some c' →
      ∃ c : HeapObject, ks.st.inv.heap.lookup x = some c ∧ c'.obj = c.obj := by
    intro x hxo c' hx'
    have hxT : t'.heap.lookup x = some c' := by
      have hEq : ksFin.st.inv = t' := htEq
      rw [← hEq]
      exact hx'
    exact hback x hxo c' hxT
  have hdNotPair : oRoot ∉ pairIds pairs := by
    intro hm
    have hpos := List.occurs_pos_of_mem hm
    rw [hslots, slotIds_livePairSlots_local2] at hslotFresh
    omega
  have hfinLookOutside : ∀ (x : ObjId), x ≠ oRoot → x ∉ pairIds pairs →
      ksFin.st.inv.heap.lookup x = ks.st.inv.heap.lookup x := by
    intro x hxo hxPair
    have hlookFresh : (ks.st.inv.alloc oRoot (.dict [])).heap.lookup oRoot =
        some { obj := .dict [], refcnt := 1, immortal := false } :=
      heap_lookup_fresh_alloc ks.st.inv (.dict [])
    have hclosed0 : ∀ p ∈ heapDictEntriesAt
        (ks.st.inv.alloc oRoot (.dict [])) oRoot,
        p.1 ∈ pairIds [] ∧ p.2 ∈ pairIds [] := by
      intro p hp
      unfold heapDictEntriesAt at hp
      simp [hlookFresh, PyObject.dictEntries] at hp
    have hinst := tinyDictInstall_lookup_of_not_mem_pairIds_p24
      (inv := ks.st.inv.alloc oRoot (.dict [])) (d := oRoot)
      (pairs := pairs) (x := x) hclosed0 hxo hdNotPair hxPair
    have hallocLook : (ks.st.inv.alloc oRoot (.dict [])).heap.lookup x =
        ks.st.inv.heap.lookup x := by
      unfold Invocation.alloc
      cases hl : ks.st.inv.heap.lookup x with
      | some c => exact Heap.lookup_append_of_some hl _
      | none =>
          rw [Heap.lookup_append_of_none hl _]
          simp [hxo]
    rw [hallocLook] at hinst
    simpa [ksFin, ksL, invDict] using hinst
  have hresBaseFin : ∀ x : ObjId, x ≠ oRoot →
      tinyResidualOwned ksFin x = tinyResidualOwned base x := by
    intro x hxo
    have h1 := hresFin x
    have h2 := hresBase x
    rw [h2] at h1
    have hif : (if x = oRoot then (1 : Nat) else 0) = 0 := if_neg hxo
    rw [hif, Nat.add_zero, Nat.add_sub_cancel] at h1
    exact h1
  have hbaseKcOne : ∀ x : ObjId, x ∈ base.kc.ids →
      base.kc.ids.occurs x = 1 := by
    intro x hx
    have hle := hbaseCont.2.2 x
    have hpos := List.occurs_pos_of_mem hx
    omega
  have hbaseOwnEq : ∀ x : ObjId,
      base.st.inv.owned.occurs x =
        tinyResidualOwned base x + base.kc.ids.occurs x := by
    intro x
    have hb := hbaseInv.cache.owned_bound x
    unfold tinyResidualOwned
    rw [Nat.sub_add_cancel hb]
  have hfinOwnEq : ∀ x : ObjId, x ≠ oRoot →
      ksFin.st.inv.owned.occurs x =
        tinyResidualOwned base x + ksFin.kc.ids.occurs x := by
    intro x hxo
    have hres := hresBaseFin x hxo
    unfold tinyResidualOwned at hres ⊢
    have hb := hkeyFin.cache.owned_bound x
    rw [← hres, Nat.sub_add_cancel hb]
  have hedgeFin : ∀ x : ObjId, 0 < base.st.inv.heap.edgeCount x →
      0 < ksFin.st.inv.heap.edgeCount x := by
    intro x hpos
    obtain ⟨e, heMem, hchild⟩ :=
      Heap.exists_mem_child_of_edgeCount_pos hpos
    let y : ObjId := e.1
    let cy : HeapObject := e.2
    have heEq : e = (y, cy) := rfl
    have hlookY : base.st.inv.heap.lookup y = some cy :=
      Heap.lookup_eq_some_of_mem hbaseInv.tiny.multiSafe.1.objects_nodup
        (by simpa [heEq] using heMem)
    have hyNotCache : y ∉ base.kc.ids := by
      intro hykc
      obtain ⟨ps, hobjStr⟩ := keyCacheContent_cell_str_p24 hbaseCont
        hbaseInv.cache.single_len hykc hlookY
      have hchild' : x ∈ cy.obj.children := hchild
      rw [hobjStr] at hchild'
      simp [PyObject.children] at hchild'
    have hyNotSlot : y ∉ pairIds pairs := by
      intro hySlot
      have hrootY := hrootSlots y hySlot
      rcases hrootY with hresY | hykc
      · rcases hresY with hnone | hNone | hTrue | hFalse
        · rw [hlookY] at hnone
          cases hnone
        · have hnil := Heap.WellFormed.children_nil_of_singleton_p24
            hbaseInv.tiny.multiSafe.1 hlookY (Or.inl hNone)
          rw [hnil] at hchild
          simp at hchild
        · have hnil := Heap.WellFormed.children_nil_of_singleton_p24
            hbaseInv.tiny.multiSafe.1 hlookY (Or.inr (Or.inl hTrue))
          rw [hnil] at hchild
          simp at hchild
        · have hnil := Heap.WellFormed.children_nil_of_singleton_p24
            hbaseInv.tiny.multiSafe.1 hlookY (Or.inr (Or.inr hFalse))
          rw [hnil] at hchild
          simp at hchild
      · exact hyNotCache hykc
    have hyoRoot : y ≠ oRoot := hxLtRoot hlookY
    have hcloseY : ∃ cyK : HeapObject,
        ks.st.inv.heap.lookup y = some cyK ∧ cyK.obj = cy.obj := by
      rcases hpresBase.cell y cy hlookY with hnone | hsame
      · exact absurd (hpresBase.del_cache y cy hlookY hnone).1 hyNotCache
      · exact hsame
    obtain ⟨cyK, hcloseY, hobjSame⟩ := hcloseY
    have hfinY := hfinLookOutside y hyoRoot hyNotSlot
    rw [hcloseY] at hfinY
    have hchildFin : x ∈ cyK.obj.children := by
      rw [hobjSame]
      exact hchild
    exact Heap.edgeCount_pos_of_mem_child (Heap.mem_of_lookup hfinY) hchildFin
  have hdelBase : ∀ (x : ObjId) (c cK : HeapObject),
      base.st.inv.heap.lookup x = some c →
      ks.st.inv.heap.lookup x = some cK →
      ksFin.st.inv.heap.lookup x = none →
        x ∈ base.kc.ids ∧ TinyCellRefs base x ≤ 1 := by
    intro x c cK hbase_x hclose_x hfin_x
    have hxo : x ≠ oRoot := hxLtRoot hbase_x
    have hxPair : x ∈ pairIds pairs := by
      by_cases hmem : x ∈ pairIds pairs
      · exact hmem
      · exfalso
        have hlookEq := hfinLookOutside x hxo hmem
        rw [hclose_x] at hlookEq
        rw [hlookEq] at hfin_x
        cases hfin_x
    have hroot := hrootSlots x hxPair
    have hxk : x ∈ base.kc.ids := by
      rcases hroot with hres | hkc
      · rcases hres with hnone | hNone | hTrue | hFalse
        · rw [hbase_x] at hnone
          cases hnone
        · exfalso
          obtain ⟨e, he, -⟩ := Heap.singletonShape_some
            hkeyFin.tiny.multiSafe.1.singleton_none
          have hlo := hfin_x
          rw [hNone] at hlo
          rw [hlo] at he
          cases he
        · exfalso
          obtain ⟨e, he, -⟩ := Heap.singletonShape_some
            hkeyFin.tiny.multiSafe.1.singleton_true
          have hlo := hfin_x
          rw [hTrue] at hlo
          rw [hlo] at he
          cases he
        · exfalso
          obtain ⟨e, he, -⟩ := Heap.singletonShape_some
            hkeyFin.tiny.multiSafe.1.singleton_false
          have hlo := hfin_x
          rw [hFalse] at hlo
          rw [hlo] at he
          cases he
      · exact hkc
    refine ⟨hxk, ?_⟩
    by_cases hle : TinyCellRefs base x ≤ 1
    · exact hle
    · exfalso
      have hge : 2 ≤ TinyCellRefs base x := by omega
      have hownBase := hbaseOwnEq x
      have hkcOne := hbaseKcOne x hxk
      by_cases hresPos : 1 ≤ tinyResidualOwned base x
      · have hownF := hfinOwnEq x hxo
        have hownPos : 0 < ksFin.st.inv.owned.occurs x := by omega
        have hmemOwn := mem_of_occurs_pos_local hownPos
        have hlive := List.all_eq_true.mp hkeyFin.tiny.multiSafe.2.2.1 x hmemOwn
        unfold Heap.live at hlive
        rw [hfin_x] at hlive
        cases hlive
      · have hresZero : tinyResidualOwned base x = 0 := by omega
        have hownedBase : base.st.inv.owned.occurs x = 1 := by omega
        have hedgePos : 0 < base.st.inv.heap.edgeCount x := by
          unfold TinyCellRefs at hge
          omega
        have hlive := Heap.live_of_edgeCount_pos hkeyFin.tiny.multiSafe.1
          (hedgeFin x hedgePos)
        unfold Heap.live at hlive
        rw [hfin_x] at hlive
        cases hlive
  have hpresBaseFin : TinyHeapPreserved base ksFin := by
    refine
      { cell := ?_
        del_cache := ?_
        cacheFresh := ?_
        cacheRefs := ?_
        freshMono := ?_
        absentBelow := ?_ }
    · intro x c hbase_x
      have hxo : x ≠ oRoot := hxLtRoot hbase_x
      have hfinL := hpresBase.cell x c hbase_x
      rcases hfinL with hnoneClose | ⟨cK, hclose_x, hobjK⟩
      · cases hfin_x : ksFin.st.inv.heap.lookup x with
        | none => exact Or.inl rfl
        | some cF =>
            obtain ⟨c0, hclose0, -⟩ := hbackFin x hxo cF hfin_x
            rw [hnoneClose] at hclose0
            cases hclose0
      · cases hfin_x : ksFin.st.inv.heap.lookup x with
        | none => exact Or.inl rfl
        | some cF =>
            exact Or.inr ⟨cF, rfl, by
              rw [hpayRaw x cK cF hclose_x hfin_x, hobjK]⟩
    · intro x c hbase_x hnoneFin
      have hxo : x ≠ oRoot := hxLtRoot hbase_x
      have hclose := hpresBase.cell x c hbase_x
      rcases hclose with hnoneClose | ⟨cK, hclose_x, -⟩
      · exact ⟨(hpresBase.del_cache x c hbase_x hnoneClose).1,
          (hpresBase.del_cache x c hbase_x hnoneClose).2⟩
      · exact hdelBase x c cK hbase_x hclose_x hnoneFin
    · intro x hxF
      have hkcEq : ksFin.kc.ids = ks.kc.ids := by simp [ksFin, ksL, hkcL]
      have hxK : x ∈ ks.kc.ids := by rwa [hkcEq] at hxF
      exact hpresBase.cacheFresh x hxK
    · intro x hxk hge hxF
      have hkcEq : ksFin.kc.ids = ks.kc.ids := by simp [ksFin, ksL, hkcL]
      have hxK : x ∈ ks.kc.ids := by rwa [hkcEq] at hxF
      rcases hpresBase.cacheRefs x hxk hge hxK with hgeClose
      have hcloseLive : ks.st.inv.heap.live x = true :=
        hinv.cache.live x hxK
      obtain ⟨cK, hclose_x⟩ : ∃ cK : HeapObject,
          ks.st.inv.heap.lookup x = some cK := by
        unfold Heap.live at hcloseLive
        cases hl : ks.st.inv.heap.lookup x with
        | none => rw [hl] at hcloseLive; cases hcloseLive
        | some cK => exact ⟨cK, rfl⟩
      have hxo : x ≠ oRoot := by
        intro hEq
        rw [hEq] at hclose_x
        have hnone : ks.st.inv.heap.lookup oRoot = none :=
          Heap.lookup_eq_none_of_not_mem_objects
            (h := ks.st.inv.heap) tinyFreshObjId_notMemObjects_local
        rw [hnone] at hclose_x
        cases hclose_x
      have hownF := hfinOwnEq x hxo
      have hkcFinPos : 1 ≤ ksFin.kc.ids.occurs x := List.occurs_pos_of_mem hxF
      have hownBase := hbaseOwnEq x
      have hkcOne := hbaseKcOne x hxk
      unfold TinyCellRefs at hge ⊢
      by_cases hresPos : 1 ≤ tinyResidualOwned base x
      · omega
      · have hresZero : tinyResidualOwned base x = 0 := by omega
        have hownedBase : base.st.inv.owned.occurs x = 1 := by omega
        have hedgePos : 0 < base.st.inv.heap.edgeCount x := by omega
        have hfinEdge := hedgeFin x hedgePos
        omega
    · have hlookRoot := hlookFinal
      have hmemRoot : oRoot ∈ ksFin.st.inv.heap.objects :=
        List.mem_map_of_mem (f := fun p => p.1)
          (Heap.mem_of_lookup hlookRoot)
      have hlt := tinyFreshObjId_gt_local hmemRoot
      have hEqRoot : oRoot = freshObjId ks.st.inv := rfl
      rw [hEqRoot] at hlt
      exact Nat.le_trans hpresBase.freshMono (Nat.le_of_lt hlt)
    · intro x hlt hnoneBase
      have hnoneClose := hpresBase.absentBelow x hlt hnoneBase
      have hxo : x ≠ oRoot := by
        have hle := hpresBase.freshMono
        have hltRoot : x < oRoot := by
          have : x < freshObjId base.st.inv := hlt
          exact Nat.lt_of_lt_of_le this hle
        exact Nat.ne_of_lt hltRoot
      cases hfin_x : ksFin.st.inv.heap.lookup x with
      | none => rfl
      | some cF =>
          obtain ⟨c0, hclose0, -⟩ := hbackFin x hxo cF hfin_x
          rw [hnoneClose] at hclose0
          cases hclose0
  refine ⟨hcall, hkeyFin, ?_, ?_, ?_, ?_, ?_, herrFin, hownFin, hresFin,
    hownRootMem, herrRefsFin, hdenObj, hcontFin, hpresBaseFin⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem livePairSlots_append_local2 (a b : List (ObjId × ObjId)) :
    livePairSlots (a ++ b) = livePairSlots a ++ livePairSlots b := by
  unfold livePairSlots
  rw [List.flatMap_append]

private theorem tinyString_sound_span_p24 {bs : Bytes} {q : Nat} {v : Value}
    {next : Nat} (hq : bs[q]? = some 0x22)
    (h : tinyString bs q = some (v, next)) : q + 2 ≤ next := by
  obtain ⟨cs, hv, hstr, -⟩ := tinyString_sound hq h
  exact stringAt_span_ge hstr

/-- One object member step: execute the keyed key string call and the child
value call, restore the two slots, and return every state, cursor, denotation,
ownership, cache-content, and outer-loop-base heap fact the object loop needs. -/
private theorem tinyObjectMember_step
    (fuelOuter : Nat) {m0 : Mem} {bs : Bytes}
    {base : TinyKeyClientState} {p0 p : Nat}
    {cur : TinyKeyClientState} {pairs : List (ObjId × ObjId)}
    {members : List (List Nat × Value)}
    {cs : List Nat} {nk : Nat} {val : Value} {nv : Nat}
    (hchild : TinyValueFuelValueSpec fuelOuter)
    (hbaseInv : TinyKeyInvariant tinySingletons m0 base)
    (hbaseCont : TinyKeyCacheContent base.kc base.st.inv)
    (hinv : TinyKeyInvariant tinySingletons m0 cur)
    (hitems : cur.st.items = livePairSlots pairs)
    (herr : cur.st.inv.err = none)
    (hn : cur.st.cur.n = bs.length)
    (hbytes : cur.st.cur.bytes = tinyByteAt bs)
    (hi : cur.st.cur.i = p)
    (hbound : bs.length ≤ tinyBoundBytes)
    (hfuelOuter : fuelOuter + p ≥ bs.length + 1)
    (hdelta0 : p0 ≤ cur.st.cur.i)
    (hdelta : 4 * pairs.length ≤ cur.st.cur.i - p0)
    (hcont : TinyKeyCacheContent cur.kc cur.st.inv)
    (hpresBase : TinyHeapPreserved base cur)
    (hrootSlots : ∀ x ∈ pairIds pairs, TinyKeyRoot base x)
    (hresBase : ∀ x, tinyResidualOwned cur x =
      tinyResidualOwned base x + (slotIds cur.st.items).occurs x)
    (hmemBase : cur.st.mem = base.st.mem)
    (hdocBase : cur.st.doc = base.st.doc)
    (hcodesBase : cur.st.codes = base.st.codes)
    (hden : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState cur.st.inv) pairs members)
    (hquote : bs[p]? = some 0x22)
    (hstr : tinyString bs p = some (.string cs, nk))
    (hcolon : bs[skipFrom bs nk]? = some 0x3A)
    (hval : TinyValueAt bs (skipFrom bs (skipFrom bs nk + 1)) val nv) :
    ∃ (keyObj valObj : ObjId)
      (ksKeyOut ksValOut ksAfterWs : TinyKeyClientState),
      let ksKey := tinyContainerRestorePush ksKeyOut cur.st.items keyObj
      let ksColonWs := tinyContainerSkipWs ksKey
      let ksColon := tinyContainerAdvance ksColonWs 1
      let ksValueWs := tinyContainerSkipWs ksColon
      let ksVal := tinyContainerRestorePush ksValOut ksValueWs.st.items valObj
      tinyStringStep tinySingletons dictEnv shippedTinyValueOps true
          (tinyContainerSuspendItems cur) = (.ok keyObj, ksKeyOut) ∧
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter
          (tinyContainerSuspendItems ksValueWs) = (.ok valObj, ksValOut) ∧
      ksAfterWs = tinyContainerSkipWs ksVal ∧
      ksKeyOut.st.cur.i = nk ∧
      ksKeyOut.st.cur.n = bs.length ∧
      ksKeyOut.st.cur.bytes = tinyByteAt bs ∧
      ksColonWs.st.cur.i = skipFrom bs nk ∧
      ksColonWs.st.cur.n = bs.length ∧
      ksColonWs.st.cur.bytes = tinyByteAt bs ∧
      ksColonWs.st.cur.i < ksColonWs.st.cur.n ∧
      tinyContainerByte ksColonWs = 0x3A ∧
      ksValueWs.st.cur.i = skipFrom bs (skipFrom bs nk + 1) ∧
      ksValueWs.st.cur.n = bs.length ∧
      ksValueWs.st.cur.bytes = tinyByteAt bs ∧
      ksValueWs.st.cur.i < ksValueWs.st.cur.n ∧
      ksAfterWs.st.cur.i = skipFrom bs nv ∧
      ksAfterWs.st.cur.n = bs.length ∧
      ksAfterWs.st.cur.bytes = tinyByteAt bs ∧
      TinyKeyInvariant tinySingletons m0 ksAfterWs ∧
      ksAfterWs.st.items = livePairSlots (pairs ++ [(keyObj, valObj)]) ∧
      ksAfterWs.st.inv.err = none ∧
      ksAfterWs.st.mem = base.st.mem ∧
      ksAfterWs.st.doc = base.st.doc ∧
      ksAfterWs.st.codes = base.st.codes ∧
      TinyKeyCacheContent ksAfterWs.kc ksAfterWs.st.inv ∧
      TinyHeapPreserved base ksAfterWs ∧
      (∀ x ∈ pairIds (pairs ++ [(keyObj, valObj)]), TinyKeyRoot base x) ∧
      (∀ x, tinyResidualOwned ksAfterWs x =
        tinyResidualOwned base x +
          (slotIds ksAfterWs.st.items).occurs x) ∧
      ParserObjectEntriesDenote tinySingletons Mem.empty
        (tinyInvState ksAfterWs.st.inv) (pairs ++ [(keyObj, valObj)])
        (members ++ [(cs, val)]) ∧
      freshObjId cur.st.inv ≤ freshObjId ksAfterWs.st.inv := by
  have hp_lt : p < bs.length := (ByteString.getElem?_eq_some_iff.mp hquote).1
  have hspan : p + 2 ≤ nk := tinyString_sound_span_p24 hquote hstr
  have hcolonPos_lt : skipFrom bs nk < bs.length :=
    (ByteString.getElem?_eq_some_iff.mp hcolon).1
  have hnkle : nk ≤ bs.length := by
    have hge := tinySkipFrom_ge bs nk
    omega
  have hnklt : nk < bs.length := by
    have hge := tinySkipFrom_ge bs nk
    omega
  let q : Nat := skipFrom bs (skipFrom bs nk + 1)
  have hq_ge : p + 3 ≤ q := by
    have h1 := tinySkipFrom_ge bs nk
    have h2 := tinySkipFrom_ge bs (skipFrom bs nk + 1)
    dsimp only [q]
    omega
  have hq_lt : q < bs.length := by
    have hvlt := hval.lt_length
    simpa [q] using hvlt
  have hqnv : q < nv := by
    have hvend := TinyValueAt.lt_end hval
    simpa [q] using hvend
  have hnvg : p + 4 ≤ nv := by omega
  have hguardCur : ¬ cur.st.cur.i ≥ cur.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr hp_lt
  have hbyteKey : cur.st.cur.bytes cur.st.cur.i = 0x22 := by
    rw [hbytes, hi]
    exact tinyByteAt_eq_of_getElem? hquote
  let ksSuspCur := tinyContainerSuspendItems cur
  have hSuspInv : TinyKeyInvariant tinySingletons m0 ksSuspCur := by
    simpa [ksSuspCur] using tinyKey_suspend_invariant hinv
  have hSuspItems : ksSuspCur.st.items = [] := rfl
  have hSuspErr : ksSuspCur.st.inv.err = none := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using herr
  have hSuspN : ksSuspCur.st.cur.n = bs.length := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hn
  have hSuspB : ksSuspCur.st.cur.bytes = tinyByteAt bs := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hbytes
  have hSuspI : ksSuspCur.st.cur.i = p := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hi
  have hSuspCont : TinyKeyCacheContent ksSuspCur.kc ksSuspCur.st.inv := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hcont
  obtain ⟨keyObj, ksKeyOut, hKeyRun, hKeyOutI, hKeyDen, hKeyPost⟩ :=
    tinyStringStep_keyed_branch (m0 := m0) (ks := ksSuspCur)
      (bs := bs) (i := p) (cs := cs) (j := nk)
      hSuspInv hSuspItems hSuspErr hSuspN hSuspB hSuspI hbound hSuspCont
      hquote hstr
  rcases hKeyPost with ⟨hKeyOK, hpresKey, hcontKeyImp, hrootKey⟩
  rcases hKeyOK with ⟨hKeyInvOut, hKeyMemOut, hKeyDocOut, hKeyNOut,
    hKeyBOut, hKeyItemsOut, hKeyCodesOut, hKeyErrOut, hKeyOwned,
    hKeyErrRefs, hKeyILt, hKeyILe, hKeyResRaw⟩
  have hKeyRes : ∀ x : ObjId, tinyResidualOwned ksKeyOut x =
      tinyResidualOwned cur x + (if x = keyObj then 1 else 0) := by
    intro x
    simpa [tinyResidualOwned, ksSuspCur, tinyContainerSuspendItems]
      using hKeyResRaw x
  have hKcOut : ksKeyOut.st.cur.n = bs.length := by
    simpa [ksSuspCur, tinyContainerSuspendItems, hn] using hKeyNOut
  have hKBOut : ksKeyOut.st.cur.bytes = tinyByteAt bs := by
    simpa [ksSuspCur, tinyContainerSuspendItems, hbytes] using hKeyBOut
  have hKErrOut : ksKeyOut.st.inv.err = none := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hKeyErrOut
  have hcontKey : TinyKeyCacheContent ksKeyOut.kc ksKeyOut.st.inv :=
    hcontKeyImp hSuspCont
  have hcurLe : cur.st.cur.i ≤ bs.length := by
    rw [← hn]
    exact hinv.tiny.posLe
  have hb64 : bs.length ≤ 64 := by simpa [tinyBoundBytes_eq] using hbound
  have hcapSaved : cur.st.items.length < tinyItemCapacity := by
    have hlen : cur.st.items.length = 2 * pairs.length := by
      rw [hitems, livePairSlots_length_local2]
    rw [hlen, tinyItemCapacity_eq]
    omega
  let ksKey := tinyContainerRestorePush ksKeyOut cur.st.items keyObj
  have hinvKey : TinyKeyInvariant tinySingletons m0 ksKey :=
    tinyKey_restorePush_invariant (cur := cur) (ksChild := ksKeyOut)
      (saved := cur.st.items) (o := keyObj) hinv rfl hKeyInvOut hKeyRes
      hcapSaved hKErrOut
  have hKeyI : ksKey.st.cur.i = nk := by simpa [ksKey, tinyContainerRestorePush] using hKeyOutI
  have hKeyN : ksKey.st.cur.n = bs.length := by simpa [ksKey, tinyContainerRestorePush] using hKcOut
  have hKeyB : ksKey.st.cur.bytes = tinyByteAt bs := by
    simpa [ksKey, tinyContainerRestorePush] using hKBOut
  have hKeyLe : ksKey.st.cur.i ≤ ksKey.st.cur.n := by rw [hKeyI, hKeyN]; omega
  have hKeyItems : ksKey.st.items = cur.st.items ++ [some keyObj] := rfl
  have hKeyErr : ksKey.st.inv.err = none := by
    simpa [ksKey, tinyContainerRestorePush] using hKErrOut
  let ksColonWs := tinyContainerSkipWs ksKey
  have hColonWsI : ksColonWs.st.cur.i = skipFrom bs nk := by
    have h := tinyContainerSkipWs_cursor (ks := ksKey) hKeyB hKeyN hKeyLe
    simpa [ksColonWs, hKeyI] using h
  have hColonWsN : ksColonWs.st.cur.n = bs.length := by
    simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep, hKeyN]
  have hColonWsB : ksColonWs.st.cur.bytes = tinyByteAt bs := by
    simp [ksColonWs, tinyContainerSkipWs, tinySkipWsStep, hKeyB]
  have hColonWsLt : ksColonWs.st.cur.i < ksColonWs.st.cur.n := by
    rw [hColonWsI, hColonWsN]; exact hcolonPos_lt
  have hColonGuard : ¬ ksColonWs.st.cur.i ≥ ksColonWs.st.cur.n :=
    Nat.not_le.mpr hColonWsLt
  have hColonByte : tinyContainerByte ksColonWs = 0x3A := by
    unfold tinyContainerByte
    rw [hColonWsB, hColonWsI]
    exact tinyByteAt_eq_of_getElem? hcolon
  have hinvColonWs : TinyKeyInvariant tinySingletons m0 ksColonWs :=
    tinyContainerSkipWs_invariant hinvKey
  have hColonWsErr : ksColonWs.st.inv.err = none := by
    simpa [ksColonWs, tinyContainerSkipWs, tinySkipWsStep, ksKey,
      tinyContainerRestorePush] using hKErrOut
  have hColonWsInvEq : ksColonWs.st.inv = ksKeyOut.st.inv := rfl
  have hColonWsItems : ksColonWs.st.items = cur.st.items ++ [some keyObj] := by
    dsimp only [ksColonWs, tinyContainerSkipWs, tinySkipWsStep, ksKey,
      tinyContainerRestorePush]
  have hColonWsKcEq : ksColonWs.kc = ksKeyOut.kc := rfl
  have hcontColonWs : TinyKeyCacheContent ksColonWs.kc ksColonWs.st.inv := by
    rw [hColonWsKcEq, hColonWsInvEq]
    exact hcontKey
  let ksColon := tinyContainerAdvance ksColonWs 1
  have hColonI : ksColon.st.cur.i = skipFrom bs nk + 1 := by
    simp [ksColon, tinyContainerAdvance, hColonWsI]
  have hColonN : ksColon.st.cur.n = bs.length := by
    simp [ksColon, tinyContainerAdvance, hColonWsN]
  have hColonB : ksColon.st.cur.bytes = tinyByteAt bs := by
    simp [ksColon, tinyContainerAdvance, hColonWsB]
  have hColonLe : ksColon.st.cur.i ≤ ksColon.st.cur.n := by
    rw [hColonI, hColonN]; omega
  have hinvColon : TinyKeyInvariant tinySingletons m0 ksColon := by
    apply tinyContainerAdvance_invariant hinvColonWs
    rw [hColonWsI, hColonWsN]
    omega
  have hColonErr : ksColon.st.inv.err = none := by
    simpa [ksColon, tinyContainerAdvance] using hColonWsErr
  have hColonItems : ksColon.st.items = cur.st.items ++ [some keyObj] := by
    simpa [ksColon, tinyContainerAdvance] using hColonWsItems
  have hColonInvEq : ksColon.st.inv = ksKeyOut.st.inv := rfl
  have hColonKcEq : ksColon.kc = ksKeyOut.kc := rfl
  have hcontColon : TinyKeyCacheContent ksColon.kc ksColon.st.inv := by
    rw [hColonKcEq, hColonInvEq]
    exact hcontKey
  let ksValueWs := tinyContainerSkipWs ksColon
  have hValueWsI : ksValueWs.st.cur.i = skipFrom bs (skipFrom bs nk + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := ksColon) hColonB hColonN hColonLe
    simpa [ksValueWs, hColonI] using h
  have hValueWsN : ksValueWs.st.cur.n = bs.length := by
    simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep, hColonN]
  have hValueWsB : ksValueWs.st.cur.bytes = tinyByteAt bs := by
    simp [ksValueWs, tinyContainerSkipWs, tinySkipWsStep, hColonB]
  have hValueWsLt : ksValueWs.st.cur.i < ksValueWs.st.cur.n := by
    rw [hValueWsI, hValueWsN]
    simpa [q] using hq_lt
  have hValueWsGuard : ¬ ksValueWs.st.cur.i ≥ ksValueWs.st.cur.n :=
    Nat.not_le.mpr hValueWsLt
  have hinvValueWs : TinyKeyInvariant tinySingletons m0 ksValueWs :=
    tinyContainerSkipWs_invariant hinvColon
  have hValueWsErr : ksValueWs.st.inv.err = none := by
    simpa [ksValueWs, tinyContainerSkipWs, tinySkipWsStep, ksColon,
      tinyContainerAdvance] using hColonErr
  have hValueWsItems : ksValueWs.st.items = cur.st.items ++ [some keyObj] := by
    simpa [ksValueWs, tinyContainerSkipWs, tinySkipWsStep, ksColon,
      tinyContainerAdvance] using hColonItems
  have hValueWsInvEq : ksValueWs.st.inv = ksKeyOut.st.inv := rfl
  have hValueWsKcEq : ksValueWs.kc = ksKeyOut.kc := rfl
  have hcontValueWs : TinyKeyCacheContent ksValueWs.kc ksValueWs.st.inv := by
    rw [hValueWsKcEq, hValueWsInvEq]
    exact hcontKey
  let ksValueSusp := tinyContainerSuspendItems ksValueWs
  have hValSuspInv : TinyKeyInvariant tinySingletons m0 ksValueSusp := by
    simpa [ksValueSusp] using tinyKey_suspend_invariant hinvValueWs
  have hValSuspItems : ksValueSusp.st.items = [] := rfl
  have hValSuspErr : ksValueSusp.st.inv.err = none := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hValueWsErr
  have hValSuspN : ksValueSusp.st.cur.n = bs.length := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hValueWsN
  have hValSuspB : ksValueSusp.st.cur.bytes = tinyByteAt bs := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hValueWsB
  have hValSuspI : ksValueSusp.st.cur.i = q := by
    simpa [ksValueSusp, tinyContainerSuspendItems, q] using hValueWsI
  have hValSuspCont : TinyKeyCacheContent ksValueSusp.kc ksValueSusp.st.inv := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hcontValueWs
  have hfuelVal : fuelOuter + q ≥ bs.length + 1 := by omega
  obtain ⟨valObj, ksValOut, hValRun, hValOutI, hValOutN, hValOutB,
    hValDen, hValPost⟩ :=
    hchild (m0 := m0) (ks := ksValueSusp) (bs := bs) (i := q)
      (v := val) (j := nv) hValSuspInv hValSuspItems hValSuspErr
      hValSuspN hValSuspB hValSuspI hbound hValSuspCont hfuelVal
      (by simpa [q] using hval)
  rcases hValPost with ⟨hValOK, hpresVal, hcontValImp, hrootVal⟩
  rcases hValOK with ⟨hValInvOut, hValMemOut, hValDocOut, hValNOut,
    hValBOut, hValItemsOut, hValCodesOut, hValErrOut, hValOwned,
    hValErrRefs, hValILt, hValILe, hValResRaw⟩
  have hValRes : ∀ x : ObjId, tinyResidualOwned ksValOut x =
      tinyResidualOwned ksValueWs x + (if x = valObj then 1 else 0) := by
    intro x
    simpa [tinyResidualOwned, ksValueSusp, tinyContainerSuspendItems]
      using hValResRaw x
  have hvalOutN' : ksValOut.st.cur.n = bs.length := by
    simpa [ksValueSusp, tinyContainerSuspendItems, hValueWsN] using hValNOut
  have hvalOutB' : ksValOut.st.cur.bytes = tinyByteAt bs := by
    simpa [ksValueSusp, tinyContainerSuspendItems, hValueWsB] using hValBOut
  have hvalOutErr : ksValOut.st.inv.err = none := by
    simpa [ksValueSusp, tinyContainerSuspendItems, hValueWsErr] using hValErrOut
  have hcontValOut : TinyKeyCacheContent ksValOut.kc ksValOut.st.inv :=
    hcontValImp hValSuspCont
  have hcapSavedVal : ksValueWs.st.items.length < tinyItemCapacity := by
    rw [hValueWsItems, List.length_append]
    simp only [List.length_singleton, List.length_cons, List.length_nil]
    have hlen : cur.st.items.length = 2 * pairs.length := by
      rw [hitems, livePairSlots_length_local2]
    rw [hlen, tinyItemCapacity_eq]
    omega
  let ksVal := tinyContainerRestorePush ksValOut ksValueWs.st.items valObj
  have hinvVal : TinyKeyInvariant tinySingletons m0 ksVal :=
    tinyKey_restorePush_invariant (cur := ksValueWs) (ksChild := ksValOut)
      (saved := ksValueWs.st.items) (o := valObj) hinvValueWs rfl
      hValInvOut hValRes hcapSavedVal hvalOutErr
  have hValI : ksVal.st.cur.i = nv := by
    simpa [ksVal, tinyContainerRestorePush] using hValOutI
  have hValN : ksVal.st.cur.n = bs.length := by
    simpa [ksVal, tinyContainerRestorePush] using hvalOutN'
  have hValB : ksVal.st.cur.bytes = tinyByteAt bs := by
    simpa [ksVal, tinyContainerRestorePush] using hvalOutB'
  have hValLe : ksVal.st.cur.i ≤ ksVal.st.cur.n := by
    rw [hValI, hValN]
    have hle := hValILe
    rw [hValOutI, hvalOutN'] at hle
    exact hle
  have hValItems : ksVal.st.items = (cur.st.items ++ [some keyObj]) ++ [some valObj] := by
    dsimp only [ksVal, tinyContainerRestorePush]
    rw [hValueWsItems]
  have hValErr : ksVal.st.inv.err = none := by
    simpa [ksVal, tinyContainerRestorePush] using hvalOutErr
  let ksAfterWs := tinyContainerSkipWs ksVal
  have hAfterDef : ksAfterWs = tinyContainerSkipWs ksVal := rfl
  have hAfterI : ksAfterWs.st.cur.i = skipFrom bs nv := by
    have h := tinyContainerSkipWs_cursor (ks := ksVal) hValB hValN hValLe
    simpa [ksAfterWs, hValI] using h
  have hAfterN : ksAfterWs.st.cur.n = bs.length := by
    simp [ksAfterWs, tinyContainerSkipWs, tinySkipWsStep, hValN]
  have hAfterB : ksAfterWs.st.cur.bytes = tinyByteAt bs := by
    simp [ksAfterWs, tinyContainerSkipWs, tinySkipWsStep, hValB]
  have hinvAfter : TinyKeyInvariant tinySingletons m0 ksAfterWs :=
    tinyContainerSkipWs_invariant hinvVal
  have hAfterItems : ksAfterWs.st.items =
      livePairSlots (pairs ++ [(keyObj, valObj)]) := by
    rw [show ksAfterWs.st.items = ksVal.st.items from rfl]
    rw [hValItems, hitems, List.append_assoc]
    rw [livePairSlots_append_local2]
    simp [livePairSlots]
  have hAfterErr : ksAfterWs.st.inv.err = none := by
    simpa [ksAfterWs, tinyContainerSkipWs, tinySkipWsStep, ksVal,
      tinyContainerRestorePush] using hvalOutErr
  have hKeyMemCur : ksKeyOut.st.mem = cur.st.mem := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hKeyMemOut
  have hKeyDocCur : ksKeyOut.st.doc = cur.st.doc := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hKeyDocOut
  have hKeyCodesCur : ksKeyOut.st.codes = cur.st.codes := by
    simpa [ksSuspCur, tinyContainerSuspendItems] using hKeyCodesOut
  have hValMemWs : ksValOut.st.mem = ksValueWs.st.mem := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hValMemOut
  have hValDocWs : ksValOut.st.doc = ksValueWs.st.doc := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hValDocOut
  have hValCodesWs : ksValOut.st.codes = ksValueWs.st.codes := by
    simpa [ksValueSusp, tinyContainerSuspendItems] using hValCodesOut
  have hAfterMem : ksAfterWs.st.mem = base.st.mem := by
    rw [show ksAfterWs.st.mem = ksValOut.st.mem from rfl, hValMemWs]
    change ksValueWs.st.mem = base.st.mem
    rw [show ksValueWs.st.mem = ksKeyOut.st.mem from rfl, hKeyMemCur, hmemBase]
  have hAfterDoc : ksAfterWs.st.doc = base.st.doc := by
    rw [show ksAfterWs.st.doc = ksValOut.st.doc from rfl, hValDocWs]
    change ksValueWs.st.doc = base.st.doc
    rw [show ksValueWs.st.doc = ksKeyOut.st.doc from rfl, hKeyDocCur, hdocBase]
  have hAfterCodes : ksAfterWs.st.codes = base.st.codes := by
    rw [show ksAfterWs.st.codes = ksValOut.st.codes from rfl, hValCodesWs]
    change ksValueWs.st.codes = base.st.codes
    rw [show ksValueWs.st.codes = ksKeyOut.st.codes from rfl, hKeyCodesCur,
      hcodesBase]
  have hAfterInvEq : ksAfterWs.st.inv = ksValOut.st.inv := rfl
  have hAfterKcEq : ksAfterWs.kc = ksValOut.kc := rfl
  have hcontAfter : TinyKeyCacheContent ksAfterWs.kc ksAfterWs.st.inv := by
    rw [hAfterKcEq, hAfterInvEq]
    exact hcontValOut
  -- Outer-loop-base heap preservation and protection of the parsed prefix.
  have hbaseLive : ∀ x : ObjId, x ∈ base.kc.ids →
      base.st.inv.heap.lookup x ≠ none := by
    intro x hx
    exact heap_lookup_ne_none_of_live (hbaseInv.cache.live x hx)
  have hpCurKeyOut : TinyHeapPreserved cur ksKeyOut :=
    TinyHeapPreserved.congr_input (by simp [ksSuspCur, tinyContainerSuspendItems])
      (by simp [ksSuspCur, tinyContainerSuspendItems]) hpresKey
  have hpresBaseKeyOut : TinyHeapPreserved base ksKeyOut :=
    TinyHeapPreserved.trans hpresBase hpCurKeyOut hbaseLive
  have hKeyOutValueWsInv : ksKeyOut.st.inv = ksValueWs.st.inv := rfl
  have hKeyOutValueWsKc : ksKeyOut.kc.ids = ksValueWs.kc.ids := rfl
  have hpresBaseValueWs : TinyHeapPreserved base ksValueWs :=
    TinyHeapPreserved.congr_output hKeyOutValueWsInv hKeyOutValueWsKc
      hpresBaseKeyOut
  have hValueWsValOut : TinyHeapPreserved ksValueWs ksValOut :=
    TinyHeapPreserved.congr_input (by simp [ksValueSusp, tinyContainerSuspendItems])
      (by simp [ksValueSusp, tinyContainerSuspendItems]) hpresVal
  have hpresBaseValOut : TinyHeapPreserved base ksValOut :=
    TinyHeapPreserved.trans hpresBaseValueWs hValueWsValOut hbaseLive
  have hValOutAfterInv : ksValOut.st.inv = ksAfterWs.st.inv :=
    hAfterInvEq.symm
  have hValOutAfterKc : ksValOut.kc.ids = ksAfterWs.kc.ids := by
    rw [← hAfterKcEq]
  have hpresBaseAfter : TinyHeapPreserved base ksAfterWs :=
    TinyHeapPreserved.congr_output hValOutAfterInv hValOutAfterKc
      hpresBaseValOut
  have hpresCurValueWs : TinyHeapPreserved cur ksValueWs := by
    have h1 := TinyHeapPreserved.trans
      (TinyHeapPreserved.refl cur) hpCurKeyOut
      (fun x hx => heap_lookup_ne_none_of_live (hinv.cache.live x hx))
    -- cur → keyOut → value Ws via congr_output
    have hkeyOutValueKcIds : ksKeyOut.kc.ids = ksValueWs.kc.ids :=
      hKeyOutValueWsKc
    exact TinyHeapPreserved.congr_output hKeyOutValueWsInv
      hkeyOutValueKcIds h1
  have hpresCurValOut : TinyHeapPreserved cur ksValOut :=
    TinyHeapPreserved.trans hpresCurValueWs hValueWsValOut
      (fun x hx => heap_lookup_ne_none_of_live (hinv.cache.live x hx))
  -- Protect all previously processed pair cells in cur.
  have hprotCur : ∀ p ∈ pairs,
      TinyCellProtected cur p.1 ∧ TinyCellProtected cur p.2 := by
    intro pp hp
    constructor
    · apply TinyCellProtected.of_slot_p24 hinv
      rw [hitems, slotIds_livePairSlots_local2]
      exact mem_pairIds_fst hp
    · apply TinyCellProtected.of_slot_p24 hinv
      rw [hitems, slotIds_livePairSlots_local2]
      exact mem_pairIds_snd hp
  have hdenValOut : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState ksValOut.st.inv) pairs members :=
    ParserObjectEntriesDenote.transport_tinyHeap (S := tinySingletons)
      (m0 := m0) (m := Mem.empty) (ks := cur) (ks' := ksValOut)
      hinv hpresCurValOut hprotCur hden
  have hdenAfter : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState ksAfterWs.st.inv) pairs members := by
    simpa [hValOutAfterInv] using hdenValOut
  -- Key denotation, its cell, and its protection through the value call.
  unfold TinyValueDenotes at hKeyDen
  cases hKeyDen with
  | string o ps _ hcellKeyOut hcpKey =>
      have hKeyInvOutValue : ksKeyOut.st.inv = ksValueWs.st.inv :=
        hKeyOutValueWsInv
      have hcellKeyWs : CellIs ksValueWs.st.inv keyObj (.str ps) := by
        rw [← hKeyInvOutValue]
        exact hcellKeyOut
      have hcellKeySusp : CellIs ksValueSusp.st.inv keyObj (.str ps) := by
        simpa [ksValueSusp, tinyContainerSuspendItems] using hcellKeyWs
      have hprotKeyWs : TinyCellProtected ksValueWs keyObj := by
        apply TinyCellProtected.of_slot_p24 hinvValueWs
        rw [hValueWsItems, slotIds_append, slotIds_singleton]
        simp
      have hprotKeySusp : TinyCellProtected ksValueSusp keyObj := by
        simpa [TinyCellProtected, TinyCellRefs, ksValueSusp,
          tinyContainerSuspendItems] using hprotKeyWs
      rcases hcellKeySusp with ⟨ckKey, hlookKeySusp, hobjKeySusp⟩
      rcases TinyHeapPreserved.cell_preserved hpresVal hlookKeySusp
          hprotKeySusp with ⟨ckVal, hlookKeyVal, hobjKeyVal⟩
      have hcellKeyAfter : CellIs ksAfterWs.st.inv keyObj (.str ps) := by
        refine ⟨ckVal, ?_, ?_⟩
        · rw [← hValOutAfterInv]
          exact hlookKeyVal
        · rw [hobjKeyVal, hobjKeySusp]
      have hvalDenAfter : ParserValueDenotes tinySingletons Mem.empty
          (tinyInvState ksAfterWs.st.inv) (some valObj) val := by
        unfold TinyValueDenotes at hValDen
        simpa [hValOutAfterInv] using hValDen
      have hdenNew := ParserObjectEntriesDenote.snocPair
        (S := tinySingletons) (m := Mem.empty)
        (st := tinyInvState ksAfterWs.st.inv) hdenAfter
        ⟨ps, hcellKeyAfter, hcpKey⟩ hvalDenAfter
      -- Slot provenance for the new pair.
      have hPresBaseSusp : TinyHeapPreserved base ksSuspCur :=
        TinyHeapPreserved.congr_output
          (by simp [ksSuspCur, tinyContainerSuspendItems])
          (by simp [ksSuspCur, tinyContainerSuspendItems]) hpresBase
      have hrootKeyBase : TinyKeyRoot base keyObj :=
        TinyKeyRoot.of_heapPreserved_p24 hPresBaseSusp hrootKey
      have hPresBaseValueSusp : TinyHeapPreserved base ksValueSusp :=
        TinyHeapPreserved.congr_output
          (by simp [ksValueSusp, tinyContainerSuspendItems])
          (by simp [ksValueSusp, tinyContainerSuspendItems]) hpresBaseValueWs
      have hrootValBase : TinyKeyRoot base valObj :=
        TinyKeyRoot.of_heapPreserved_p24 hPresBaseValueSusp (Or.inl hrootVal)
      have hrootSlotsNew : ∀ x ∈ pairIds (pairs ++ [(keyObj, valObj)]),
          TinyKeyRoot base x := by
        intro x hx
        rcases (mem_pairIds_append_p24).mp hx with hxOld | hxNew
        · exact hrootSlots x hxOld
        · have hx' : x = keyObj ∨ x = valObj := by simpa [pairIds] using hxNew
          rcases hx' with rfl | rfl
          · exact hrootKeyBase
          · exact hrootValBase
      -- Residual ownership counts.
      have hResValOut : ∀ x, tinyResidualOwned ksValOut x =
          tinyResidualOwned base x + (slotIds cur.st.items).occurs x +
            (if x = keyObj then 1 else 0) + (if x = valObj then 1 else 0) := by
        intro x
        have hkey := hKeyRes x
        have hvalRes := hValRes x
        have hresCur := hresBase x
        have hKeyWsEq : tinyResidualOwned ksValueWs x =
            tinyResidualOwned ksKeyOut x := by
          simp [tinyResidualOwned, ksValueWs, ksColon, ksColonWs, ksKey,
            tinyContainerRestorePush, tinyContainerSkipWs, tinyContainerAdvance,
            tinySkipWsStep]
        rw [hvalRes, hKeyWsEq, hkey, hresCur]
      have hResAfter : ∀ x, tinyResidualOwned ksAfterWs x =
          tinyResidualOwned base x + (slotIds cur.st.items).occurs x +
            (if x = keyObj then 1 else 0) + (if x = valObj then 1 else 0) := by
        intro x
        have h1 : tinyResidualOwned ksAfterWs x = tinyResidualOwned ksValOut x := by
          simp [tinyResidualOwned, ksAfterWs, ksVal, ksValueWs, ksColon,
            ksColonWs, ksKey, tinyContainerRestorePush, tinyContainerSkipWs,
            tinyContainerAdvance, tinySkipWsStep]
        rw [h1, hResValOut x]
      have hOccAdd : ∀ x, (slotIds ksAfterWs.st.items).occurs x =
          (slotIds cur.st.items).occurs x +
            (if x = keyObj then 1 else 0) + (if x = valObj then 1 else 0) := by
        intro x
        have hform : ksAfterWs.st.items =
            (cur.st.items ++ [some keyObj]) ++ [some valObj] := by
          rw [show ksAfterWs.st.items = ksVal.st.items from by
            simp [ksAfterWs, tinyContainerSkipWs, tinySkipWsStep]]
          exact hValItems
        rw [hform, slotIds_append, slotIds_append, slotIds_singleton,
          slotIds_singleton, occurs_append_local, occurs_append_local,
          occurs_singleton_local, occurs_singleton_local]
        by_cases hk : x = keyObj <;> by_cases hv : x = valObj
        · rw [if_pos hk, if_pos hv, if_pos hk.symm, if_pos hv.symm]
        · have hv' : ¬ x = valObj := hv
          have hv'' : ¬ valObj = x := fun h => hv h.symm
          rw [if_pos hk, if_neg hv', if_pos hk.symm, if_neg hv'']
        · have hk' : ¬ x = keyObj := hk
          have hk'' : ¬ keyObj = x := fun h => hk h.symm
          rw [if_neg hk', if_pos hv, if_neg hk'', if_pos hv.symm]
        · have hk' : ¬ x = keyObj := hk
          have hk'' : ¬ keyObj = x := fun h => hk h.symm
          have hv' : ¬ x = valObj := hv
          have hv'' : ¬ valObj = x := fun h => hv h.symm
          rw [if_neg hk', if_neg hv', if_neg hk'', if_neg hv'']
      have hResFinal : ∀ x, tinyResidualOwned ksAfterWs x =
          tinyResidualOwned base x + (slotIds ksAfterWs.st.items).occurs x := by
        intro x
        rw [hResAfter x, hOccAdd x]
        omega
      -- Fresh-object frontier monotonicity.
      have hfreshLe : freshObjId cur.st.inv ≤ freshObjId ksAfterWs.st.inv := by
        have h1 : freshObjId cur.st.inv ≤ freshObjId ksKeyOut.st.inv := by
          simpa [ksSuspCur, tinyContainerSuspendItems] using hpresKey.freshMono
        have h2 : freshObjId ksKeyOut.st.inv = freshObjId ksValueSusp.st.inv := rfl
        have h5 : freshObjId ksValOut.st.inv = freshObjId ksAfterWs.st.inv := rfl
        calc
          freshObjId cur.st.inv ≤ freshObjId ksKeyOut.st.inv := h1
          _ = freshObjId ksValueSusp.st.inv := h2
          _ ≤ freshObjId ksValOut.st.inv := hpresVal.freshMono
          _ = freshObjId ksAfterWs.st.inv := h5
      refine ⟨keyObj, valObj, ksKeyOut, ksValOut, ksAfterWs, ?_⟩
      refine ⟨hKeyRun, hValRun, hAfterDef, hKeyOutI, hKcOut, hKBOut,
        hColonWsI, hColonWsN, hColonWsB, hColonWsLt, hColonByte,
        hValueWsI, hValueWsN, hValueWsB, hValueWsLt, hAfterI, hAfterN,
        hAfterB, hinvAfter, hAfterItems, hAfterErr, hAfterMem, hAfterDoc,
        hAfterCodes, hcontAfter, hpresBaseAfter, hrootSlotsNew, hResFinal,
        hdenNew, hfreshLe⟩

private def TinyObjectLoopClaim (fuelOuter : Nat) (m0 : Mem) (bs : Bytes)
    (base : TinyKeyClientState) (p0 : Nat) (p : Nat)
    (pairs : List (ObjId × ObjId)) (members : List (List Nat × Value))
    (ms : List (List Nat × Value)) (k : Nat) : Prop :=
  ∀ (hchild : TinyValueFuelValueSpec fuelOuter)
    (hbaseInv : TinyKeyInvariant tinySingletons m0 base)
    (hbaseCont : TinyKeyCacheContent base.kc base.st.inv)
    (loopFuel : Nat) (cur : TinyKeyClientState),
    TinyKeyInvariant tinySingletons m0 cur →
    cur.st.items = livePairSlots pairs →
    cur.st.inv.err = none →
    cur.st.cur.n = bs.length →
    cur.st.cur.bytes = tinyByteAt bs →
    cur.st.cur.i = p →
    bs.length ≤ tinyBoundBytes →
    fuelOuter + p ≥ bs.length + 1 →
    p0 ≤ cur.st.cur.i →
    4 * pairs.length ≤ cur.st.cur.i - p0 →
    bs.length - p + 1 ≤ loopFuel →
    TinyKeyCacheContent cur.kc cur.st.inv →
    TinyHeapPreserved base cur →
    (∀ x ∈ pairIds pairs, TinyKeyRoot base x) →
    (∀ x, tinyResidualOwned cur x =
      tinyResidualOwned base x + (slotIds cur.st.items).occurs x) →
    cur.st.mem = base.st.mem →
    cur.st.doc = base.st.doc →
    cur.st.codes = base.st.codes →
    ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState cur.st.inv) pairs members →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyObjectLoop tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
        (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
        loopFuel cur = (.ok o, ks') ∧
      ks'.st.cur.i = k + 1 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      ks'.st.items = [] ∧
      ks'.st.inv.err = none ∧
      TinyKeyInvariant tinySingletons m0 ks' ∧
      ks'.st.mem = base.st.mem ∧
      ks'.st.doc = base.st.doc ∧
      ks'.st.codes = base.st.codes ∧
      (∀ x : ObjId, tinyResidualOwned ks' x =
        tinyResidualOwned base x + (if x = o then 1 else 0)) ∧
      o ∈ ks'.st.inv.owned ∧
      o ∉ ks'.st.inv.errRefs ∧
      cur.st.cur.i < ks'.st.cur.i ∧
      ks'.st.cur.i ≤ ks'.st.cur.n ∧
      TinyHeapPreserved base ks' ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.object (members ++ ms)) ∧
      TinyKeyCacheContent ks'.kc ks'.st.inv ∧
      freshObjId cur.st.inv ≤ o

private theorem tinyObjectLoop_last_step (fuelOuter : Nat) {m0 : Mem}
    {bs : Bytes} {base : TinyKeyClientState} {p0 p : Nat}
    {pairs : List (ObjId × ObjId)} {members : List (List Nat × Value)}
    {cs : List Nat} {nk : Nat} {val : Value} {nv : Nat}
    (hquote : bs[p]? = some 0x22)
    (hstr : tinyString bs p = some (.string cs, nk))
    (hcolon : bs[skipFrom bs nk]? = some 0x3A)
    (hval : TinyValueAt bs (skipFrom bs (skipFrom bs nk + 1)) val nv)
    (hclose : bs[skipFrom bs nv]? = some 0x7D) :
    TinyObjectLoopClaim fuelOuter m0 bs base p0 p pairs members
      [(cs, val)] (skipFrom bs nv) := by
  intro hchild hbaseInv hbaseCont loopFuel cur hinv hitems herr hn hbytes hi
    hbound hfuelOuter hdelta0 hdelta hloopFuel hcont hpresBase hrootSlots
    hresBase hmemBase hdocBase hcodesBase hden
  have hp_lt : p < bs.length := (ByteString.getElem?_eq_some_iff.mp hquote).1
  have hcloseLt : skipFrom bs nv < bs.length :=
    (ByteString.getElem?_eq_some_iff.mp hclose).1
  have hguardCur : ¬ cur.st.cur.i ≥ cur.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr hp_lt
  have hbyteKey : cur.st.cur.bytes cur.st.cur.i = 0x22 := by
    rw [hbytes, hi]
    exact tinyByteAt_eq_of_getElem? hquote
  have hbyteNot : ¬ tinyContainerByte cur ≠ 0x22 := by
    intro h
    exact h hbyteKey
  have hloopPos : 1 ≤ loopFuel := by
    have : 1 ≤ bs.length - p := by omega
    omega
  obtain ⟨lf, hlf⟩ : ∃ lf, loopFuel = lf + 1 := ⟨loopFuel - 1, by omega⟩
  subst loopFuel
  obtain ⟨keyObj, valObj, ksKeyOut, ksValOut, ksAfterWs, hMember⟩ :=
    tinyObjectMember_step fuelOuter (hchild := hchild)
      (hbaseInv := hbaseInv) (hbaseCont := hbaseCont) (hinv := hinv)
      (hitems := hitems) (herr := herr) (hn := hn) (hbytes := hbytes)
      (hi := hi) (hbound := hbound) (hfuelOuter := hfuelOuter)
      (hdelta0 := hdelta0) (hdelta := hdelta) (hcont := hcont)
      (hpresBase := hpresBase) (hrootSlots := hrootSlots)
      (hresBase := hresBase) (hmemBase := hmemBase)
      (hdocBase := hdocBase) (hcodesBase := hcodesBase) (hden := hden)
      (hquote := hquote) (hstr := hstr) (hcolon := hcolon) (hval := hval)
  dsimp only at hMember
  rcases hMember with ⟨hKeyRun, hValRun, hAfterDef, hKeyOutI, hKcOut,
    hKBOut, hColonWsI, hColonWsN, hColonWsB, hColonWsLt, hColonByte,
    hValueWsI, hValueWsN, hValueWsB, hValueWsLt, hAfterI, hAfterN,
    hAfterB, hinvAfter, hAfterItems, hAfterErr, hAfterMem, hAfterDoc,
    hAfterCodes, hcontAfter, hpresBaseAfter, hrootSlotsNew, hResFinal,
    hdenNew, hfreshLe⟩
  subst ksAfterWs
  have hColonGuard : ¬
      (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)).st.cur.i ≥
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)).st.cur.n :=
    Nat.not_le.mpr hColonWsLt
  have hColonByteNot : ¬
      tinyContainerByte
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) ≠ 0x3A := by
    intro h
    exact h hColonByte
  have hValueGuard : ¬
      (tinyContainerSkipWs (tinyContainerAdvance
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.cur.i ≥
        (tinyContainerSkipWs (tinyContainerAdvance
          (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.cur.n :=
    Nat.not_le.mpr hValueWsLt
  have hAfterGuard : ¬
      (tinyContainerSkipWs (tinyContainerRestorePush ksValOut
        (tinyContainerSkipWs (tinyContainerAdvance
          (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.items
        valObj)).st.cur.i ≥
      (tinyContainerSkipWs (tinyContainerRestorePush ksValOut
        (tinyContainerSkipWs (tinyContainerAdvance
          (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.items
        valObj)).st.cur.n := by
    apply Nat.not_le.mpr
    rw [hAfterI, hAfterN]
    exact hcloseLt
  let afterRaw : TinyKeyClientState :=
    tinyContainerSkipWs (tinyContainerRestorePush ksValOut
      (tinyContainerSkipWs (tinyContainerAdvance
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.items
      valObj)
  have hAfterI' : afterRaw.st.cur.i = skipFrom bs nv := hAfterI
  have hAfterN' : afterRaw.st.cur.n = bs.length := hAfterN
  have hAfterB' : afterRaw.st.cur.bytes = tinyByteAt bs := hAfterB
  have hAfterClose : tinyContainerByte afterRaw = 0x7D := by
    unfold tinyContainerByte
    rw [hAfterB', hAfterI']
    exact tinyByteAt_eq_of_getElem? hclose
  have hAfterItems' : afterRaw.st.items =
      livePairSlots (pairs ++ [(keyObj, valObj)]) := hAfterItems
  have hAfterErr' : afterRaw.st.inv.err = none := hAfterErr
  have hAfterInv : TinyKeyInvariant tinySingletons m0 afterRaw := hinvAfter
  have hAfterMem' : afterRaw.st.mem = base.st.mem := hAfterMem
  have hAfterDoc' : afterRaw.st.doc = base.st.doc := hAfterDoc
  have hAfterCodes' : afterRaw.st.codes = base.st.codes := hAfterCodes
  have hAfterCont : TinyKeyCacheContent afterRaw.kc afterRaw.st.inv := hcontAfter
  have hAfterPres : TinyHeapPreserved base afterRaw := hpresBaseAfter
  have hAfterRoots : ∀ x ∈ pairIds (pairs ++ [(keyObj, valObj)]),
      TinyKeyRoot base x := hrootSlotsNew
  have hAfterRes : ∀ x, tinyResidualOwned afterRaw x =
      tinyResidualOwned base x + (slotIds afterRaw.st.items).occurs x := hResFinal
  have hAfterDen : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState afterRaw.st.inv) (pairs ++ [(keyObj, valObj)])
      (members ++ [(cs, val)]) := hdenNew
  let ksClose : TinyKeyClientState := tinyContainerAdvance afterRaw 1
  have hCloseI : ksClose.st.cur.i = skipFrom bs nv + 1 := by
    simp [ksClose, tinyContainerAdvance, hAfterI']
  have hCloseN : ksClose.st.cur.n = bs.length := by
    simp [ksClose, tinyContainerAdvance, hAfterN']
  have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
    simp [ksClose, tinyContainerAdvance, hAfterB']
  have hinvClose : TinyKeyInvariant tinySingletons m0 ksClose := by
    apply tinyContainerAdvance_invariant hAfterInv
    rw [hAfterI', hAfterN']
    omega
  have hCloseErr : ksClose.st.inv.err = none := by
    simpa [ksClose, tinyContainerAdvance] using hAfterErr'
  have hCloseItems : ksClose.st.items = livePairSlots (pairs ++ [(keyObj, valObj)]) := by
    simpa [ksClose, tinyContainerAdvance] using hAfterItems'
  have hCloseCont : TinyKeyCacheContent ksClose.kc ksClose.st.inv := by
    simpa [ksClose, tinyContainerAdvance] using hAfterCont
  have hClosePres : TinyHeapPreserved base ksClose :=
    TinyHeapPreserved.congr_output (by rfl) (by rfl) hAfterPres
  have hCloseRoots : ∀ x ∈ pairIds (pairs ++ [(keyObj, valObj)]),
      TinyKeyRoot base x := hAfterRoots
  have hCloseRes : ∀ x, tinyResidualOwned ksClose x =
      tinyResidualOwned base x + (slotIds ksClose.st.items).occurs x := by
    intro x
    simpa [tinyResidualOwned, ksClose, tinyContainerAdvance] using hAfterRes x
  have hCloseDen : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState ksClose.st.inv) (pairs ++ [(keyObj, valObj)])
      (members ++ [(cs, val)]) := by
    simpa [ksClose, tinyContainerAdvance] using hAfterDen
  have hPost := shipped_newDict_post_data
    (m0 := m0) (base := base) (ks := ksClose)
    (pairs := pairs ++ [(keyObj, valObj)])
    (members := members ++ [(cs, val)])
    hbaseInv hbaseCont hClosePres hCloseRoots hCloseRes hinvClose
    hCloseItems hCloseErr hCloseDen
  dsimp only at hPost
  rcases hPost with ⟨hcallFin, hkeyFin, hmemFin, hdocFin, hcurFin, hcodesFin,
    hitemsFin, herrFin, hownFin, hresFin, hownRoot, herrRefsFin, hdenObj,
    hcontFin, hpresFin⟩
  let oRoot := freshObjId ksClose.st.inv
  let ksFin : TinyKeyClientState :=
    { ksClose with st := { ksClose.st with
        inv := tinyDictInstall (ksClose.st.inv.alloc oRoot (.dict [])) oRoot
          (pairs ++ [(keyObj, valObj)]),
        items := [] } }
  have hfinRun : tinyContainerFinishResult
      (shippedTinyValueOps.newDict ksClose ksClose.st.items) =
      (.ok oRoot, ksFin) := by
    rw [hcallFin]
    rfl
  have hloopEq : tinyObjectLoop tinySingletons dictEnv shippedTinyValueOps
      (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
      (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
      (lf + 1) cur = (.ok oRoot, ksFin) := by
    simp only [tinyObjectLoop]
    rw [if_neg hguardCur]
    rw [if_neg hbyteNot]
    try dsimp only
    rw [hKeyRun]
    try dsimp only
    rw [if_neg hColonGuard]
    rw [if_neg hColonByteNot]
    try dsimp only
    rw [hValRun]
    try dsimp only
    rw [if_neg hValueGuard]
    try dsimp only
    rw [if_neg hAfterGuard]
    try dsimp only
    rw [if_pos hAfterClose]
    change tinyContainerFinishResult
      (shippedTinyValueOps.newDict
        (tinyContainerAdvance afterRaw 1)
        (tinyContainerAdvance afterRaw 1).st.items) = _
    rw [hfinRun]
  refine ⟨oRoot, ksFin, hloopEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ksFin.st.cur.i = ksClose.st.cur.i from by
      simp [ksFin, ksClose, tinyContainerAdvance, oRoot]]; rw [hCloseI]
  · rw [show ksFin.st.cur.n = ksClose.st.cur.n from by
      simp [ksFin]]; rw [hCloseN]
  · rw [show ksFin.st.cur.bytes = ksClose.st.cur.bytes from by
      simp [ksFin]]; rw [hCloseB]
  · simp [ksFin]
  · rw [show ksFin.st.inv = tinyDictInstall
        (ksClose.st.inv.alloc oRoot (.dict [])) oRoot
        (pairs ++ [(keyObj, valObj)]) from rfl]
    simpa [ksFin, ksClose, oRoot] using herrFin
  · simpa [ksFin, ksClose, oRoot] using hkeyFin
  · simpa [ksFin, ksClose, tinyContainerAdvance] using hAfterMem'
  · simpa [ksFin, ksClose, tinyContainerAdvance] using hAfterDoc'
  · simpa [ksFin, ksClose, tinyContainerAdvance] using hAfterCodes'
  · intro x
    have hks : tinyResidualOwned ksClose x =
        tinyResidualOwned base x + (slotIds ksClose.st.items).occurs x := by
      simpa [tinyResidualOwned, ksClose, tinyContainerAdvance] using hAfterRes x
    have h := hresFin x
    rw [h, hks]
    by_cases hxo : x = oRoot
    · subst hxo
      have hsub : (slotIds ksClose.st.items).occurs oRoot = 0 := by
        have hnot : oRoot ∉ slotIds ksClose.st.items := by
          simpa [oRoot] using
            (freshObjId_notMem_of_inv (hinv := hinvClose)
              (l := slotIds ksClose.st.items) hinvClose.tiny.slotBound)
        exact List.occurs_eq_zero_of_not_mem hnot
      rw [if_pos rfl, hsub]
      omega
    · rw [if_neg hxo]
      omega
  · simpa [ksFin, ksClose, oRoot] using hownRoot
  · simpa [ksFin, ksClose, oRoot] using herrRefsFin
  · rw [show ksFin.st.cur.i = ksClose.st.cur.i from by simp [ksFin]]
    rw [hCloseI, hi]
    have h := TinyValueAt.lt_end hval
    have hge := tinySkipFrom_ge bs (skipFrom bs nk + 1)
    have hspan := tinyString_sound_span_p24 hquote hstr
    have hge2 := tinySkipFrom_ge bs nk
    have hge3 := tinySkipFrom_ge bs nv
    omega
  · rw [show ksFin.st.cur.i = ksClose.st.cur.i from by simp [ksFin]]
    rw [show ksFin.st.cur.n = ksClose.st.cur.n from by simp [ksFin]]
    rw [hCloseI, hCloseN]
    omega
  · simpa [ksFin, ksClose, oRoot] using hpresFin
  · simpa [ksFin, ksClose, oRoot] using hdenObj
  · apply hcontFin
    simpa [ksClose, tinyContainerAdvance] using hAfterCont
  · rw [show oRoot = freshObjId ksClose.st.inv from rfl]
    have hEq : freshObjId ksClose.st.inv = freshObjId afterRaw.st.inv := by
      simp [ksClose, tinyContainerAdvance]
    rw [hEq]
    exact hfreshLe
private theorem tinyObjectLoop_cons_step (fuelOuter : Nat) {m0 : Mem}
    {bs : Bytes} {base : TinyKeyClientState} {p0 p : Nat}
    {pairs : List (ObjId × ObjId)} {members : List (List Nat × Value)}
    {cs : List Nat} {nk : Nat} {val : Value} {nv : Nat}
    {msTail : List (List Nat × Value)} {k : Nat}
    (hquote : bs[p]? = some 0x22)
    (hstr : tinyString bs p = some (.string cs, nk))
    (hcolon : bs[skipFrom bs nk]? = some 0x3A)
    (hval : TinyValueAt bs (skipFrom bs (skipFrom bs nk + 1)) val nv)
    (hcomma : bs[skipFrom bs nv]? = some 0x2C)
    (htail : TinyMembersAt bs (skipFrom bs (skipFrom bs nv + 1)) msTail k)
    (ih : ∀ (p0 : Nat) (base : TinyKeyClientState)
      (pairs : List (ObjId × ObjId)) (members : List (List Nat × Value)),
      TinyObjectLoopClaim fuelOuter m0 bs base p0
        (skipFrom bs (skipFrom bs nv + 1)) pairs members msTail k) :
    TinyObjectLoopClaim fuelOuter m0 bs base p0 p pairs members
      ((cs, val) :: msTail) k := by
  intro hchild hbaseInv hbaseCont loopFuel cur hinv hitems herr hn hbytes hi
    hbound hfuelOuter hdelta0 hdelta hloopFuel hcont hpresBase hrootSlots
    hresBase hmemBase hdocBase hcodesBase hden
  have hp_lt : p < bs.length := (ByteString.getElem?_eq_some_iff.mp hquote).1
  have hcommaLt : skipFrom bs nv < bs.length :=
    (ByteString.getElem?_eq_some_iff.mp hcomma).1
  have hnextLt : skipFrom bs (skipFrom bs nv + 1) < bs.length :=
    TinyMembersAt.start_lt_length htail
  have hnextGeP : p + 4 ≤ skipFrom bs (skipFrom bs nv + 1) := by
    have hspan := tinyString_sound_span_p24 hquote hstr
    have hge2 := tinySkipFrom_ge bs nk
    have hge := tinySkipFrom_ge bs (skipFrom bs nk + 1)
    have hvend := TinyValueAt.lt_end hval
    have hge3 := tinySkipFrom_ge bs nv
    have hge4 := tinySkipFrom_ge bs (skipFrom bs nv + 1)
    omega
  have hguardCur : ¬ cur.st.cur.i ≥ cur.st.cur.n := by
    rw [hi, hn]
    exact Nat.not_le.mpr hp_lt
  have hbyteKey : cur.st.cur.bytes cur.st.cur.i = 0x22 := by
    rw [hbytes, hi]
    exact tinyByteAt_eq_of_getElem? hquote
  have hbyteNot : ¬ tinyContainerByte cur ≠ 0x22 := by
    intro h
    exact h hbyteKey
  have hloopPos : 1 ≤ loopFuel := by
    have : 1 ≤ bs.length - p := by omega
    omega
  obtain ⟨lf, hlf⟩ : ∃ lf, loopFuel = lf + 1 := ⟨loopFuel - 1, by omega⟩
  subst loopFuel
  obtain ⟨keyObj, valObj, ksKeyOut, ksValOut, ksAfterWs, hMember⟩ :=
    tinyObjectMember_step fuelOuter (hchild := hchild)
      (hbaseInv := hbaseInv) (hbaseCont := hbaseCont) (hinv := hinv)
      (hitems := hitems) (herr := herr) (hn := hn) (hbytes := hbytes)
      (hi := hi) (hbound := hbound) (hfuelOuter := hfuelOuter)
      (hdelta0 := hdelta0) (hdelta := hdelta) (hcont := hcont)
      (hpresBase := hpresBase) (hrootSlots := hrootSlots)
      (hresBase := hresBase) (hmemBase := hmemBase)
      (hdocBase := hdocBase) (hcodesBase := hcodesBase) (hden := hden)
      (hquote := hquote) (hstr := hstr) (hcolon := hcolon) (hval := hval)
  dsimp only at hMember
  rcases hMember with ⟨hKeyRun, hValRun, hAfterDef, hKeyOutI, hKcOut,
    hKBOut, hColonWsI, hColonWsN, hColonWsB, hColonWsLt, hColonByte,
    hValueWsI, hValueWsN, hValueWsB, hValueWsLt, hAfterI, hAfterN,
    hAfterB, hinvAfter, hAfterItems, hAfterErr, hAfterMem, hAfterDoc,
    hAfterCodes, hcontAfter, hpresBaseAfter, hrootSlotsNew, hResFinal,
    hdenNew, hfreshLe⟩
  subst ksAfterWs
  have hColonGuard : ¬
      (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)).st.cur.i ≥
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)).st.cur.n :=
    Nat.not_le.mpr hColonWsLt
  have hColonByteNot : ¬
      tinyContainerByte
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) ≠ 0x3A := by
    intro h
    exact h hColonByte
  have hValueGuard : ¬
      (tinyContainerSkipWs (tinyContainerAdvance
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.cur.i ≥
        (tinyContainerSkipWs (tinyContainerAdvance
          (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.cur.n :=
    Nat.not_le.mpr hValueWsLt
  have hAfterGuard : ¬
      (tinyContainerSkipWs (tinyContainerRestorePush ksValOut
        (tinyContainerSkipWs (tinyContainerAdvance
          (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.items
        valObj)).st.cur.i ≥
      (tinyContainerSkipWs (tinyContainerRestorePush ksValOut
        (tinyContainerSkipWs (tinyContainerAdvance
          (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.items
        valObj)).st.cur.n := by
    apply Nat.not_le.mpr
    rw [hAfterI, hAfterN]
    exact hcommaLt
  let afterRaw : TinyKeyClientState :=
    tinyContainerSkipWs (tinyContainerRestorePush ksValOut
      (tinyContainerSkipWs (tinyContainerAdvance
        (tinyContainerSkipWs (tinyContainerRestorePush ksKeyOut cur.st.items keyObj)) 1)).st.items
      valObj)
  have hAfterI' : afterRaw.st.cur.i = skipFrom bs nv := hAfterI
  have hAfterN' : afterRaw.st.cur.n = bs.length := hAfterN
  have hAfterB' : afterRaw.st.cur.bytes = tinyByteAt bs := hAfterB
  have hAfterByte : tinyContainerByte afterRaw = 0x2C := by
    unfold tinyContainerByte
    rw [hAfterB', hAfterI']
    exact tinyByteAt_eq_of_getElem? hcomma
  have hAfterNotClose : ¬ tinyContainerByte afterRaw = 0x7D := by
    rw [hAfterByte]
    decide
  have hAfterNotComma : ¬ tinyContainerByte afterRaw ≠ 0x2C := by
    intro h
    exact h hAfterByte
  have hAfterItems' : afterRaw.st.items =
      livePairSlots (pairs ++ [(keyObj, valObj)]) := hAfterItems
  have hAfterErr' : afterRaw.st.inv.err = none := hAfterErr
  have hAfterInv : TinyKeyInvariant tinySingletons m0 afterRaw := hinvAfter
  have hAfterMem' : afterRaw.st.mem = base.st.mem := hAfterMem
  have hAfterDoc' : afterRaw.st.doc = base.st.doc := hAfterDoc
  have hAfterCodes' : afterRaw.st.codes = base.st.codes := hAfterCodes
  have hAfterCont : TinyKeyCacheContent afterRaw.kc afterRaw.st.inv := hcontAfter
  have hAfterPres : TinyHeapPreserved base afterRaw := hpresBaseAfter
  have hAfterRoots : ∀ x ∈ pairIds (pairs ++ [(keyObj, valObj)]),
      TinyKeyRoot base x := hrootSlotsNew
  have hAfterRes : ∀ x, tinyResidualOwned afterRaw x =
      tinyResidualOwned base x + (slotIds afterRaw.st.items).occurs x := hResFinal
  have hAfterDen : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState afterRaw.st.inv) (pairs ++ [(keyObj, valObj)])
      (members ++ [(cs, val)]) := hdenNew
  let ksComma : TinyKeyClientState := tinyContainerAdvance afterRaw 1
  have hCommaI : ksComma.st.cur.i = skipFrom bs nv + 1 := by
    simp [ksComma, tinyContainerAdvance, hAfterI']
  have hCommaN : ksComma.st.cur.n = bs.length := by
    simp [ksComma, tinyContainerAdvance, hAfterN']
  have hCommaB : ksComma.st.cur.bytes = tinyByteAt bs := by
    simp [ksComma, tinyContainerAdvance, hAfterB']
  have hCommaLe : ksComma.st.cur.i ≤ ksComma.st.cur.n := by
    rw [hCommaI, hCommaN]
    omega
  let ksNext : TinyKeyClientState := tinyContainerSkipWs ksComma
  have hNextI : ksNext.st.cur.i = skipFrom bs (skipFrom bs nv + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := ksComma) hCommaB hCommaN hCommaLe
    simpa [ksNext, hCommaI] using h
  have hNextN : ksNext.st.cur.n = bs.length := by
    simp [ksNext, tinyContainerSkipWs, tinySkipWsStep, hCommaN]
  have hNextB : ksNext.st.cur.bytes = tinyByteAt bs := by
    simp [ksNext, tinyContainerSkipWs, tinySkipWsStep, hCommaB]
  have hinvNext : TinyKeyInvariant tinySingletons m0 ksNext := by
    apply tinyContainerSkipWs_invariant
    apply tinyContainerAdvance_invariant hAfterInv
    rw [hAfterI', hAfterN']
    omega
  have hNextItems : ksNext.st.items = livePairSlots (pairs ++ [(keyObj, valObj)]) := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterItems'
  have hNextErr : ksNext.st.inv.err = none := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterErr'
  have hNextCont : TinyKeyCacheContent ksNext.kc ksNext.st.inv := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterCont
  have hNextPres : TinyHeapPreserved base ksNext :=
    TinyHeapPreserved.congr_output (by rfl) (by rfl) hAfterPres
  have hNextRoots : ∀ x ∈ pairIds (pairs ++ [(keyObj, valObj)]),
      TinyKeyRoot base x := hAfterRoots
  have hNextRes : ∀ x, tinyResidualOwned ksNext x =
      tinyResidualOwned base x + (slotIds ksNext.st.items).occurs x := by
    intro x
    simpa [tinyResidualOwned, ksNext, ksComma, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep] using hAfterRes x
  have hNextMem : ksNext.st.mem = base.st.mem := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterMem'
  have hNextDoc : ksNext.st.doc = base.st.doc := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterDoc'
  have hNextCodes : ksNext.st.codes = base.st.codes := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterCodes'
  have hNextDen : ParserObjectEntriesDenote tinySingletons Mem.empty
      (tinyInvState ksNext.st.inv) (pairs ++ [(keyObj, valObj)])
      (members ++ [(cs, val)]) := by
    simpa [ksNext, ksComma, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hAfterDen
  have hfuelNext : fuelOuter + skipFrom bs (skipFrom bs nv + 1) ≥
      bs.length + 1 := by omega
  have hdelta0Next : p0 ≤ ksNext.st.cur.i := by
    rw [hNextI]
    rw [hi] at hdelta0
    omega
  have hdeltaNext : 4 * (pairs ++ [(keyObj, valObj)]).length ≤
      ksNext.st.cur.i - p0 := by
    have hp0p : p0 ≤ p := by
      rw [← hi]
      exact hdelta0
    have h1 : 4 * pairs.length + p0 ≤ p := by omega
    have h2 : 4 * (pairs.length + 1) + p0 ≤
        skipFrom bs (skipFrom bs nv + 1) := by omega
    have hgoal : 4 * (pairs ++ [(keyObj, valObj)]).length + p0 ≤
        ksNext.st.cur.i := by
      rw [hNextI, List.length_append]
      simp only [List.length_singleton, Nat.add_one]
      exact h2
    exact Nat.le_sub_of_add_le hgoal
  have hloopFuelNext : bs.length - skipFrom bs (skipFrom bs nv + 1) + 1 ≤ lf := by
    omega
  obtain ⟨oRoot, ksFin, hrunTail, hciFin, hcnFin, hbytesFin, hitemsFin,
    herrFin, hkeyFin, hmemFin, hdocFin, hcodesFin, hresFin, hownedRoot,
    herrRefsRoot, hiLtFin, hileFin, hpresFin, hdenFin, hcontFin,
    hfreshLeFin⟩ :=
    ih p0 base (pairs ++ [(keyObj, valObj)]) (members ++ [(cs, val)])
      hchild hbaseInv hbaseCont lf ksNext hinvNext hNextItems hNextErr
      hNextN hNextB hNextI hbound hfuelNext hdelta0Next hdeltaNext
      hloopFuelNext hNextCont hNextPres hNextRoots hNextRes hNextMem
      hNextDoc hNextCodes hNextDen
  have hloopStep : tinyObjectLoop tinySingletons dictEnv shippedTinyValueOps
      (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
      (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
      (lf + 1) cur =
      tinyObjectLoop tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
        (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
        lf ksNext := by
    simp only [tinyObjectLoop]
    rw [if_neg hguardCur]
    rw [if_neg hbyteNot]
    try dsimp only
    rw [hKeyRun]
    try dsimp only
    rw [if_neg hColonGuard]
    rw [if_neg hColonByteNot]
    try dsimp only
    rw [hValRun]
    try dsimp only
    rw [if_neg hValueGuard]
    try dsimp only
    rw [if_neg hAfterGuard]
    try dsimp only
    rw [if_neg hAfterNotClose]
    try dsimp only
    rw [if_neg hAfterNotComma]
    try dsimp only
  have hfreshNext : freshObjId cur.st.inv ≤ freshObjId ksNext.st.inv := by
    have hEq : freshObjId ksNext.st.inv = freshObjId afterRaw.st.inv := rfl
    rw [hEq]
    exact hfreshLe
  refine ⟨oRoot, ksFin, hloopStep.trans hrunTail, hciFin, hcnFin, hbytesFin,
    hitemsFin, herrFin, hkeyFin, hmemFin, hdocFin, hcodesFin, hresFin,
    hownedRoot, herrRefsRoot, ?_, hileFin, hpresFin, ?_, hcontFin, ?_⟩
  · rw [hi]
    have hglt : p < skipFrom bs (skipFrom bs nv + 1) := by omega
    have hnextLtFin : skipFrom bs (skipFrom bs nv + 1) < ksFin.st.cur.i := by
      simpa [hNextI] using hiLtFin
    exact Nat.lt_trans hglt hnextLtFin
  · simpa [List.append_assoc] using hdenFin
  · exact Nat.le_trans hfreshNext hfreshLeFin
private theorem tinyObjectLoop_members (fuelOuter : Nat) {m0 : Mem}
    {bs : Bytes} {base : TinyKeyClientState} {p0 p : Nat}
    {pairs : List (ObjId × ObjId)} {members : List (List Nat × Value)}
    {ms : List (List Nat × Value)} {k : Nat}
    (hm : TinyMembersAt bs p ms k) :
    TinyObjectLoopClaim fuelOuter m0 bs base p0 p pairs members ms k := by
  let Goal : (p : Nat) → (ms : List (List Nat × Value)) → (k : Nat) →
      (p0 : Nat) → (base : TinyKeyClientState) →
      (pairs : List (ObjId × ObjId)) →
      (members : List (List Nat × Value)) → Prop :=
    fun p ms k p0 base pairs members =>
      TinyObjectLoopClaim fuelOuter m0 bs base p0 p pairs members ms k
  change Goal p ms k p0 base pairs members
  refine (TinyMembersAt.rec (bs := bs)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ => True)
    (motive_5 := fun p ms k _ => ∀ (p0 : Nat) (base : TinyKeyClientState)
      (pairs : List (ObjId × ObjId)) (members : List (List Nat × Value)),
      Goal p ms k p0 base pairs members)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ => trivial)
    (fun _ _ => trivial)
    ?_
    ?_
    hm) p0 base pairs members
  · intro i cs nk v nv hquote hstr hcolon hval hclose _
    intro p0 base pairs members
    exact tinyObjectLoop_last_step fuelOuter hquote hstr hcolon hval hclose
  · intro i cs nk v nv msTail k hquote hstr hcolon hval hcomma htail _ ih
    intro p0 base pairs members
    exact tinyObjectLoop_cons_step fuelOuter hquote hstr hcolon hval hcomma
      htail ih
private def TinyArrayLoopClaim (fuelOuter : Nat) (m0 : Mem) (bs : Bytes)
    (p0 : Nat) (p : Nat) (vs : List Value) (k : Nat) : Prop :=
  ∀ (hchild : TinyValueFuelValueSpec fuelOuter)
    (loopFuel : Nat) (cur : TinyKeyClientState) (oids : List ObjId)
    (vals : List Value) (saved : List (Option ObjId)),
    saved = oids.map some →
    TinyKeyInvariant tinySingletons m0 cur →
    cur.st.items = saved →
    cur.st.inv.err = none →
    cur.st.cur.n = bs.length →
    cur.st.cur.bytes = tinyByteAt bs →
    cur.st.cur.i = p →
    bs.length ≤ tinyBoundBytes →
    fuelOuter + p ≥ bs.length + 1 →
    p0 ≤ cur.st.cur.i →
    2 * saved.length ≤ cur.st.cur.i - p0 →
    bs.length - p + 1 ≤ loopFuel →
    ParserValuesDenote tinySingletons Mem.empty (tinyInvState cur.st.inv) oids vals →
    TinyKeyCacheContent cur.kc cur.st.inv →
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyArrayLoop tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
        loopFuel cur = (.ok o, ks') ∧
      ks'.st.cur.i = k + 1 ∧
      ks'.st.cur.n = bs.length ∧
      ks'.st.cur.bytes = tinyByteAt bs ∧
      ks'.st.items = [] ∧
      ks'.st.inv.err = none ∧
      TinyKeyInvariant tinySingletons m0 ks' ∧
      ks'.st.mem = cur.st.mem ∧
      ks'.st.doc = cur.st.doc ∧
      ks'.st.codes = cur.st.codes ∧
      (∀ x : ObjId, tinyResidualOwned ks' x =
        tinyResidualOwned cur x - (slotIds saved).occurs x +
          (if x = o then 1 else 0)) ∧
      o ∈ ks'.st.inv.owned ∧
      cur.st.cur.i < ks'.st.cur.i ∧
      ks'.st.cur.i ≤ ks'.st.cur.n ∧
      TinyHeapPreserved cur ks' ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.array (vals ++ vs)) ∧
      TinyKeyCacheContent ks'.kc ks'.st.inv ∧
      freshObjId cur.st.inv ≤ o

private theorem tinyArrayLoop_last_step (fuelOuter : Nat) {m0 : Mem}
    {bs : Bytes} {p0 : Nat} {p : Nat} {v : Value} {j : Nat}
    (hv : TinyValueAt bs p v j)
    (hclose : bs[skipFrom bs j]? = some 0x5D) :
    TinyArrayLoopClaim fuelOuter m0 bs p0 p [v] (skipFrom bs j) := by
  intro hchild loopFuel cur oids vals saved hsaved hinv hitems herr hn hbytes hi
    hbound hfuelOuter hdelta0 hdelta hloopFuel hvals hcont
  have hp_lt : p < bs.length := hv.lt_length
  have hskip_lt : skipFrom bs j < bs.length :=
    (ByteString.getElem?_eq_some_iff.mp hclose).1
  have hskipse : p < skipFrom bs j := by
    have hlt : p < j :=
      (tinyAt_bounds_pack bs (bs.length - p) p (Nat.le_refl _)).1 v j hv
    have := tinySkipFrom_ge bs j
    omega
  have hguard : ¬ cur.st.cur.i ≥ cur.st.cur.n := by
    rw [hi, hn]; omega
  obtain ⟨lf, hlf⟩ : ∃ lf, loopFuel = lf + 1 := ⟨loopFuel - 1, by omega⟩
  subst loopFuel
  have hchildInv : TinyKeyInvariant tinySingletons m0
      (tinyContainerSuspendItems cur) := tinyKey_suspend_invariant hinv
  have hiSusp : (tinyContainerSuspendItems cur).st.cur.i = p := by
    simpa [tinyContainerSuspendItems] using hi
  have hnSusp : (tinyContainerSuspendItems cur).st.cur.n = bs.length := by
    simpa [tinyContainerSuspendItems] using hn
  have hbytesSusp : (tinyContainerSuspendItems cur).st.cur.bytes = tinyByteAt bs := by
    simpa [tinyContainerSuspendItems] using hbytes
  have herrSusp : (tinyContainerSuspendItems cur).st.inv.err = none := by
    simpa [tinyContainerSuspendItems] using herr
  have hcontSusp : TinyKeyCacheContent (tinyContainerSuspendItems cur).kc
      (tinyContainerSuspendItems cur).st.inv := by
    simpa [tinyContainerSuspendItems] using hcont
  obtain ⟨o, ksChild, hrunChild, hciChild, hcnChild, hbytesChild, hdenChild,
    hpostChild⟩ :=
    hchild (m0 := m0) (ks := tinyContainerSuspendItems cur) (bs := bs)
      (i := p) (v := v) (j := j) hchildInv rfl herrSusp hnSusp
      hbytesSusp hiSusp hbound hcontSusp hfuelOuter hv
  rcases hpostChild with ⟨hpostOK, hpresChild0, hcontChildImp, _⟩
  rcases hpostOK with ⟨hkeyChild, hmemChildS, hdocChildS, -, -, hitemsChild,
    hcodesChildS, herrChild, hownedChild, -, -, hileChild, hresChildS⟩
  have hmemChild : ksChild.st.mem = cur.st.mem := by
    simpa [tinyContainerSuspendItems] using hmemChildS
  have hdocChild : ksChild.st.doc = cur.st.doc := by
    simpa [tinyContainerSuspendItems] using hdocChildS
  have hcodesChild : ksChild.st.codes = cur.st.codes := by
    simpa [tinyContainerSuspendItems] using hcodesChildS
  have hresChild : ∀ x : ObjId, tinyResidualOwned ksChild x =
      tinyResidualOwned cur x + (if x = o then 1 else 0) := by
    intro x
    simpa [tinyResidualOwned, tinyContainerSuspendItems] using hresChildS x
  have hpresChild : TinyHeapPreserved cur ksChild :=
    TinyHeapPreserved.congr_input
      (by simp [tinyContainerSuspendItems])
      (by simp [tinyContainerSuspendItems]) hpresChild0
  have hcontChild : TinyKeyCacheContent ksChild.kc ksChild.st.inv :=
    hcontChildImp hcontSusp
  let ksPush : TinyKeyClientState :=
    tinyContainerRestorePush ksChild cur.st.items o
  let ksWs1 : TinyKeyClientState := tinyContainerSkipWs ksPush
  let ksClose : TinyKeyClientState := tinyContainerAdvance ksWs1 1
  have hPushI : ksPush.st.cur.i = j := by
    simpa [ksPush, tinyContainerRestorePush] using hciChild
  have hPushN : ksPush.st.cur.n = bs.length := by
    simpa [ksPush, tinyContainerRestorePush] using hcnChild
  have hPushB : ksPush.st.cur.bytes = tinyByteAt bs := by
    simpa [ksPush, tinyContainerRestorePush] using hbytesChild
  have hPushLe : ksPush.st.cur.i ≤ ksPush.st.cur.n := by
    rw [hPushI, hPushN, ← hciChild, ← hcnChild]
    exact hileChild
  have hWsI : ksWs1.st.cur.i = skipFrom bs j := by
    have h := tinyContainerSkipWs_cursor (ks := ksPush) hPushB hPushN hPushLe
    simpa [ksWs1, hPushI] using h
  have hWsN : ksWs1.st.cur.n = bs.length := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, hPushN]
  have hWsB : ksWs1.st.cur.bytes = tinyByteAt bs := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, hPushB]
  have hWsItems : ksWs1.st.items = cur.st.items ++ [some o] := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, ksPush,
      tinyContainerRestorePush]
  have hWsInv : ksWs1.st.inv = ksChild.st.inv := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, ksPush,
      tinyContainerRestorePush]
  have hbyteClose : tinyContainerByte ksWs1 = 0x5D := by
    unfold tinyContainerByte
    rw [hWsB, hWsI]
    unfold tinyByteAt
    have hsome : bs[skipFrom bs j]? = some (bs[skipFrom bs j]) :=
      ByteString.getElem?_eq_getElem
        (by simpa [ByteString.length_eq_size] using hskip_lt)
    have hclose' := hclose
    rw [hsome] at hclose'
    injection hclose' with hval
    rw [hsome]
    simp [hval]
  have hguardWs : ¬ ksWs1.st.cur.i ≥ ksWs1.st.cur.n := by
    rw [hWsI, hWsN]; omega
  have hloopStep : tinyArrayLoop tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
        (lf + 1) cur =
      tinyContainerFinishResult
        (shippedTinyValueOps.newList ksClose ksClose.st.items) := by
    simp only [tinyArrayLoop]
    rw [if_neg hguard]
    try dsimp only
    rw [hrunChild]
    dsimp only
    have hguardWs' : ¬ (tinyContainerSkipWs
        (tinyContainerRestorePush ksChild cur.st.items o)).st.cur.i ≥
        (tinyContainerSkipWs
          (tinyContainerRestorePush ksChild cur.st.items o)).st.cur.n := by
      change ¬ ksWs1.st.cur.i ≥ ksWs1.st.cur.n
      exact hguardWs
    rw [if_neg hguardWs']
    have hbyteClose' : tinyContainerByte (tinyContainerSkipWs
        (tinyContainerRestorePush ksChild cur.st.items o)) = 0x5D := by
      change tinyContainerByte ksWs1 = 0x5D
      exact hbyteClose
    rw [if_pos hbyteClose']
  have hcapSaved : saved.length < tinyItemCapacity := by
    have hcurLe : cur.st.cur.i ≤ bs.length := by
      rw [← hn]
      exact hinv.tiny.posLe
    have hb64 : bs.length ≤ 64 := by
      simpa [tinyBoundBytes_eq] using hbound
    rw [tinyItemCapacity_eq]
    omega
  have hinvPush0 : TinyKeyInvariant tinySingletons m0
      (tinyContainerRestorePush ksChild saved o) :=
    tinyKey_restorePush_invariant (saved := saved) hinv hitems hkeyChild hresChild
      hcapSaved herrChild
  have hinvPush : TinyKeyInvariant tinySingletons m0 ksPush := by
    simpa [ksPush, hitems] using hinvPush0
  have hinvWs : TinyKeyInvariant tinySingletons m0 ksWs1 :=
    tinyContainerSkipWs_invariant hinvPush
  have hinvClose : TinyKeyInvariant tinySingletons m0 ksClose := by
    apply tinyContainerAdvance_invariant hinvWs
    rw [hWsI, hWsN]
    omega
  have herrClose : ksClose.st.inv.err = none := by
    simp [ksClose, ksWs1, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep, ksPush, tinyContainerRestorePush, herrChild]
  have hCloseItems : ksClose.st.items = saved ++ [some o] := by
    simp [ksClose, ksWs1, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep, ksPush, tinyContainerRestorePush, hitems]
  have hSlotsClose : ksClose.st.items = (oids ++ [o]).map some := by
    have h2 : saved ++ [some o] = (oids ++ [o]).map some := by
      rw [hsaved, List.map_append]
      simp
    exact hCloseItems.trans h2
  let oRoot : ObjId := freshObjId ksClose.st.inv
  let ksFin : TinyKeyClientState :=
    { ksClose with st := { ksClose.st with
        inv := listInstall (ksClose.st.inv.alloc oRoot (.list [])) oRoot
          ksClose.st.items,
        items := [] } }
  obtain ⟨hnewEq0, hkeyFin, hmemFin0, hdocFin0, hcurFin0, hcodesFin0,
    herrFin0, hoccFin, hpresFin0⟩ :=
    shipped_newList_post (m0 := m0) (ks := ksClose) hinvClose
  have hnewEq : shippedTinyValueOps.newList ksClose ksClose.st.items =
      (.ok oRoot, ksFin) := by
    simpa [oRoot, ksFin] using hnewEq0
  have hkeyFin' : TinyKeyInvariant tinySingletons m0 ksFin := by
    simpa [oRoot, ksFin] using hkeyFin
  have hmemFin : ksFin.st.mem = ksClose.st.mem := by
    simpa [oRoot, ksFin] using hmemFin0
  have hdocFin : ksFin.st.doc = ksClose.st.doc := by
    simpa [oRoot, ksFin] using hdocFin0
  have hcurFin : ksFin.st.cur = ksClose.st.cur := by
    simpa [oRoot, ksFin] using hcurFin0
  have hcodesFin : ksFin.st.codes = ksClose.st.codes := by
    simpa [oRoot, ksFin] using hcodesFin0
  have herrFin : ksFin.st.inv.err = none := by
    have h' : ksFin.st.inv.err = ksClose.st.inv.err := by
      simpa [oRoot, ksFin] using herrFin0
    rw [h', herrClose]
  have hoccFin' : ∀ x : ObjId, ksFin.st.inv.owned.occurs x =
      ksClose.st.inv.owned.occurs x - (slotIds ksClose.st.items).occurs x +
        (if x = oRoot then 1 else 0) := by
    intro x
    simpa [oRoot, ksFin] using hoccFin x
  have hcloseI : ksClose.st.cur.i = skipFrom bs j + 1 := by
    simp [ksClose, tinyContainerAdvance, hWsI]
  have hcloseN : ksClose.st.cur.n = bs.length := by
    simp [ksClose, tinyContainerAdvance, hWsN]
  have hcloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
    simp [ksClose, tinyContainerAdvance, hWsB]
  have hfinRun : tinyContainerFinishResult
      (shippedTinyValueOps.newList ksClose ksClose.st.items) =
      (.ok oRoot, ksFin) := by
    rw [hnewEq]; rfl
  have hCloseMem : ksClose.st.mem = cur.st.mem := by
    simp [ksClose, ksWs1, ksPush, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep, tinyContainerRestorePush, hmemChild]
  have hCloseDoc : ksClose.st.doc = cur.st.doc := by
    simp [ksClose, ksWs1, ksPush, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep, tinyContainerRestorePush, hdocChild]
  have hCloseCodes : ksClose.st.codes = cur.st.codes := by
    simp [ksClose, ksWs1, ksPush, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep, tinyContainerRestorePush, hcodesChild]
  have hresClose : ∀ x : ObjId, tinyResidualOwned ksClose x =
      tinyResidualOwned ksChild x := by
    intro x
    simp [tinyResidualOwned, ksClose, ksWs1, ksPush, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush]
  have hpresFin0' : TinyHeapPreserved ksClose ksFin := by
    simpa [oRoot, ksFin] using hpresFin0
  have hpresFin : TinyHeapPreserved ksChild ksFin := by
    have heq : ksClose.st.inv = ksChild.st.inv := by
      simp [ksClose, ksWs1, ksPush, tinyContainerAdvance, tinyContainerSkipWs,
        tinySkipWsStep, tinyContainerRestorePush]
    have hkc : ksClose.kc = ksChild.kc := by
      simp [ksClose, ksWs1, ksPush, tinyContainerAdvance, tinyContainerSkipWs,
        tinySkipWsStep, tinyContainerRestorePush]
    exact TinyHeapPreserved.congr_input heq hkc hpresFin0'
  have hownedRoot : oRoot ∈ ksFin.st.inv.owned := by
    have hslotRoot : (slotIds ksClose.st.items).occurs oRoot = 0 := by
      have hnot : oRoot ∉ slotIds ksClose.st.items :=
        freshObjId_notMem_of_inv hinvClose hinvClose.tiny.slotBound
      exact List.occurs_eq_zero_of_not_mem hnot
    have hown0 : ksClose.st.inv.owned.occurs oRoot = 0 :=
      freshObjId_owned_occurs_zero hinvClose
    have h := hoccFin' oRoot
    rw [hslotRoot, Nat.sub_zero, hown0] at h
    simp only [if_pos rfl, Nat.zero_add] at h
    have hown : 0 < ksFin.st.inv.owned.occurs oRoot := by
      rw [h]
      simp
    exact list_mem_of_occurs_pos_local hown
  have hresFin : ∀ x : ObjId, tinyResidualOwned ksFin x =
      tinyResidualOwned cur x - (slotIds saved).occurs x +
        (if x = oRoot then 1 else 0) := by
    intro x
    have hnewRes := tinyResidual_newList (m0 := m0) (ks := ksClose) hinvClose x
    have hnewRes' : tinyResidualOwned ksFin x =
        tinyResidualOwned ksClose x - (slotIds ksClose.st.items).occurs x +
          (if x = oRoot then 1 else 0) := by
      simpa [oRoot, ksFin] using hnewRes
    have hslotBound := tinySlotBound_residual hinv x
    have hresC := hresChild x
    have hif : (if o = x then 1 else 0) = (if x = o then 1 else 0) := by
      by_cases hxo : x = o
      · simp [hxo]
      · have hox : ¬ o = x := fun h => hxo h.symm
        simp [hxo, hox]
    rw [hnewRes', hresClose x, hresC, hCloseItems, slotIds_append,
      slotIds_singleton, occurs_append_local, occurs_singleton_local]
    rw [hif]
    omega
  have hprotOids : ∀ oid ∈ oids, TinyCellProtected cur oid := by
    intro oid hoid
    by_cases hkc : oid ∈ cur.kc.ids
    · right
      have hslot : 1 ≤ (slotIds saved).occurs oid := by
        have hocc : (slotIds (List.map some oids)).occurs oid = oids.occurs oid := by
          rw [slotIds_map_some]
        rw [hsaved, hocc]
        exact List.occurs_pos_of_mem hoid
      have hcomb := hinv.combined oid
      rw [hitems] at hcomb
      have hkcp : 1 ≤ cur.kc.ids.occurs oid := List.occurs_pos_of_mem hkc
      have howned : 2 ≤ cur.st.inv.owned.occurs oid := by omega
      unfold TinyCellRefs
      omega
    · exact Or.inl hkc
  have hprefixChild : ParserValuesDenote tinySingletons Mem.empty
      (tinyInvState ksChild.st.inv) oids vals := by
    exact ParserValuesDenote.transport_tinyHeap
      (S := tinySingletons) (m0 := m0) (m := Mem.empty)
      hinv hpresChild hprotOids hvals
  have hchildDen : ParserValueDenotes tinySingletons Mem.empty
      (tinyInvState ksChild.st.inv) (some o) v := by
    simpa [TinyValueDenotes] using hdenChild
  have hprefixSnoc : ParserValuesDenote tinySingletons Mem.empty
      (tinyInvState ksChild.st.inv) (oids ++ [o]) (vals ++ [v]) :=
    ParserValuesDenote.snocSome hprefixChild hchildDen
  have hpresFinCell : TinyHeapCellPreserved ksChild.st.inv ksFin.st.inv := by
    have heq : ksClose.st.inv = ksChild.st.inv := by
      simp [ksClose, ksWs1, ksPush, tinyContainerAdvance, tinyContainerSkipWs,
        tinySkipWsStep, tinyContainerRestorePush]
    have hcellClose : TinyHeapCellPreserved ksClose.st.inv ksFin.st.inv := by
      simpa [oRoot, ksFin] using
        listInstall_alloc_fresh_heapPreserved ksClose.st.inv ksClose.st.items
    rw [← heq]
    exact hcellClose
  have hprefixFin : ParserValuesDenote tinySingletons Mem.empty
      (tinyInvState ksFin.st.inv) (oids ++ [o]) (vals ++ [v]) := by
    exact ParserValuesDenote.transport_heap_some
      (S := tinySingletons) (m := Mem.empty) (m' := Mem.empty)
      (st := tinyInvState ksChild.st.inv) (st' := tinyInvState ksFin.st.inv)
      (ids := oids ++ [o]) (vs := vals ++ [v])
      (hlook := fun x c hc => hpresFinCell x c hc) hprefixSnoc
  have hchildren : listSlotChildren ksClose.st.items = oids ++ [o] := by
    rw [hCloseItems, hsaved]
    simp [listSlotChildren, List.map_append]
  have hfreshLe : freshObjId cur.st.inv ≤ oRoot := by
    have h1 := hpresChild.freshMono
    have hinveq : ksChild.st.inv = ksClose.st.inv := by
      simp [ksPush, ksWs1, ksClose, tinyContainerRestorePush,
        tinyContainerAdvance, tinyContainerSkipWs, tinySkipWsStep]
    have h2 : freshObjId ksChild.st.inv = oRoot := by
      rw [hinveq]
    simpa [h2] using h1
  have hcell : CellIs ksFin.st.inv oRoot (.list (oids ++ [o])) := by
    rcases listInstall_fresh_cell ksClose.st.inv ksClose.st.items with ⟨c, hlook, hobj⟩
    refine ⟨c, ?_, ?_⟩
    · have hEq : ksFin.st.inv =
          listInstall (ksClose.st.inv.alloc oRoot (.list [])) oRoot
            ksClose.st.items := rfl
      rw [hEq]
      exact hlook
    · rw [hobj, hchildren]
  refine ⟨oRoot, ksFin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hloopStep, hfinRun]
  · rw [hcurFin, hcloseI]
  · rw [hcurFin]
    exact hcloseN
  · rw [hcurFin]
    exact hcloseB
  · rfl
  · exact herrFin
  · exact hkeyFin'
  · rw [hmemFin, hCloseMem]
  · rw [hdocFin, hCloseDoc]
  · rw [hcodesFin, hCloseCodes]
  · exact hresFin
  · exact hownedRoot
  · rw [hcurFin, hcloseI, hi]
    omega
  · rw [hcurFin, hcloseI, hcloseN]
    omega
  · exact hpresChild.trans hpresFin (fun x hx =>
      heap_lookup_ne_none_of_live (hinv.cache.live x hx))
  · unfold TinyValueDenotes
    refine ParserValueDenotes.array (S := tinySingletons) (m := Mem.empty)
      (st := tinyInvState ksFin.st.inv) (o := oRoot)
      (ids := oids ++ [o]) (vs := vals ++ [v]) hcell hprefixFin
  · have h := TinyKeyCacheContent.transport_inv (S := tinySingletons)
      (m0 := m0) hkeyChild hkeyFin' rfl rfl hcontChild hpresFin
    simpa [ksFin, ksClose, ksWs1, ksPush, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush] using h
  · exact hfreshLe

private theorem tinyArrayLoop_cons_step (fuelOuter : Nat) {m0 : Mem}
    {bs : Bytes} {p0 : Nat} {p : Nat} {v : Value} {j : Nat}
    {vsTail : List Value} {k : Nat}
    (hv : TinyValueAt bs p v j)
    (hcomma : bs[skipFrom bs j]? = some 0x2C)
    (htail : TinyElemsAt bs (skipFrom bs (skipFrom bs j + 1)) vsTail k)
    (ih : TinyArrayLoopClaim fuelOuter m0 bs p0
      (skipFrom bs (skipFrom bs j + 1)) vsTail k) :
    TinyArrayLoopClaim fuelOuter m0 bs p0 p (v :: vsTail) k := by
  intro hchild loopFuel cur oids vals saved hsaved hinv hitems herr hn hbytes hi
    hbound hfuelOuter hdelta0 hdelta hloopFuel hvals hcont
  have hp_lt : p < bs.length := hv.lt_length
  have hskip_lt : skipFrom bs j < bs.length :=
    (ByteString.getElem?_eq_some_iff.mp hcomma).1
  have hp_j : p < j :=
    (tinyAt_bounds_pack bs (bs.length - p) p (Nat.le_refl _)).1 v j hv
  have hp_next_gt : p + 2 ≤ skipFrom bs (skipFrom bs j + 1) := by
    have h1 := tinySkipFrom_ge bs j
    have h2 := tinySkipFrom_ge bs (skipFrom bs j + 1)
    omega
  have hp_next_lt : skipFrom bs (skipFrom bs j + 1) < bs.length :=
    TinyElemsAt.start_lt_length htail
  have hguard : ¬ cur.st.cur.i ≥ cur.st.cur.n := by
    rw [hi, hn]; omega
  obtain ⟨lf, hlf⟩ : ∃ lf, loopFuel = lf + 1 := ⟨loopFuel - 1, by omega⟩
  subst loopFuel
  have hchildInv : TinyKeyInvariant tinySingletons m0
      (tinyContainerSuspendItems cur) := tinyKey_suspend_invariant hinv
  have hiSusp : (tinyContainerSuspendItems cur).st.cur.i = p := by
    simpa [tinyContainerSuspendItems] using hi
  have hnSusp : (tinyContainerSuspendItems cur).st.cur.n = bs.length := by
    simpa [tinyContainerSuspendItems] using hn
  have hbytesSusp : (tinyContainerSuspendItems cur).st.cur.bytes = tinyByteAt bs := by
    simpa [tinyContainerSuspendItems] using hbytes
  have herrSusp : (tinyContainerSuspendItems cur).st.inv.err = none := by
    simpa [tinyContainerSuspendItems] using herr
  have hcontSusp : TinyKeyCacheContent (tinyContainerSuspendItems cur).kc
      (tinyContainerSuspendItems cur).st.inv := by
    simpa [tinyContainerSuspendItems] using hcont
  obtain ⟨o, ksChild, hrunChild, hciChild, hcnChild, hbytesChild, hdenChild,
    hpostChild⟩ :=
    hchild (m0 := m0) (ks := tinyContainerSuspendItems cur) (bs := bs)
      (i := p) (v := v) (j := j) hchildInv rfl herrSusp hnSusp
      hbytesSusp hiSusp hbound hcontSusp hfuelOuter hv
  rcases hpostChild with ⟨hpostOK, hpresChild0, hcontChildImp, _⟩
  rcases hpostOK with ⟨hkeyChild, hmemChildS, hdocChildS, -, -, hitemsChild,
    hcodesChildS, herrChild, hownedChild, -, -, hileChild, hresChildS⟩
  have hmemChild : ksChild.st.mem = cur.st.mem := by
    simpa [tinyContainerSuspendItems] using hmemChildS
  have hdocChild : ksChild.st.doc = cur.st.doc := by
    simpa [tinyContainerSuspendItems] using hdocChildS
  have hcodesChild : ksChild.st.codes = cur.st.codes := by
    simpa [tinyContainerSuspendItems] using hcodesChildS
  have hresChild : ∀ x : ObjId, tinyResidualOwned ksChild x =
      tinyResidualOwned cur x + (if x = o then 1 else 0) := by
    intro x
    simpa [tinyResidualOwned, tinyContainerSuspendItems] using hresChildS x
  have hpresChild : TinyHeapPreserved cur ksChild :=
    TinyHeapPreserved.congr_input
      (by simp [tinyContainerSuspendItems])
      (by simp [tinyContainerSuspendItems]) hpresChild0
  have hcontChild : TinyKeyCacheContent ksChild.kc ksChild.st.inv :=
    hcontChildImp hcontSusp
  let ksPush : TinyKeyClientState :=
    tinyContainerRestorePush ksChild cur.st.items o
  let ksWs1 : TinyKeyClientState := tinyContainerSkipWs ksPush
  let ksComma : TinyKeyClientState := tinyContainerAdvance ksWs1 1
  let ksNext : TinyKeyClientState := tinyContainerSkipWs ksComma
  have hPushI : ksPush.st.cur.i = j := by
    simpa [ksPush, tinyContainerRestorePush] using hciChild
  have hPushN : ksPush.st.cur.n = bs.length := by
    simpa [ksPush, tinyContainerRestorePush] using hcnChild
  have hPushB : ksPush.st.cur.bytes = tinyByteAt bs := by
    simpa [ksPush, tinyContainerRestorePush] using hbytesChild
  have hPushLe : ksPush.st.cur.i ≤ ksPush.st.cur.n := by
    rw [hPushI, hPushN, ← hciChild, ← hcnChild]
    exact hileChild
  have hWsI : ksWs1.st.cur.i = skipFrom bs j := by
    have h := tinyContainerSkipWs_cursor (ks := ksPush) hPushB hPushN hPushLe
    simpa [ksWs1, hPushI] using h
  have hWsN : ksWs1.st.cur.n = bs.length := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, hPushN]
  have hWsB : ksWs1.st.cur.bytes = tinyByteAt bs := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, hPushB]
  have hWsInv : ksWs1.st.inv = ksChild.st.inv := by
    simp [ksWs1, tinyContainerSkipWs, tinySkipWsStep, ksPush,
      tinyContainerRestorePush]
  have hbyteComma : tinyContainerByte ksWs1 = 0x2C := by
    unfold tinyContainerByte
    rw [hWsB, hWsI]
    unfold tinyByteAt
    have hsome : bs[skipFrom bs j]? = some (bs[skipFrom bs j]) :=
      ByteString.getElem?_eq_getElem
        (by simpa [ByteString.length_eq_size] using hskip_lt)
    have hcomma' := hcomma
    rw [hsome] at hcomma'
    injection hcomma' with hval
    rw [hsome]
    simp [hval]
  have hguardWs : ¬ ksWs1.st.cur.i ≥ ksWs1.st.cur.n := by
    rw [hWsI, hWsN]; omega
  have hCommaI : ksComma.st.cur.i = skipFrom bs j + 1 := by
    simp [ksComma, tinyContainerAdvance, hWsI]
  have hCommaN : ksComma.st.cur.n = bs.length := by
    simp [ksComma, tinyContainerAdvance, hWsN]
  have hCommaB : ksComma.st.cur.bytes = tinyByteAt bs := by
    simp [ksComma, tinyContainerAdvance, hWsB]
  have hCommaLe : ksComma.st.cur.i ≤ ksComma.st.cur.n := by
    rw [hCommaI, hCommaN]; omega
  have hNextI : ksNext.st.cur.i = skipFrom bs (skipFrom bs j + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := ksComma) hCommaB hCommaN hCommaLe
    have h' := h
    simp only [hCommaI] at h'
    simpa [ksNext, h'] using h
  have hNextN : ksNext.st.cur.n = bs.length := by
    simp [ksNext, ksComma, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hWsN]
  have hNextB : ksNext.st.cur.bytes = tinyByteAt bs := by
    simp [ksNext, ksComma, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hWsB]
  have hNextItems : ksNext.st.items = saved ++ [some o] := by
    simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, tinyContainerRestorePush, hitems]
  have hNextInvEq : ksNext.st.inv = ksChild.st.inv := by
    simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, tinyContainerRestorePush]
  have hNextErr : ksNext.st.inv.err = none := by
    simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, tinyContainerRestorePush, herrChild]
  have hloopStep : tinyArrayLoop tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
        (lf + 1) cur =
      tinyArrayLoop tinySingletons dictEnv shippedTinyValueOps
        (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuelOuter)
        lf ksNext := by
    simp only [tinyArrayLoop]
    rw [if_neg hguard]
    try dsimp only
    rw [hrunChild]
    dsimp only
    have hguardWs' : ¬ (tinyContainerSkipWs
        (tinyContainerRestorePush ksChild cur.st.items o)).st.cur.i ≥
        (tinyContainerSkipWs
          (tinyContainerRestorePush ksChild cur.st.items o)).st.cur.n := by
      change ¬ ksWs1.st.cur.i ≥ ksWs1.st.cur.n
      exact hguardWs
    rw [if_neg hguardWs']
    have hbyteClose' : ¬ tinyContainerByte (tinyContainerSkipWs
        (tinyContainerRestorePush ksChild cur.st.items o)) = 0x5D := by
      intro h
      have : tinyContainerByte ksWs1 = 0x5D := by
        change tinyContainerByte (tinyContainerSkipWs
          (tinyContainerRestorePush ksChild cur.st.items o)) = 0x5D
        exact h
      rw [hbyteComma] at this
      exact absurd this (by decide)
    rw [if_neg hbyteClose']
    have hbyteNotNe : ¬ (tinyContainerByte (tinyContainerSkipWs
        (tinyContainerRestorePush ksChild cur.st.items o)) ≠ 0x2C) := by
      intro h
      apply h
      change tinyContainerByte ksWs1 = 0x2C
      exact hbyteComma
    rw [if_neg hbyteNotNe]
  have hcapSaved : saved.length < tinyItemCapacity := by
    have hcurLe : cur.st.cur.i ≤ bs.length := by
      rw [← hn]
      exact hinv.tiny.posLe
    have hb64 : bs.length ≤ 64 := by
      simpa [tinyBoundBytes_eq] using hbound
    rw [tinyItemCapacity_eq]
    omega
  have hinvPush0 : TinyKeyInvariant tinySingletons m0
      (tinyContainerRestorePush ksChild saved o) :=
    tinyKey_restorePush_invariant (saved := saved) hinv hitems hkeyChild hresChild
      hcapSaved herrChild
  have hinvPush : TinyKeyInvariant tinySingletons m0 ksPush := by
    simpa [ksPush, hitems] using hinvPush0
  have hinvWs : TinyKeyInvariant tinySingletons m0 ksWs1 :=
    tinyContainerSkipWs_invariant hinvPush
  have hinvComma : TinyKeyInvariant tinySingletons m0 ksComma := by
    apply tinyContainerAdvance_invariant hinvWs
    rw [hWsI, hWsN]
    omega
  have hinvNext : TinyKeyInvariant tinySingletons m0 ksNext :=
    tinyContainerSkipWs_invariant hinvComma
  have hSlotsNext : saved ++ [some o] = (oids ++ [o]).map some := by
    rw [hsaved, List.map_append]
    simp
  have hprotOids : ∀ oid ∈ oids, TinyCellProtected cur oid := by
    intro oid hoid
    by_cases hkc : oid ∈ cur.kc.ids
    · right
      have hslot : 1 ≤ (slotIds saved).occurs oid := by
        have hocc : (slotIds (List.map some oids)).occurs oid = oids.occurs oid := by
          rw [slotIds_map_some]
        rw [hsaved, hocc]
        exact List.occurs_pos_of_mem hoid
      have hcomb := hinv.combined oid
      rw [hitems] at hcomb
      have hkcp : 1 ≤ cur.kc.ids.occurs oid := List.occurs_pos_of_mem hkc
      have howned : 2 ≤ cur.st.inv.owned.occurs oid := by omega
      unfold TinyCellRefs
      omega
    · exact Or.inl hkc
  have hprefixChild : ParserValuesDenote tinySingletons Mem.empty
      (tinyInvState ksChild.st.inv) oids vals := by
    exact ParserValuesDenote.transport_tinyHeap
      (S := tinySingletons) (m0 := m0) (m := Mem.empty)
      hinv hpresChild hprotOids hvals
  have hchildDen : ParserValueDenotes tinySingletons Mem.empty
      (tinyInvState ksChild.st.inv) (some o) v := by
    simpa [TinyValueDenotes] using hdenChild
  have hprefixSnoc : ParserValuesDenote tinySingletons Mem.empty
      (tinyInvState ksChild.st.inv) (oids ++ [o]) (vals ++ [v]) :=
    ParserValuesDenote.snocSome hprefixChild hchildDen
  have hprefixNext : ParserValuesDenote tinySingletons Mem.empty
      (tinyInvState ksNext.st.inv) (oids ++ [o]) (vals ++ [v]) := by
    rw [hNextInvEq]
    exact hprefixSnoc
  have hdeltaNext : 2 * (saved ++ [some o]).length ≤
      ksNext.st.cur.i - p0 := by
    rw [List.length_append]
    simp only [List.length_singleton, Nat.add_one]
    rw [hNextI]
    have hdelta' : 2 * saved.length ≤ p - p0 := by
      have := hdelta
      rw [hi] at this
      exact this
    have hp0le : p0 ≤ p := by
      rw [← hi]
      exact hdelta0
    omega
  have hfuelNext : fuelOuter + skipFrom bs (skipFrom bs j + 1) ≥
      bs.length + 1 := by
    omega
  have hloopFuelNext : bs.length - skipFrom bs (skipFrom bs j + 1) + 1 ≤ lf := by
    omega
  have hdelta0Next : p0 ≤ ksNext.st.cur.i := by
    rw [hNextI]
    omega
  have hcontNext : TinyKeyCacheContent ksNext.kc ksNext.st.inv := by
    have h := hcontChild
    simpa [ksNext, ksComma, ksWs1, ksPush, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush] using h
  obtain ⟨oRoot, ksFin, hrunTail, hciFin, hcnFin, hbytesFin, hitemsFin,
    herrFin, hkeyFin, hmemFinNext, hdocFinNext, hcodesFinNext, hresFinNext,
    hownedRoot, hiFinNext, hileFin, hpresFinNext, hdenFin, hcontFin,
    hfreshLeNext⟩ :=
    ih hchild lf ksNext (oids ++ [o]) (vals ++ [v]) (saved ++ [some o])
      hSlotsNext hinvNext hNextItems hNextErr hNextN hNextB hNextI hbound
      hfuelNext hdelta0Next hdeltaNext hloopFuelNext hprefixNext hcontNext
  have hmemNext : ksNext.st.mem = cur.st.mem := by
    simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush,
      hmemChild]
  have hdocNext : ksNext.st.doc = cur.st.doc := by
    simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush,
      hdocChild]
  have hcodesNext : ksNext.st.codes = cur.st.codes := by
    simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerAdvance,
      tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush,
      hcodesChild]
  have hresNextEq : ∀ x : ObjId, tinyResidualOwned ksNext x =
      tinyResidualOwned cur x + (if x = o then 1 else 0) := by
    intro x
    have h1 : tinyResidualOwned ksNext x = tinyResidualOwned ksChild x := by
      simp [tinyResidualOwned, ksNext, ksComma, ksWs1, ksPush,
        tinyContainerAdvance, tinyContainerSkipWs, tinySkipWsStep,
        tinyContainerRestorePush]
    rw [h1]
    exact hresChild x
  have hslotNext : ∀ x : ObjId, (slotIds (saved ++ [some o])).occurs x =
      (slotIds saved).occurs x + (if x = o then 1 else 0) := by
    intro x
    rw [slotIds_append, slotIds_singleton, occurs_append_local,
      occurs_singleton_local]
    by_cases hxo : x = o
    · simp [hxo]
    · have ho : ¬ o = x := fun h => hxo h.symm
      simp [hxo, ho]
  have hresFin : ∀ x : ObjId, tinyResidualOwned ksFin x =
      tinyResidualOwned cur x - (slotIds saved).occurs x +
        (if x = oRoot then 1 else 0) := by
    intro x
    have hresF := hresFinNext x
    have hnext := hresNextEq x
    have hslot := hslotNext x
    have hboundSaved : (slotIds saved).occurs x ≤ tinyResidualOwned cur x := by
      rw [← hitems]
      exact tinySlotBound_residual hinv x
    rw [hresF, hnext, hslot]
    omega
  have hpresNext : TinyHeapPreserved ksChild ksFin := by
    have hkc : ksNext.kc = ksChild.kc := by
      simp [ksNext, ksComma, ksWs1, ksPush, tinyContainerAdvance,
        tinyContainerSkipWs, tinySkipWsStep, tinyContainerRestorePush]
    exact TinyHeapPreserved.congr_input hNextInvEq hkc hpresFinNext
  have hp_lt_next : cur.st.cur.i < ksNext.st.cur.i := by
    rw [hi, hNextI]
    omega
  have hfreshLe : freshObjId cur.st.inv ≤ oRoot := by
    have h1 := hpresChild.freshMono
    have h2 : freshObjId ksChild.st.inv = freshObjId ksNext.st.inv := by
      rw [← hNextInvEq]
    exact Nat.le_trans (by simpa [h2] using h1) hfreshLeNext
  refine ⟨oRoot, ksFin, hloopStep.trans hrunTail, hciFin, hcnFin, hbytesFin,
    hitemsFin, herrFin, hkeyFin, ?_, ?_, ?_, hresFin, hownedRoot, ?_, hileFin,
    ?_, ?_, ?_, ?_⟩
  · rw [hmemFinNext, hmemNext]
  · rw [hdocFinNext, hdocNext]
  · rw [hcodesFinNext, hcodesNext]
  · omega
  · exact hpresChild.trans hpresNext (fun x hx =>
      heap_lookup_ne_none_of_live (hinv.cache.live x hx))
  · simpa [List.append_assoc] using hdenFin
  · exact hcontFin
  · exact hfreshLe

private theorem tinyArrayLoop_elems (fuelOuter : Nat) (hchild : TinyValueFuelValueSpec fuelOuter)
    {m0 : Mem} {bs : Bytes} {p0 : Nat} {p : Nat} {vs : List Value} {k : Nat}
    (he : TinyElemsAt bs p vs k) :
    TinyArrayLoopClaim fuelOuter m0 bs p0 p vs k := by
  let Goal : (p : Nat) → (vs : List Value) → (k : Nat) → Prop :=
    fun p vs k => TinyArrayLoopClaim fuelOuter m0 bs p0 p vs k
  change Goal p vs k
  refine TinyElemsAt.rec (bs := bs)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun p vs k _ => Goal p vs k)
    (motive_4 := fun _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ => trivial)
    (fun _ _ => trivial)
    ?_
    ?_
    (fun _ => trivial)
    (fun _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    he
  · intro i v j hv hclose _
    exact tinyArrayLoop_last_step fuelOuter hv hclose
  · intro i v j vsTail k hv hcomma htail _ ih
    exact tinyArrayLoop_cons_step fuelOuter hv hcomma htail ih

theorem tinyValueFuel_array_branch (fuel : Nat)
    (hchild : TinyValueFuelValueSpec fuel) : TinyArrayBranch fuel := by
  intro m0 ks bs i vs j hinv hitems herr hn hbytes hi hbound hcont hfuel hbracket hbody
  have hi_lt : i < bs.length := (ByteString.getElem?_eq_some_iff.mp hbracket).1
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  let ksOpen : TinyKeyClientState := tinyContainerAdvance ks 1
  let ksWs : TinyKeyClientState := tinyContainerSkipWs ksOpen
  have hOpenI : ksOpen.st.cur.i = i + 1 := by
    simp [ksOpen, tinyContainerAdvance, hi]
  have hOpenN : ksOpen.st.cur.n = bs.length := by
    simp [ksOpen, tinyContainerAdvance, hn]
  have hOpenB : ksOpen.st.cur.bytes = tinyByteAt bs := by
    simp [ksOpen, tinyContainerAdvance, hbytes]
  have hOpenLe : ksOpen.st.cur.i ≤ ksOpen.st.cur.n := by
    rw [hOpenI, hOpenN]; omega
  have hWsI : ksWs.st.cur.i = skipFrom bs (i + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := ksOpen) hOpenB hOpenN hOpenLe
    simpa [ksWs, hOpenI] using h
  have hWsN : ksWs.st.cur.n = bs.length := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hn]
  have hWsB : ksWs.st.cur.bytes = tinyByteAt bs := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hbytes]
  have hWsItems : ksWs.st.items = [] := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hitems]
  have hWsErr : ksWs.st.inv.err = none := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, herr]
  have hWsInv : ksWs.st.inv = ks.st.inv := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep, tinyContainerAdvance]
  have hinvOpen : TinyKeyInvariant tinySingletons m0 ksOpen :=
    tinyContainerAdvance_invariant (k := 1) hinv (by rw [hi, hn]; omega)
  have hinvWs : TinyKeyInvariant tinySingletons m0 ksWs :=
    tinyContainerSkipWs_invariant hinvOpen
  have hstepArr := tinyValueFuel_dispatch_array (fuel := fuel) hn hbytes hi hbracket
  cases hbody with
  | empty hclosing =>
      have hsLt : skipFrom bs (i + 1) < bs.length :=
        (ByteString.getElem?_eq_some_iff.mp hclosing).1
      let ksClose : TinyKeyClientState :=
        tinyContainerAdvance ksWs 1
      have hCloseI : ksClose.st.cur.i = skipFrom bs (i + 1) + 1 := by
        simp [ksClose, tinyContainerAdvance, hWsI]
      have hCloseN : ksClose.st.cur.n = bs.length := by
        simp [ksClose, tinyContainerAdvance, hWsN]
      have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
        simp [ksClose, tinyContainerAdvance, hWsB]
      have hCloseItems : ksClose.st.items = [] := by
        simp [ksClose, tinyContainerAdvance, hWsItems]
      have hCloseErr : ksClose.st.inv.err = none := by
        simp [ksClose, tinyContainerAdvance, hWsErr]
      have hCloseMem : ksClose.st.mem = ks.st.mem := by
        simp [ksClose, ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hCloseDoc : ksClose.st.doc = ks.st.doc := by
        simp [ksClose, ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hCloseCodes : ksClose.st.codes = ks.st.codes := by
        simp [ksClose, ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hCloseInv : ksClose.st.inv = ks.st.inv := by
        simp [ksClose, ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hCloseKc : ksClose.kc = ks.kc := by
        simp [ksClose, ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hinvClose : TinyKeyInvariant tinySingletons m0 ksClose := by
        apply tinyContainerAdvance_invariant hinvWs
        rw [hWsI, hWsN]; omega
      let oRoot : ObjId := freshObjId ksClose.st.inv
      let ksFin : TinyKeyClientState :=
        { ksClose with st := { ksClose.st with
            inv := listInstall (ksClose.st.inv.alloc oRoot (.list [])) oRoot
              ksClose.st.items,
            items := [] } }
      obtain ⟨hnewEq0, hkeyFin, hmemFin0, hdocFin0, hcurFin0, hcodesFin0,
        herrFin0, hoccFin, hpresFin0⟩ :=
        shipped_newList_post (m0 := m0) (ks := ksClose) hinvClose
      have hnewEq : shippedTinyValueOps.newList ksClose [] =
          (.ok oRoot, ksFin) := by
        have h' := hnewEq0
        rw [hCloseItems] at h'
        simpa [oRoot, ksFin, hCloseItems] using h'
      have hfinRun : tinyContainerEmptyResult
          (shippedTinyValueOps.newList ksClose []) = (.ok oRoot, ksFin) := by
        rw [hnewEq]; rfl
      have hkeyFin' : TinyKeyInvariant tinySingletons m0 ksFin := by
        simpa [oRoot, ksFin, hCloseItems] using hkeyFin
      have hmemFin : ksFin.st.mem = ksClose.st.mem := by
        simpa [oRoot, ksFin, hCloseItems] using hmemFin0
      have hdocFin : ksFin.st.doc = ksClose.st.doc := by
        simpa [oRoot, ksFin, hCloseItems] using hdocFin0
      have hcurFin : ksFin.st.cur = ksClose.st.cur := by
        simpa [oRoot, ksFin, hCloseItems] using hcurFin0
      have hcodesFin : ksFin.st.codes = ksClose.st.codes := by
        simpa [oRoot, ksFin, hCloseItems] using hcodesFin0
      have herrFin : ksFin.st.inv.err = none := by
        have h' : ksFin.st.inv.err = ksClose.st.inv.err := by
          simpa [oRoot, ksFin, hCloseItems] using herrFin0
        rw [h', hCloseErr]
      have hoccFin' : ∀ x : ObjId, ksFin.st.inv.owned.occurs x =
          ksClose.st.inv.owned.occurs x + (if x = oRoot then 1 else 0) := by
        intro x
        have h := hoccFin x
        have h' : ksFin.st.inv.owned.occurs x =
            ksClose.st.inv.owned.occurs x -
              (slotIds ksClose.st.items).occurs x + (if x = oRoot then 1 else 0) := by
          simpa [oRoot, ksFin, hCloseItems] using h
        have hz : (slotIds ksClose.st.items).occurs x = 0 := by
          rw [hCloseItems]; rfl
        rw [hz, Nat.sub_zero] at h'
        exact h'
      have hresClose : ∀ x : ObjId, tinyResidualOwned ksClose x =
          tinyResidualOwned ks x := by
        intro x
        simp [tinyResidualOwned, hCloseInv, hCloseKc]
      have hresFin : ∀ x : ObjId, tinyResidualOwned ksFin x =
          tinyResidualOwned ks x + (if x = oRoot then 1 else 0) := by
        intro x
        have hnewRes := tinyResidual_newList (m0 := m0) (ks := ksClose) hinvClose x
        have hnewRes' : tinyResidualOwned ksFin x =
            tinyResidualOwned ksClose x -
              (slotIds ksClose.st.items).occurs x + (if x = oRoot then 1 else 0) := by
          simpa [oRoot, ksFin, hCloseItems] using hnewRes
        have hz : (slotIds ksClose.st.items).occurs x = 0 := by
          rw [hCloseItems]; rfl
        rw [hnewRes', hz, Nat.sub_zero, hresClose x]
      have hownedRoot : oRoot ∈ ksFin.st.inv.owned := by
        have hslotRoot : (slotIds ksClose.st.items).occurs oRoot = 0 := by
          rw [hCloseItems]
          rfl
        have hown0 : ksClose.st.inv.owned.occurs oRoot = 0 :=
          freshObjId_owned_occurs_zero hinvClose
        have h := hoccFin' oRoot
        rw [hown0] at h
        simp only [if_pos rfl, Nat.zero_add] at h
        have hown : 0 < ksFin.st.inv.owned.occurs oRoot := by
          rw [h]; simp
        exact list_mem_of_occurs_pos_local hown
      have hpresFin : TinyHeapPreserved ksClose ksFin := by
        simpa [oRoot, ksFin, hCloseItems] using hpresFin0
      have hpres : TinyHeapPreserved ks ksFin := by
        exact TinyHeapPreserved.congr_input hCloseInv hCloseKc hpresFin
      have hcell : CellIs ksFin.st.inv oRoot (.list []) := by
        rcases listInstall_fresh_cell ksClose.st.inv [] with ⟨c, hlook, hobj⟩
        refine ⟨c, ?_, ?_⟩
        · have hEq : ksFin.st.inv =
              listInstall (ksClose.st.inv.alloc oRoot (.list [])) oRoot
                ksClose.st.items := rfl
          rw [hEq, hCloseItems]
          exact hlook
        · simpa [listSlotChildren] using hobj
      have hrun : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
          (.ok oRoot, ksFin) := by
        rw [hstepArr]
        have hresStep := tinyArrayStep_empty_eq
          (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
          (ks := ks) (bs := bs) (i := i) hbytes hn hi hbracket hclosing
        rw [hresStep]
        exact hfinRun
      have hrootEmpty : TinyResultRoot ks oRoot := by
        left
        have hEq : oRoot = freshObjId ks.st.inv := by
          simp [oRoot, ksClose, ksWs, ksOpen, tinyContainerAdvance,
            tinyContainerSkipWs, tinySkipWsStep]
        rw [hEq]
        exact Heap.lookup_eq_none_of_not_mem_objects
          tinyFreshObjId_notMemObjects_local
      refine ⟨oRoot, ksFin, hrun, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcurFin, hCloseI]
      · rw [hcurFin]; exact hCloseN
      · rw [hcurFin]; exact hCloseB
      · unfold TinyValueDenotes
        refine ParserValueDenotes.array (S := tinySingletons) (m := Mem.empty)
          (st := tinyInvState ksFin.st.inv) (o := oRoot) (ids := []) (vs := [])
          hcell ParserValuesDenote.nil
      · refine ⟨?_, ?_⟩
        · unfold TinyMethodOkPost
          refine ⟨hkeyFin', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hmemFin, hCloseMem]
          · rw [hdocFin, hCloseDoc]
          · rw [hcurFin, hCloseN, ← hn]
          · rw [hcurFin, hCloseB, ← hbytes]
          · rfl
          · rw [hcodesFin, hCloseCodes]
          · exact herrFin
          · exact hownedRoot
          · rw [show ksFin.st.inv.errRefs = [] from by
              unfold Invocation.errRefs; rw [herrFin]]
            simp
          · rw [hi, hcurFin, hCloseI]
            have hskip := tinySkipFrom_ge bs (i + 1)
            omega
          · rw [hcurFin, hCloseI, hCloseN]; omega
          · exact hresFin
        · refine ⟨hpres, ?_, ?_⟩
          · intro _
            have hFinKc : ksFin.kc = ks.kc := by
              simpa [ksFin] using hCloseKc
            have hcontFin : TinyKeyCacheContent ksFin.kc ksFin.st.inv := by
              have h := TinyKeyCacheContent.transport_inv (S := tinySingletons)
                (m0 := m0) hinv hkeyFin' rfl hFinKc.symm hcont hpres
              rw [hFinKc]
              exact h
            exact hcontFin
          · exact hrootEmpty
  | elems he =>
      have hsLt : skipFrom bs (i + 1) < bs.length :=
        TinyElemsAt.start_lt_length he
      have hbyteWs : tinyContainerByte ksWs = bs[skipFrom bs (i + 1)] := by
        unfold tinyContainerByte
        rw [hWsB, hWsI]
        exact tinyByteAt_eq_getElem_of_lt hsLt
      have hcondFalse : ¬ (ksWs.st.cur.i < ksWs.st.cur.n ∧
          tinyContainerByte ksWs = 0x5D) := by
        rintro ⟨-, hb⟩
        rw [hbyteWs] at hb
        have hsome : bs[skipFrom bs (i + 1)]? = some 0x5D := by
          rw [ByteString.getElem?_eq_getElem
            (by simpa [ByteString.length_eq_size] using hsLt)]
          exact congrArg some hb
        exact TinyElemsAt.start_ne_close he hsome
      have harrStep : tinyArrayStep tinySingletons dictEnv shippedTinyValueOps
          (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel) ks =
          tinyArrayLoop tinySingletons dictEnv shippedTinyValueOps
            (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
            (ksWs.st.cur.n + 1) ksWs := by
        unfold tinyArrayStep
        dsimp only
        rw [if_neg hcondFalse]
      have hfuelLoop : fuel + skipFrom bs (i + 1) ≥ bs.length + 1 := by
        have hskip := tinySkipFrom_ge bs (i + 1)
        omega
      have hloopFuel : bs.length - skipFrom bs (i + 1) + 1 ≤
          ksWs.st.cur.n + 1 := by
        rw [hWsN]; omega
      have hcontWs : TinyKeyCacheContent ksWs.kc ksWs.st.inv := by
        simpa [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep] using hcont
      have hloopRes := (tinyArrayLoop_elems fuel hchild he)
        hchild (ksWs.st.cur.n + 1) ksWs [] [] [] rfl hinvWs hWsItems hWsErr
        hWsN hWsB hWsI hbound hfuelLoop (Nat.le_refl _) (by simp) hloopFuel
        ParserValuesDenote.nil hcontWs
      obtain ⟨oRoot, ksFin, hrunLoop, hciFin, hcnFin, hbytesFin, hitemsFin,
        herrFin, hkeyFin, hmemFin, hdocFin, hcodesFin, hresFin, hownedRoot,
        hiFin, hileFin, hpresFin, hdenFin, hcontFin, hfreshLeCur⟩ := hloopRes
      have hWsMem : ksWs.st.mem = ks.st.mem := by
        simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hWsDoc : ksWs.st.doc = ks.st.doc := by
        simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hWsCodes : ksWs.st.codes = ks.st.codes := by
        simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hWsKc : ksWs.kc = ks.kc := by
        simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
          tinySkipWsStep]
      have hresNext : ∀ x : ObjId, tinyResidualOwned ksFin x =
          tinyResidualOwned ks x + (if x = oRoot then 1 else 0) := by
        intro x
        have h := hresFin x
        have h' : tinyResidualOwned ksWs x = tinyResidualOwned ks x := by
          simp [tinyResidualOwned, hWsInv, hWsKc]
        rw [h, h']
        have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
        rw [hz, Nat.sub_zero]
      have hpres : TinyHeapPreserved ks ksFin := by
        exact TinyHeapPreserved.congr_input hWsInv hWsKc hpresFin
      have hrun : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps (fuel + 1) ks =
          (.ok oRoot, ksFin) := by
        rw [hstepArr, harrStep]
        exact hrunLoop
      have hiLt : ks.st.cur.i < ksFin.st.cur.i := by
        have h1 : ks.st.cur.i < ksWs.st.cur.i := by
          rw [hi, hWsI]
          have := tinySkipFrom_ge bs (i + 1)
          omega
        omega
      have hrootFin : TinyResultRoot ks oRoot := by
        left
        have hle : freshObjId ks.st.inv ≤ oRoot := by
          have hWsFresh : freshObjId ksWs.st.inv = freshObjId ks.st.inv := by
            simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
              tinySkipWsStep]
          rw [← hWsFresh]
          exact hfreshLeCur
        have hnot : oRoot ∉ ks.st.inv.heap.objects := by
          intro hmem
          have hlt := tinyFreshObjId_gt_local hmem
          exact absurd (Nat.lt_of_lt_of_le hlt hle) (Nat.lt_irrefl _)
        exact Heap.lookup_eq_none_of_not_mem_objects hnot
      refine ⟨oRoot, ksFin, hrun, hciFin, hcnFin, hbytesFin, ?_, ?_⟩
      · simpa [List.nil_append] using hdenFin
      · refine ⟨?_, ?_⟩
        · unfold TinyMethodOkPost
          refine ⟨hkeyFin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hmemFin, hWsMem]
          · rw [hdocFin, hWsDoc]
          · rw [hcnFin, ← hn]
          · rw [hbytesFin, ← hbytes]
          · exact hitemsFin
          · rw [hcodesFin, hWsCodes]
          · exact herrFin
          · exact hownedRoot
          · rw [show ksFin.st.inv.errRefs = [] from by
              unfold Invocation.errRefs; rw [herrFin]]
            simp
          · exact hiLt
          · exact hileFin
          · exact hresNext
        · refine ⟨hpres, ?_, ?_⟩
          · intro _
            exact hcontFin
          · exact hrootFin

private theorem TinyMembersAt.start_is_quote_p24 {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {k : Nat}
    (h : TinyMembersAt bs i ms k) : bs[i]? = some 0x22 := by
  cases h with
  | last hq _ _ _ _ => exact hq
  | cons hq _ _ _ _ _ => exact hq

/-- The object branch of `TinyValueFuelValueSpec`: an accepted nonempty object
body runs the keyed-string/value member loop with the outer-loop heap base
preserved, then installs the dictionary at the closing brace. -/
theorem tinyValueFuel_object_branch (fuel : Nat)
    (hchild : TinyValueFuelValueSpec fuel) : TinyObjectBranch fuel := by
  intro m0 ks bs i ms j hinv hitems herr hn hbytes hi hbound hcont hfuel
    hbrace hbody
  have hi_lt : i < bs.length := by
    have hlt := (ByteString.getElem?_eq_some_iff.mp hbrace).1
    simpa [ByteString.length_eq_size] using hlt
  have hguard : ¬ ks.st.cur.i ≥ ks.st.cur.n := by
    rw [hi, hn]; omega
  let ksOpen : TinyKeyClientState := tinyContainerAdvance ks 1
  let ksWs : TinyKeyClientState := tinyContainerSkipWs ksOpen
  have hOpenI : ksOpen.st.cur.i = i + 1 := by
    simp [ksOpen, tinyContainerAdvance, hi]
  have hOpenN : ksOpen.st.cur.n = bs.length := by
    simp [ksOpen, tinyContainerAdvance, hn]
  have hOpenB : ksOpen.st.cur.bytes = tinyByteAt bs := by
    simp [ksOpen, tinyContainerAdvance, hbytes]
  have hOpenLe : ksOpen.st.cur.i ≤ ksOpen.st.cur.n := by
    rw [hOpenI, hOpenN]; omega
  have hWsI : ksWs.st.cur.i = skipFrom bs (i + 1) := by
    have h := tinyContainerSkipWs_cursor (ks := ksOpen) hOpenB hOpenN hOpenLe
    simpa [ksWs, hOpenI] using h
  have hWsN : ksWs.st.cur.n = bs.length := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hn]
  have hWsB : ksWs.st.cur.bytes = tinyByteAt bs := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hbytes]
  have hWsItems : ksWs.st.items = [] := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, hitems]
  have hWsErr : ksWs.st.inv.err = none := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep,
      tinyContainerAdvance, herr]
  have hWsInv : ksWs.st.inv = ks.st.inv := by
    simp [ksWs, ksOpen, tinyContainerSkipWs, tinySkipWsStep, tinyContainerAdvance]
  have hWsKc : ksWs.kc = ks.kc := by
    simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep]
  have hWsMem : ksWs.st.mem = ks.st.mem := by
    simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep]
  have hWsDoc : ksWs.st.doc = ks.st.doc := by
    simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep]
  have hWsCodes : ksWs.st.codes = ks.st.codes := by
    simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep]
  have hcontWs : TinyKeyCacheContent ksWs.kc ksWs.st.inv := by
    simpa [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
      tinySkipWsStep] using hcont
  have hinvOpen : TinyKeyInvariant tinySingletons m0 ksOpen :=
    tinyContainerAdvance_invariant (k := 1) hinv (by rw [hi, hn]; omega)
  have hinvWs : TinyKeyInvariant tinySingletons m0 ksWs :=
    tinyContainerSkipWs_invariant hinvOpen
  have hstep := tinyValueFuel_dispatch_object (fuel := fuel) hn hbytes hi hbrace
  cases hbody with
  | empty hclosing =>
      have hsLt : skipFrom bs (i + 1) < bs.length :=
        (ByteString.getElem?_eq_some_iff.mp hclosing).1
      let ksClose : TinyKeyClientState := tinyContainerAdvance ksWs 1
      have hCloseI : ksClose.st.cur.i = skipFrom bs (i + 1) + 1 := by
        simp [ksClose, tinyContainerAdvance, hWsI]
      have hCloseN : ksClose.st.cur.n = bs.length := by
        simp [ksClose, tinyContainerAdvance, hWsN]
      have hCloseB : ksClose.st.cur.bytes = tinyByteAt bs := by
        simp [ksClose, tinyContainerAdvance, hWsB]
      have hCloseItems : ksClose.st.items = [] := by
        simp [ksClose, tinyContainerAdvance, hWsItems]
      have hCloseErr : ksClose.st.inv.err = none := by
        simp [ksClose, tinyContainerAdvance, hWsErr]
      have hCloseMem : ksClose.st.mem = ks.st.mem := by
        simp [ksClose, hWsMem, tinyContainerAdvance]
      have hCloseDoc : ksClose.st.doc = ks.st.doc := by
        simp [ksClose, hWsDoc, tinyContainerAdvance]
      have hCloseCodes : ksClose.st.codes = ks.st.codes := by
        simp [ksClose, hWsCodes, tinyContainerAdvance]
      have hCloseInv : ksClose.st.inv = ks.st.inv := by
        simp [ksClose, hWsInv, tinyContainerAdvance]
      have hCloseKc : ksClose.kc = ks.kc := by
        simp [ksClose, hWsKc, tinyContainerAdvance]
      have hinvClose : TinyKeyInvariant tinySingletons m0 ksClose := by
        apply tinyContainerAdvance_invariant hinvWs
        rw [hWsI, hWsN]; omega
      have hPost := shipped_newDict_post_data
        (m0 := m0) (base := ks) (ks := ksClose)
        (pairs := []) (members := [])
        hinv hcont
        (TinyHeapPreserved.congr_input hCloseInv hCloseKc
          (TinyHeapPreserved.refl ksClose))
        (by intro x hx; cases hx)
        (by
          intro x
          have hEq : tinyResidualOwned ksClose x = tinyResidualOwned ks x := by
            rw [tinyResidualOwned, tinyResidualOwned, hCloseInv, hCloseKc]
          rw [hEq, hCloseItems]
          have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
          rw [hz, Nat.add_zero])
        hinvClose
        (by simpa [livePairSlots] using hCloseItems)
        hCloseErr (ParserObjectEntriesDenote.nil)
      dsimp only at hPost
      obtain ⟨hcall0, hkeyFin0, hmemFin0, hdocFin0, hcurFin0, hcodesFin0,
        hitemsFin0, herrFin0, hownFin0, hresFin0, hownRoot0, herrRefsFin0,
        hdenObj0, hcontFin0, hpresFin0⟩ := hPost
      let oRoot : ObjId := freshObjId ksClose.st.inv
      let invDict :=
        tinyDictInstall (ksClose.st.inv.alloc oRoot (.dict [])) oRoot []
      let ksFin : TinyKeyClientState :=
        { ksClose with st := { ksClose.st with inv := invDict, items := [] } }
      have hcallFin : shippedTinyValueOps.newDict ksClose [] =
          (.ok oRoot, ksFin) := by
        have h := hcall0
        rw [hCloseItems] at h
        simpa [oRoot, ksFin, invDict, clearedPairsSlots] using h
      have hfinRun : tinyContainerEmptyResult
          (shippedTinyValueOps.newDict ksClose []) = (.ok oRoot, ksFin) := by
        rw [hcallFin]; rfl
      have hkeyFin : TinyKeyInvariant tinySingletons m0 ksFin := by
        simpa [oRoot, ksFin, invDict] using hkeyFin0
      have hmemFin : ksFin.st.mem = ksClose.st.mem := by
        simpa [oRoot, ksFin, invDict] using hmemFin0
      have hdocFin : ksFin.st.doc = ksClose.st.doc := by
        simpa [oRoot, ksFin, invDict] using hdocFin0
      have hcurFin : ksFin.st.cur = ksClose.st.cur := by
        simpa [oRoot, ksFin, invDict] using hcurFin0
      have hcodesFin : ksFin.st.codes = ksClose.st.codes := by
        simpa [oRoot, ksFin, invDict] using hcodesFin0
      have hitemsFin : ksFin.st.items = [] := by
        simpa [oRoot, ksFin, invDict] using hitemsFin0
      have herrFin : ksFin.st.inv.err = none := by
        simpa [oRoot, ksFin, invDict] using herrFin0
      have hownedRoot : oRoot ∈ ksFin.st.inv.owned := by
        simpa [oRoot, ksFin, invDict] using hownRoot0
      have herrRefsFin : oRoot ∉ ksFin.st.inv.errRefs := by
        simpa [oRoot, ksFin, invDict] using herrRefsFin0
      have hresFin : ∀ x : ObjId, tinyResidualOwned ksFin x =
          tinyResidualOwned ks x + (if x = oRoot then 1 else 0) := by
        intro x
        have h := hresFin0 x
        have hEq : tinyResidualOwned ksClose x = tinyResidualOwned ks x := by
          rw [tinyResidualOwned, tinyResidualOwned, hCloseInv, hCloseKc]
        rw [hEq, hCloseItems] at h
        have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
        rw [hz, Nat.sub_zero] at h
        simpa [oRoot, ksFin, invDict] using h
      have hcontFin : TinyKeyCacheContent ksFin.kc ksFin.st.inv := by
        have hcontClose : TinyKeyCacheContent ksClose.kc ksClose.st.inv := by
          simpa [ksClose, hCloseKc, hCloseInv] using hcont
        have h := hcontFin0 hcontClose
        simpa [oRoot, ksFin, invDict] using h
      have hpresFin : TinyHeapPreserved ks ksFin := by
        simpa [oRoot, ksFin, invDict] using hpresFin0
      have hdenFin : TinyValueDenotes tinySingletons ksFin.st.inv oRoot
          (.object []) := by
        simpa [oRoot, ksFin, invDict] using hdenObj0
      have hrun : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps
          (fuel + 1) ks = (.ok oRoot, ksFin) := by
        rw [hstep]
        have hresStep := tinyObjectStep_empty_eq
          (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
          (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
          (ks := ks) (bs := bs) (i := i) hbytes hn hi hbrace hclosing
        rw [hresStep, hfinRun]
      have hrootEmpty : TinyResultRoot ks oRoot := by
        left
        have hEq : oRoot = freshObjId ks.st.inv := by
          simp [oRoot, ksClose, ksWs, ksOpen, tinyContainerAdvance,
            tinyContainerSkipWs, tinySkipWsStep]
        rw [hEq]
        exact Heap.lookup_eq_none_of_not_mem_objects
          tinyFreshObjId_notMemObjects_local
      refine ⟨oRoot, ksFin, hrun, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcurFin, hCloseI]
      · rw [hcurFin]; exact hCloseN
      · rw [hcurFin]; exact hCloseB
      · exact hdenFin
      · refine ⟨?_, ?_⟩
        · unfold TinyMethodOkPost
          refine ⟨hkeyFin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hmemFin, hCloseMem]
          · rw [hdocFin, hCloseDoc]
          · rw [hcurFin, hCloseN, ← hn]
          · rw [hcurFin, hCloseB, ← hbytes]
          · exact hitemsFin
          · rw [hcodesFin, hCloseCodes]
          · exact herrFin
          · exact hownedRoot
          · exact herrRefsFin
          · rw [hi, hcurFin, hCloseI]
            have hskip := tinySkipFrom_ge bs (i + 1)
            omega
          · rw [hcurFin, hCloseI, hCloseN]; omega
          · exact hresFin
        · refine ⟨hpresFin, ?_, ?_⟩
          · intro _
            exact hcontFin
          · exact hrootEmpty
  | members hm =>
      have hsLt : skipFrom bs (i + 1) < bs.length :=
        TinyMembersAt.start_lt_length hm
      have hquoteAt : bs[skipFrom bs (i + 1)]? = some 0x22 :=
        TinyMembersAt.start_is_quote_p24 hm
      have hbyteWs : tinyContainerByte ksWs = bs[skipFrom bs (i + 1)] := by
        unfold tinyContainerByte
        rw [hWsB, hWsI]
        exact tinyByteAt_eq_getElem_of_lt hsLt
      have hcondFalse : ¬ (ksWs.st.cur.i < ksWs.st.cur.n ∧
          tinyContainerByte ksWs = 0x7D) := by
        rintro ⟨-, hb⟩
        rw [hbyteWs] at hb
        have hsome : bs[skipFrom bs (i + 1)]? = some 0x7D := by
          rw [ByteString.getElem?_eq_getElem
            (by simpa [ByteString.length_eq_size] using hsLt)]
          exact congrArg some hb
        rw [hsome] at hquoteAt
        injection hquoteAt with hEq
        exact absurd hEq (by decide)
      have hobjStep : tinyObjectStep tinySingletons dictEnv shippedTinyValueOps
          (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
          (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
          ks =
          tinyObjectLoop tinySingletons dictEnv shippedTinyValueOps
            (tinyValueFuel tinySingletons dictEnv shippedTinyValueOps fuel)
            (tinyStringStep tinySingletons dictEnv shippedTinyValueOps true)
            (ksWs.st.cur.n + 1) ksWs := by
        unfold tinyObjectStep
        dsimp only
        rw [if_neg hcondFalse]
      have hfuelLoop : fuel + skipFrom bs (i + 1) ≥ bs.length + 1 := by
        have hskip := tinySkipFrom_ge bs (i + 1)
        omega
      have hloopFuel : bs.length - skipFrom bs (i + 1) + 1 ≤
          ksWs.st.cur.n + 1 := by
        rw [hWsN]; omega
      have hloopRes := (tinyObjectLoop_members (fuelOuter := fuel)
        (m0 := m0) (bs := bs) (base := ksWs)
        (p0 := skipFrom bs (i + 1)) (pairs := []) (members := []) hm)
        hchild hinvWs hcontWs (ksWs.st.cur.n + 1) ksWs hinvWs hWsItems
        hWsErr hWsN hWsB hWsI hbound hfuelLoop
        (by simp [hWsI]) (by simp) hloopFuel hcontWs
        (TinyHeapPreserved.refl ksWs)
        (by intro x hx; cases hx)
        (by
          intro x
          have hz : (slotIds ksWs.st.items).occurs x = 0 := by
            rw [hWsItems]; rfl
          rw [hz, Nat.add_zero])
        rfl rfl rfl ParserObjectEntriesDenote.nil
      obtain ⟨oRoot, ksFin, hrunLoop, hciFin, hcnFin, hbytesFin, hitemsFin,
        herrFin, hkeyFin, hmemFin, hdocFin, hcodesFin, hresFin, hownedRoot,
        herrRefsFin, hiFin, hileFin, hpresFin, hdenFin, hcontFin,
        hfreshLeCur⟩ := hloopRes
      have hresNext : ∀ x : ObjId, tinyResidualOwned ksFin x =
          tinyResidualOwned ks x + (if x = oRoot then 1 else 0) := by
        intro x
        have h := hresFin x
        have h' : tinyResidualOwned ksWs x = tinyResidualOwned ks x := by
          rw [tinyResidualOwned, tinyResidualOwned, hWsInv, hWsKc]
        rw [h, h']
      have hpres : TinyHeapPreserved ks ksFin := by
        exact TinyHeapPreserved.congr_input hWsInv hWsKc hpresFin
      have hrun : tinyValueFuel tinySingletons dictEnv shippedTinyValueOps
          (fuel + 1) ks = (.ok oRoot, ksFin) := by
        rw [hstep, hobjStep]
        exact hrunLoop
      have hiLt : ks.st.cur.i < ksFin.st.cur.i := by
        have h1 : ks.st.cur.i < ksWs.st.cur.i := by
          rw [hi, hWsI]
          have := tinySkipFrom_ge bs (i + 1)
          omega
        omega
      have hrootFin : TinyResultRoot ks oRoot := by
        left
        have hle : freshObjId ks.st.inv ≤ oRoot := by
          have hWsFresh : freshObjId ksWs.st.inv = freshObjId ks.st.inv := by
            simp [ksWs, ksOpen, tinyContainerAdvance, tinyContainerSkipWs,
              tinySkipWsStep]
          rw [← hWsFresh]
          exact hfreshLeCur
        have hnot : oRoot ∉ ks.st.inv.heap.objects := by
          intro hmem
          have hlt := tinyFreshObjId_gt_local hmem
          exact absurd (Nat.lt_of_lt_of_le hlt hle) (Nat.lt_irrefl _)
        exact Heap.lookup_eq_none_of_not_mem_objects hnot
      refine ⟨oRoot, ksFin, hrun, hciFin, hcnFin, hbytesFin, ?_, ?_⟩
      · simpa [List.nil_append] using hdenFin
      · refine ⟨?_, ?_⟩
        · unfold TinyMethodOkPost
          refine ⟨hkeyFin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hmemFin, hWsMem]
          · rw [hdocFin, hWsDoc]
          · rw [hcnFin, ← hn]
          · rw [hbytesFin, ← hbytes]
          · exact hitemsFin
          · rw [hcodesFin, hWsCodes]
          · exact herrFin
          · exact hownedRoot
          · exact herrRefsFin
          · exact hiLt
          · exact hileFin
          · exact hresNext
        · refine ⟨hpres, ?_, ?_⟩
          · intro _
            exact hcontFin
          · exact hrootFin

/-- The literal, array and object branches are discharged; only the string and
number branches remain as explicit parameters. -/
theorem TinyValueFuelValueSpec_of_remainingBranches
    (hstr : ∀ fuel : Nat, TinyStringBranch fuel)
    (hnum : ∀ fuel : Nat, TinyNumberBranch fuel) :
    ∀ fuel : Nat, TinyValueFuelValueSpec fuel :=
  TinyValueFuelValueSpec_of_branches tinyValueFuel_literal_branch
    hstr hnum (fun fuel ih => tinyValueFuel_array_branch fuel ih)
    (fun fuel ih => tinyValueFuel_object_branch fuel ih)

/-- All five shipped `Tiny` method branches are discharged, so the per-value
source contract holds at every fuel. -/
theorem TinyValueFuelValueSpec_of_containerBranches :
    ∀ fuel : Nat, TinyValueFuelValueSpec fuel :=
  TinyValueFuelValueSpec_of_remainingBranches
    (fun fuel => tinyValueFuel_string_branch fuel)
    (fun fuel => tinyValueFuel_number_branch fuel)

/-- The per-value source contract holds at every fuel: literal, string, number,
array and object branches are all discharged. -/
theorem tinyValueFuelValueSpec : ∀ fuel : Nat, TinyValueFuelValueSpec fuel :=
  TinyValueFuelValueSpec_of_containerBranches

/-- Unconditional shipped tiny-builder agreement over `ModelFused.tinyAccept`'s
accepting domain: every accepted document is constructed by the shipped source
tiny builder as a CPython object denoting the model value. -/
theorem shippedTiny_tinyAccept_agreement
    (bs : List UInt8) (v : Value)
    (hacc : ModelFused.tinyAccept (ByteString.literal bs) = some v) :
    let b : Bytes := ByteString.literal bs
    let a := tinyDocArena bs
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bs.length
    let out := tinyFullRunStep tinySingletons dictEnv shippedTinyValueOps ks
    ∃ o : ObjId, out.1 = .ok o ∧
      TinyValueDenotes tinySingletons out.2.st.inv o v :=
  shippedTiny_tinyAccept_agreement_of_valueFuel tinyValueFuelValueSpec bs v hacc

theorem witness_tinyValueFuel_number_signed :
    let bytes : List UInt8 := [0x2D, 0x31]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 2 ∧ ks'.st.cur.n = 2 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.number (ByteString.literal [0x2D, 0x31])) := by
  dsimp only
  let bytes : List UInt8 := [0x2D, 0x31]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 2 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstartInv := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstartInv
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstartInv
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 2 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  have hnumstart : TinyNumberStart b 0 := by
    unfold TinyNumberStart
    left
    decide +kernel
  have hnum : tinyNumber b 0 =
      some (.number (ByteString.literal [0x2D, 0x31]), 2) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -, -⟩ :=
    tinyValueFuel_number_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .number (ByteString.literal [0x2D, 0x31])) (j := 2)
      hkey hitems herr hksn hbytes hksi hbound hnumstart hnum
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

theorem witness_tinyValueFuel_number_unsigned :
    let bytes : List UInt8 :=
        [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33,
         0x36, 0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 19 ∧ ks'.st.cur.n = 19 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.number (ByteString.literal
          [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33,
           0x36, 0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38])) := by
  dsimp only
  let bytes : List UInt8 :=
    [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33,
     0x36, 0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 19 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstartInv := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstartInv
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstartInv
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 19 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  let lex : Bytes := ByteString.literal
    [0x39, 0x32, 0x32, 0x33, 0x33, 0x37, 0x32, 0x30, 0x33,
     0x36, 0x38, 0x35, 0x34, 0x37, 0x37, 0x35, 0x38, 0x30, 0x38]
  have hnumstart : TinyNumberStart b 0 := by
    unfold TinyNumberStart
    right
    exact ⟨0x39, by decide +kernel, by decide +kernel⟩
  have hnum : tinyNumber b 0 = some (.number lex, 19) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -, -⟩ :=
    tinyValueFuel_number_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .number lex) (j := 19)
      hkey hitems herr hksn hbytes hksi hbound hnumstart hnum
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

theorem witness_tinyValueFuel_number_float :
    let bytes : List UInt8 := [0x31, 0x2E, 0x35]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 3 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 3 ∧ ks'.st.cur.n = 3 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.number (ByteString.literal [0x31, 0x2E, 0x35])) := by
  dsimp only
  let bytes : List UInt8 := [0x31, 0x2E, 0x35]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 3 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstartInv := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstartInv
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstartInv
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 3 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  have hnumstart : TinyNumberStart b 0 := by
    unfold TinyNumberStart
    right
    exact ⟨0x31, by decide +kernel, by decide +kernel⟩
  have hnum : tinyNumber b 0 =
      some (.number (ByteString.literal [0x31, 0x2E, 0x35]), 3) := by
    decide +kernel
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -, -⟩ :=
    tinyValueFuel_number_branch 2 (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (v := .number (ByteString.literal [0x31, 0x2E, 0x35])) (j := 3)
      hkey hitems herr hksn hbytes hksi hbound hnumstart hnum
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete source witness for the discharged nonempty array branch: the
shipped `Tiny.value` on `[true]` returns a list object denoting
`.array [.bool true]` at cursor `6`. -/
theorem witness_tinyValueFuel_array_single :
    let bytes : List UInt8 := [0x5B, 0x74, 0x72, 0x75, 0x65, 0x5D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 7 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 6 ∧ ks'.st.cur.n = 6 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o (.array [.bool true]) := by
  dsimp only
  let bytes : List UInt8 := [0x5B, 0x74, 0x72, 0x75, 0x65, 0x5D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 6 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 6 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  have hbracket : b[0]? = some 0x5B := by decide +kernel
  have hskip1 : skipFrom b 1 = 1 := by decide +kernel
  have hskip5 : skipFrom b 5 = 5 := by decide +kernel
  have hvtrue : TinyValueAt b 1 (.bool true) 5 :=
    TinyValueAt.literal (by decide +kernel : tinyLiteral b 1 = some (.bool true, 5))
  have hbody : TinyArrBodyAt b 1 [.bool true] 6 := by
    have hclose : b[skipFrom b 5]? = some 0x5D := by
      rw [hskip5]; decide +kernel
    have hlast : TinyElemsAt b 1 [.bool true] 5 := by
      have h := TinyElemsAt.last (bs := b) (i := 1) (v := .bool true) (j := 5)
        hvtrue hclose
      simpa [hskip5] using h
    have h := TinyArrBodyAt.elems (bs := b) (i := 1) (vs := [.bool true])
      (k := 5) (by simpa [hskip1] using hlast)
    simpa using h
  have hspec := tinyValueFuelValueSpec
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -⟩ :=
    tinyValueFuel_array_branch 6 (hspec 6) (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (vs := [.bool true]) (j := 6) hkey hitems herr hksn hbytes hksi
      hbound (tinyFullStart_content tinyInitialInvocation a.2 a.1 bytes.length)
      (by rw [hblen]; omega) hbracket hbody
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete source witness for the nonempty array comma recursion: the
shipped `Tiny.value` on `[true,false]` returns a list object denoting
`.array [.bool true, .bool false]` at cursor `12`. -/
theorem witness_tinyValueFuel_array_two :
    let bytes : List UInt8 :=
      [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x5D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 13 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 12 ∧ ks'.st.cur.n = 12 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.array [.bool true, .bool false]) := by
  dsimp only
  let bytes : List UInt8 :=
    [0x5B, 0x74, 0x72, 0x75, 0x65, 0x2C, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x5D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 12 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 12 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  have hbracket : b[0]? = some 0x5B := by decide +kernel
  have hskip1 : skipFrom b 1 = 1 := by decide +kernel
  have hskip5 : skipFrom b 5 = 5 := by decide +kernel
  have hskip6 : skipFrom b 6 = 6 := by decide +kernel
  have hskip11 : skipFrom b 11 = 11 := by decide +kernel
  have hvtrue : TinyValueAt b 1 (.bool true) 5 :=
    TinyValueAt.literal (by decide +kernel : tinyLiteral b 1 = some (.bool true, 5))
  have hvfalse : TinyValueAt b 6 (.bool false) 11 :=
    TinyValueAt.literal (by decide +kernel : tinyLiteral b 6 = some (.bool false, 11))
  have hbody : TinyArrBodyAt b 1 [.bool true, .bool false] 12 := by
    have hclose : b[skipFrom b 11]? = some 0x5D := by
      rw [hskip11]; decide +kernel
    have hlast : TinyElemsAt b 6 [.bool false] 11 := by
      have h := TinyElemsAt.last (bs := b) (i := 6) (v := .bool false) (j := 11)
        hvfalse hclose
      simpa [hskip11] using h
    have hcomma : b[skipFrom b 5]? = some 0x2C := by
      rw [hskip5]; decide +kernel
    have htailNext : TinyElemsAt b (skipFrom b (skipFrom b 5 + 1)) [.bool false] 11 := by
      simpa [hskip5, hskip6] using hlast
    have hcons : TinyElemsAt b 1 [.bool true, .bool false] 11 := by
      exact TinyElemsAt.cons (bs := b) (i := 1) (v := .bool true) (j := 5)
        (vs := [.bool false]) (k := 11) hvtrue hcomma htailNext
    have h := TinyArrBodyAt.elems (bs := b) (i := 1)
      (vs := [.bool true, .bool false]) (k := 11) (by simpa [hskip1] using hcons)
    simpa using h
  have hspec := tinyValueFuelValueSpec
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -⟩ :=
    tinyValueFuel_array_branch 12 (hspec 12) (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (vs := [.bool true, .bool false]) (j := 12) hkey hitems herr
      hksn hbytes hksi hbound
      (tinyFullStart_content tinyInitialInvocation a.2 a.1 bytes.length)
      (by rw [hblen]; omega) hbracket hbody
  refine ⟨o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete accepting witness for the discharged nonempty object branch: the
shipped `Tiny.value` on `{"a":true}` returns a dict object denoting
`.object [([0x61], .bool true)]` at cursor `10`. -/
theorem witness_tinyValueFuel_object_single :
    let bytes : List UInt8 :=
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ModelFused.tinyAccept b = some (.object [([0x61], .bool true)]) ∧
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 11 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 10 ∧ ks'.st.cur.n = 10 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.object [([0x61], .bool true)]) := by
  dsimp only
  let bytes : List UInt8 :=
    [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 10 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 10 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  have hbrace : b[0]? = some 0x7B := by decide +kernel
  have hskip1 : skipFrom b 1 = 1 := by decide +kernel
  have hskip4 : skipFrom b 4 = 4 := by decide +kernel
  have hskip5 : skipFrom b 5 = 5 := by decide +kernel
  have hskip9 : skipFrom b 9 = 9 := by decide +kernel
  have hstr : tinyString b 1 = some (.string [0x61], 4) := by decide +kernel
  have hvt : TinyValueAt b 5 (.bool true) 9 :=
    TinyValueAt.literal (by decide +kernel : tinyLiteral b 5 = some (.bool true, 9))
  have hmem : TinyMembersAt b 1 [([0x61], .bool true)] 9 := by
    have hq : b[1]? = some 0x22 := by decide +kernel
    have hcolon : b[skipFrom b 4]? = some 0x3A := by
      rw [hskip4]; decide +kernel
    have hval : TinyValueAt b (skipFrom b (skipFrom b 4 + 1)) (.bool true) 9 := by
      simpa [hskip4, hskip5] using hvt
    have hclose : b[skipFrom b 9]? = some 0x7D := by
      rw [hskip9]; decide +kernel
    have h := TinyMembersAt.last (bs := b) (i := 1) (cs := [0x61]) (nk := 4)
      (v := .bool true) (nv := 9) hq hstr hcolon hval hclose
    simpa [hskip9] using h
  have hbody : TinyObjBodyAt b 1 [([0x61], .bool true)] 10 := by
    have h := TinyObjBodyAt.members (bs := b) (i := 1)
      (ms := [([0x61], .bool true)]) (k := 9)
      (by simpa [hskip1] using hmem)
    simpa using h
  have hspec := tinyValueFuelValueSpec
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -⟩ :=
    tinyValueFuel_object_branch 10 (hspec 10) (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (ms := [([0x61], .bool true)]) (j := 10) hkey hitems herr
      hksn hbytes hksi hbound
      (tinyFullStart_content tinyInitialInvocation a.2 a.1 bytes.length)
      (by rw [hblen]; omega) hbrace hbody
  refine ⟨by decide +kernel, o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

/-- Concrete accepting witness for the nonempty object comma recursion: the
shipped `Tiny.value` on `{"a":true,"b":false}` returns a dict object denoting
`.object [([0x61], .bool true), ([0x62], .bool false)]` at cursor `20`. -/
theorem witness_tinyValueFuel_object_two :
    let bytes : List UInt8 :=
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x2C,
        0x22, 0x62, 0x22, 0x3A, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x7D]
    let b : Bytes := ByteString.literal bytes
    let a := tinyDocArena bytes
    let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
    ModelFused.tinyAccept b =
      some (.object [([0x61], .bool true), ([0x62], .bool false)]) ∧
    ∃ (o : ObjId) (ks' : TinyKeyClientState),
      tinyValueFuel tinySingletons dictEnv shippedTinyValueOps 21 ks = (.ok o, ks') ∧
      ks'.st.cur.i = 20 ∧ ks'.st.cur.n = 20 ∧
      TinyValueDenotes tinySingletons ks'.st.inv o
        (.object [([0x61], .bool true), ([0x62], .bool false)]) := by
  dsimp only
  let bytes : List UInt8 :=
    [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x2C,
      0x22, 0x62, 0x22, 0x3A, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x7D]
  let b : Bytes := ByteString.literal bytes
  let a := tinyDocArena bytes
  let ks := tinyFullStart tinySingletons tinyInitialInvocation a.2 a.1 bytes.length
  have hlen : bytes.length = 20 := by decide
  have hwf : a.2.WF := tinyDocArena_wf bytes
  have hread : ∀ k, k < bytes.length → a.1.Readable a.2 k := by
    intro k hk
    exact tinyDocArena_readable bytes k hk
  have hstart := tinyFullStart_invariant (S := tinySingletons)
    (inv0 := tinyInitialInvocation) tinyInitialInvocation_multiSafe rfl hwf hread
    (by rw [hlen]; decide : bytes.length ≤ 64)
  dsimp only at hstart
  obtain ⟨hkey, -, -, hitems, herr, -⟩ := hstart
  have hbytes : ks.st.cur.bytes = tinyByteAt b := by
    funext k
    change utf8MemByte a.1 a.2 k = tinyByteAt b k
    rw [tinyDocArena_utf8MemByte bytes k]
    unfold tinyByteAt
    simp [b, ByteString.getElem?_literal, List.getD_eq_getElem?_getD]
  have hksn : ks.st.cur.n = b.length := by
    change bytes.length = (ByteString.literal bytes).length
    rw [literal_length]
  have hksi : ks.st.cur.i = 0 := rfl
  have hblen : b.length = 20 := by rw [literal_length, hlen]
  have hbound : b.length ≤ tinyBoundBytes := by
    rw [hblen]; simp [tinyBoundBytes_eq]
  have hbrace : b[0]? = some 0x7B := by decide +kernel
  have hskip1 : skipFrom b 1 = 1 := by decide +kernel
  have hskip4 : skipFrom b 4 = 4 := by decide +kernel
  have hskip5 : skipFrom b 5 = 5 := by decide +kernel
  have hskip9 : skipFrom b 9 = 9 := by decide +kernel
  have hskip10 : skipFrom b 10 = 10 := by decide +kernel
  have hskip13 : skipFrom b 13 = 13 := by decide +kernel
  have hskip14 : skipFrom b 14 = 14 := by decide +kernel
  have hskip19 : skipFrom b 19 = 19 := by decide +kernel
  have hstr1 : tinyString b 1 = some (.string [0x61], 4) := by decide +kernel
  have hstr2 : tinyString b 10 = some (.string [0x62], 13) := by decide +kernel
  have hvt : TinyValueAt b 5 (.bool true) 9 :=
    TinyValueAt.literal (by decide +kernel : tinyLiteral b 5 = some (.bool true, 9))
  have hvf : TinyValueAt b 14 (.bool false) 19 :=
    TinyValueAt.literal (by decide +kernel : tinyLiteral b 14 = some (.bool false, 19))
  have hlast : TinyMembersAt b 10 [([0x62], .bool false)] 19 := by
    have hq : b[10]? = some 0x22 := by decide +kernel
    have hcolon : b[skipFrom b 13]? = some 0x3A := by
      rw [hskip13]; decide +kernel
    have hval : TinyValueAt b (skipFrom b (skipFrom b 13 + 1)) (.bool false) 19 := by
      simpa [hskip13, hskip14] using hvf
    have hclose : b[skipFrom b 19]? = some 0x7D := by
      rw [hskip19]; decide +kernel
    have h := TinyMembersAt.last (bs := b) (i := 10) (cs := [0x62]) (nk := 13)
      (v := .bool false) (nv := 19) hq hstr2 hcolon hval hclose
    simpa [hskip19] using h
  have hmem : TinyMembersAt b 1
      [([0x61], .bool true), ([0x62], .bool false)] 19 := by
    have hq : b[1]? = some 0x22 := by decide +kernel
    have hcolon : b[skipFrom b 4]? = some 0x3A := by
      rw [hskip4]; decide +kernel
    have hval : TinyValueAt b (skipFrom b (skipFrom b 4 + 1)) (.bool true) 9 := by
      simpa [hskip4, hskip5] using hvt
    have hcomma : b[skipFrom b 9]? = some 0x2C := by
      rw [hskip9]; decide +kernel
    have htail : TinyMembersAt b (skipFrom b (skipFrom b 9 + 1))
        [([0x62], .bool false)] 19 := by
      simpa [hskip9, hskip10] using hlast
    have h := TinyMembersAt.cons (bs := b) (i := 1) (cs := [0x61]) (nk := 4)
      (v := .bool true) (nv := 9)
      (ms := [([0x62], .bool false)]) (k := 19)
      hq hstr1 hcolon hval hcomma htail
    simpa [hskip9, hskip10] using h
  have hbody : TinyObjBodyAt b 1
      [([0x61], .bool true), ([0x62], .bool false)] 20 := by
    have h := TinyObjBodyAt.members (bs := b) (i := 1)
      (ms := [([0x61], .bool true), ([0x62], .bool false)]) (k := 19)
      (by simpa [hskip1] using hmem)
    simpa using h
  have hspec := tinyValueFuelValueSpec
  obtain ⟨o, ks', hrun, hci, hcn, -, hden, -⟩ :=
    tinyValueFuel_object_branch 20 (hspec 20) (m0 := a.2) (ks := ks) (bs := b)
      (i := 0) (ms := [([0x61], .bool true), ([0x62], .bool false)]) (j := 20)
      hkey hitems herr hksn hbytes hksi hbound
      (tinyFullStart_content tinyInitialInvocation a.2 a.1 bytes.length)
      (by rw [hblen]; omega) hbrace hbody
  refine ⟨by decide +kernel, o, ks', hrun, hci, ?_, hden⟩
  rw [hcn, hblen]

#print axioms tinyValueFuel_array_branch
#print axioms witness_tinyValueFuel_array_single
#print axioms witness_tinyValueFuel_array_two
#print axioms tinyValueFuel_object_branch
#print axioms witness_tinyValueFuel_object_single
#print axioms witness_tinyValueFuel_object_two
#print axioms tinyNumberFinish_int_source
#print axioms tinyNumberFinish_source
#print axioms tinyNumberStep_source
#print axioms tinyValueFuel_number_dispatch
#print axioms tinyValueFuel_number_branch
#print axioms witness_tinyValueFuel_number_signed
#print axioms witness_tinyValueFuel_number_unsigned
#print axioms witness_tinyValueFuel_number_float
#print axioms TinyValueFuelValueSpec_of_containerBranches
#print axioms TinyValueFuelValueSpec_of_remainingBranches
#print axioms tinyValueFuelValueSpec
#print axioms shippedTiny_tinyAccept_agreement

end Zjson.ParserProof.FusedRefinement
