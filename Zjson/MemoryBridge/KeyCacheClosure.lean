/-
Closure contracts for the shipped `KeyCache` aggregate declarations of
`python/src/zigolean_dom.zig` (`1482-1497`), extending
`KeyCacheSourceContracts` and `KeyCacheLayout`.

The module supplies the remaining obligations needed to close the `KeyCache`
builder/input source wall:

* exact source pins for `KeyEntry`, `KeyCache`, `key_cache_slots`, the
  `KeyCache` layout facts and the six key-cache method slices;
* the combined cell invariant linking `KeyCacheCellValid`,
  `KeyCacheImageValid` and the disabled/miss-streak coherence condition;
* preservation of that invariant under `findKey` and `rememberKey`, including
  the cell-level simulation of the full `FusedRememberKeyDenotes` contract;
* the layout-level synthetic `Fused.keyCache` allocation simulation over the
  local allocator contract and the `@memset`/scalar initialization stores;
* the layout-level `Fused.deinit` slot-order release list, cache-cell free and
  document-cell preservation bridge over `Fused_deinit_contract`;
* concrete non-vacuous M1 witnesses and the axiom census.

The compiler layout fact for the plain Zig structs remains the explicitly
supplied x86-64 `keyCacheSourceLayout` instance, matching the
`keyCacheSourceLayout_schema`/`keyCacheSourceLayout_decl_order` checks in
`KeyCacheSourceContracts`.
-/
import Zjson.MemoryBridge.KeyCacheSourceContracts
import Zjson.MemoryBridge.FusedDomDeinitContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source pins -/

theorem keyCacheClosure_source_pins :
    keyCacheLayoutSourceSliceTexts.length = 2 ∧
      fusedCacheSourceSliceTexts.length = 6 ∧
      sourceSlices.any (fun r =>
        r.path == "python/src/zigolean_dom.zig" && r.symbol == "KeyEntry" &&
          r.startLine == 1482 && r.endLine == 1488) = true ∧
      sourceSlices.any (fun r =>
        r.path == "python/src/zigolean_dom.zig" && r.symbol == "KeyCache" &&
          r.startLine == 1490 && r.endLine == 1497) = true ∧
      sourceSlices.any (fun r =>
        r.path == "python/src/zigolean_dom.zig" && r.symbol == "key_cache_slots" &&
          r.startLine == 1467 && r.endLine == 1467) = true := by
  refine ⟨keyCacheLayoutSourceSliceTexts_length, ?_,
    keyCacheSourcePins_present.1, keyCacheSourcePins_present.2.1,
    keyCacheSourcePins_present.2.2⟩
  decide

/-! ## Combined cell and image invariant -/

private theorem repeat_none_filterMap {α : Type} (n : Nat) :
    (List.replicate n (none : Option α)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem replicate_none_mem {n : Nat} {s : Option KeyEntrySource}
    (h : s ∈ List.replicate n none) : s = none := by
  induction n with
  | zero => simp at h
  | succ n ih =>
      simp only [List.replicate, List.mem_cons] at h
      rcases h with h | h
      · exact h
      · exact ih h

theorem emptyKeyCacheImage_valid :
    KeyCacheImageValid (emptyKeyCacheImage keyCacheSourceLayout) := by
  unfold KeyCacheImageValid emptyKeyCacheImage
  have hsl : keyCacheSourceLayout.slots.count = keyCacheSlots := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [keyCacheMaxLoad]
  · simp [keyCacheDisableAfter]
  · intro s hs e hse
    rw [hsl] at hs
    have hsn := replicate_none_mem hs
    rw [hsn] at hse
    cases hse
  · rw [hsl]
    have hf := repeat_none_filterMap (α := KeyEntrySource) (n := keyCacheSlots)
    change (0 : Nat) =
      ((List.replicate keyCacheSlots (none : Option KeyEntrySource)).filterMap id).length
    rw [hf]
    rfl

/-- The combined key-cache cell invariant: byte-level validity, decoded image
validity (load bound, miss bound, entry widths, used = occupancy) and the
source coherence that an enabled cache holds fewer than the miss cutoff. -/
def KeyCacheCellInv (c : Cell) : Prop :=
  KeyCacheCellValid c ∧ KeyCacheImageValid (kcDecode c) ∧
    ((kcDecode c).disabled = false →
      (kcDecode c).missStreak < keyCacheDisableAfter)

theorem kcInitEmpty_inv (c : Cell) (hext : c.extent = kcCacheSize) :
    KeyCacheCellInv (kcInitEmpty c) := by
  refine ⟨kcInitEmpty_valid c hext, ?_, ?_⟩
  · rw [kcInitEmpty_decode]
    exact emptyKeyCacheImage_valid
  · rw [kcInitEmpty_decode]
    simp [emptyKeyCacheImage, keyCacheDisableAfter]

theorem kcImageValid_setMissStreak {kc : KeyCacheImage}
    (h : KeyCacheImageValid kc) {v : Nat}
    (hv : v ≤ keyCacheDisableAfter) :
    KeyCacheImageValid { kc with missStreak := v } := by
  rcases h with ⟨hused, hmiss, hentries, hocc⟩
  exact ⟨hused, hv, hentries, hocc⟩

theorem kcImageValid_setDisabled {kc : KeyCacheImage}
    (h : KeyCacheImageValid kc) (b : Bool) :
    KeyCacheImageValid { kc with disabled := b } := by
  rcases h with ⟨hused, hmiss, hentries, hocc⟩
  exact ⟨hused, hmiss, hentries, hocc⟩

theorem kcSetMissStreak_cell_image {c : Cell} (v : Nat)
    (h : KeyCacheCellInv c) (hv : v ≤ keyCacheDisableAfter) :
    KeyCacheCellValid (kcSetMissStreak c v) ∧
      KeyCacheImageValid (kcDecode (kcSetMissStreak c v)) := by
  have hv32 : v < 2 ^ 32 := by
    have hd := hv
    simp [keyCacheDisableAfter] at hd
    omega
  refine ⟨kcSetMissStreak_valid v h.1 hv32, ?_⟩
  rw [kcDecode_setMissStreak, Nat.mod_eq_of_lt hv32]
  exact kcImageValid_setMissStreak h.2.1 hv

theorem kcSetMissStreak_inv_lt {c : Cell} (v : Nat)
    (h : KeyCacheCellInv c) (hv : v < keyCacheDisableAfter) :
    KeyCacheCellInv (kcSetMissStreak c v) := by
  have himg := kcSetMissStreak_cell_image v h (Nat.le_of_lt hv)
  refine ⟨himg.1, himg.2, ?_⟩
  have hv32 : v < 2 ^ 32 := by
    have hd := hv
    simp [keyCacheDisableAfter] at hd
    omega
  rw [kcDecode_setMissStreak]
  have hvmod : v % 2 ^ 32 = v := Nat.mod_eq_of_lt hv32
  intro hd
  simpa [hvmod] using hv

theorem kcSetDisabled_true_inv {c : Cell} (h : KeyCacheCellInv c) :
    KeyCacheCellInv (kcSetDisabled c true) := by
  refine ⟨kcSetDisabled_valid h.1 true, ?_, ?_⟩
  · rw [kcDecode_setDisabled]
    exact kcImageValid_setDisabled h.2.1 true
  · rw [kcDecode_setDisabled]
    simp

/-! ## `findKey` invariant preservation -/

private theorem kcFindKeyAux_inv (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len slot fuel : Nat)
    (hslot : slot < keyCacheSlots)
    (hinv : KeyCacheCellInv c)
    (hdis : (kcDecode c).disabled = false) :
    KeyCacheCellInv (kcFindKeyAux m codec c bytes len slot fuel).2 := by
  induction fuel generalizing slot with
  | zero =>
      simpa [kcFindKeyAux] using hinv
  | succ fuel ih =>
      unfold kcFindKeyAux
      cases hread : kcReadSlot c slot with
      | none =>
          simp only [hread]
          by_cases hload : keyCacheMaxLoad ≤ kcReadUsed c
          · rw [if_pos hload]
            have hmissLe : kcReadMiss c + 1 ≤ keyCacheDisableAfter := by
              have hlt := hinv.2.2 hdis
              have hR : kcReadMiss c = (kcDecode c).missStreak := rfl
              have hD : keyCacheDisableAfter = keyCacheDisableAfter := rfl
              omega
            by_cases hdisT : keyCacheDisableAfter ≤ kcReadMiss c + 1
            · rw [if_pos hdisT]
              obtain ⟨hval, himg⟩ :=
                kcSetMissStreak_cell_image (kcReadMiss c + 1) hinv hmissLe
              refine ⟨?_, ?_, ?_⟩
              · exact kcSetDisabled_valid hval true
              · rw [kcDecode_setDisabled]
                exact kcImageValid_setDisabled himg true
              · rw [kcDecode_setDisabled]
                simp
            · rw [if_neg hdisT]
              exact kcSetMissStreak_inv_lt (kcReadMiss c + 1) hinv
                (Nat.lt_of_not_ge hdisT)
          · rw [if_neg hload]
            exact hinv
      | some e =>
          simp only [hread]
          by_cases hm : (e.toKeyEntryAt m codec).matchesB bytes len = true
          · rw [if_pos hm]
            have h0 : (0 : Nat) < keyCacheDisableAfter := by decide
            exact kcSetMissStreak_inv_lt 0 hinv h0
          · rw [if_neg hm]
            exact ih ((slot + 1) % keyCacheSlots)
              (Nat.mod_lt _ (by decide))

theorem kcFindKeyCell_inv (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat)
    (hinv : KeyCacheCellInv c) :
    KeyCacheCellInv (kcFindKeyCell m codec c bytes len).2 := by
  unfold kcFindKeyCell
  by_cases hdis : kcReadDisabled c
  · simp [hdis]
    exact hinv
  · rw [if_neg hdis]
    apply kcFindKeyAux_inv m codec c bytes len
      (keyHashSlot bytes len) keyCacheSlots (keyHashSlot_lt bytes len) hinv
    have hdis' : (kcDecode c).disabled = false := by
      simpa [kcDecode, kcReadDisabled] using hdis
    exact hdis'

theorem kcFindKeyLayout_cell_inv (st : FusedBuilderState) (m : Mem)
    (codec : KeyEntryPtrCodec) (c : Cell) (bytes : List UInt8) (len : Nat)
    (hinv : KeyCacheCellInv c) :
    KeyCacheCellInv (kcFindKeyLayout st m codec c bytes len).2.2 := by
  unfold kcFindKeyLayout
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact hinv
  · rw [if_neg hgate]
    cases hkc : st.keyCache with
    | none => exact hinv
    | some kc =>
        simpa using kcFindKeyCell_inv m codec c bytes len hinv

theorem kcFindKeyLayout_state (st : FusedBuilderState) (m : Mem)
    (codec : KeyEntryPtrCodec) (c : Cell) (bytes : List UInt8) (len : Nat)
    {kc : KeyCacheState} (hkc : st.keyCache = some kc)
    (hstate : kc = kcStateAt m codec c) :
    let out := kcFindKeyLayout st m codec c bytes len
    ∃ kc', out.2.1.keyCache = some kc' ∧
      kc' = kcStateAt m codec out.2.2 := by
  unfold kcFindKeyLayout
  dsimp only
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · simp only [hgate, if_true]
    exact ⟨kc, hkc, hstate⟩
  · simp only [hgate, if_false]
    cases hc : st.keyCache with
    | none =>
        rw [hc] at hkc
        cases hkc
    | some k =>
        simp only [FusedSetKeyCache]
        exact ⟨_, rfl, rfl⟩

theorem keyCache_findKey_closed_contract {st : FusedBuilderState} {m : Mem}
    {codec : KeyEntryPtrCodec} {c : Cell} {kc : KeyCacheState}
    {bytes : List UInt8} {len : Nat}
    (hkc : st.keyCache = some kc)
    (hstate : kc = kcStateAt m codec c)
    (hinv : KeyCacheCellInv c) :
    let out := kcFindKeyLayout st m codec c bytes len
    out.1 = (FusedFindKeyDenotes st bytes len).1 ∧
      out.2.1 = (FusedFindKeyDenotes st bytes len).2 ∧
      KeyCacheCellInv out.2.2 ∧
      ∃ kc', out.2.1.keyCache = some kc' ∧
        kc' = kcStateAt m codec out.2.2 := by
  have hvalid : KeyCacheImageValid (kcDecode c) := hinv.2.1
  have href := kcFindKeyLayout_refines
    (st := st) (m := m) (codec := codec) (c := c) (kc := kc)
    (bytes := bytes) (len := len) hkc hstate hvalid
  refine ⟨href.1, href.2, kcFindKeyLayout_cell_inv st m codec c bytes len hinv, ?_⟩
  exact kcFindKeyLayout_state st m codec c bytes len hkc hstate

/-! ## `rememberKey` invariant preservation and cell simulation -/

private theorem list_mem_set {α : Type} [DecidableEq α] {l : List α}
    {i : Nat} {v x : α} (h : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  induction l generalizing i with
  | nil => simp [List.set] at h
  | cons a t ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.mem_cons] at h
          rcases h with h | h
          · exact Or.inr h
          · exact Or.inl (List.mem_cons_of_mem a h)
      | succ n =>
          simp only [List.set_cons_succ, List.mem_cons] at h
          rcases h with hxa | hset
          · exact Or.inl (by rw [hxa]; exact List.mem_cons_self)
          · rcases ih hset with hm | heq
            · exact Or.inl (List.mem_cons_of_mem a hm)
            · exact Or.inr heq

private theorem list_set_filterMap_length_none {α : Type}
    {l : List (Option α)} {i : Nat} {v : α}
    (hi : i < l.length) (hnone : l[i]? = some none) :
    ((l.set i (some v)).filterMap id).length =
      (l.filterMap id).length + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero =>
          have hx : x = none := by
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hnone
            exact hnone
          subst x
          simp [List.set, List.filterMap]
      | succ n =>
          have hn : n < xs.length := by simpa using hi
          have hnone' : xs[n]? = some none := by simpa using hnone
          have hrec := ih hn hnone'
          cases x <;> simp [List.set, List.filterMap, hrec] <;> omega

theorem kcImageValid_writeSlotSome {kc : KeyCacheImage} {i : Nat}
    {e : KeyEntrySource} (h : KeyCacheImageValid kc)
    (hi : i < kc.slots.length) (hnone : kc.slots[i]? = some none)
    (husedLt : kc.used < keyCacheMaxLoad)
    (he : KeyCacheEntryInRange e) (hlen : e.len ≤ keyCacheMaxKey) :
    KeyCacheImageValid { kc with
      slots := kc.slots.set i (some e)
      used := kc.used + 1 } := by
  rcases h with ⟨hused, hmiss, hentries, hocc⟩
  refine ⟨?_, hmiss, ?_, ?_⟩
  · change kc.used + 1 ≤ keyCacheMaxLoad
    omega
  · intro s hs e' hse
    rcases list_mem_set hs with hm | heq
    · exact hentries s hm e' hse
    · have he' : e' = e := by
        have hh : some e = some e' := by
          rw [heq] at hse
          exact hse
        exact Option.some.inj hh.symm
      subst he'
      exact ⟨he, hlen⟩
  · dsimp only
    rw [list_set_filterMap_length_none hi hnone]
    omega

theorem kcRememberKeyWrite_cell_image (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (s : Nat) (ptrWord len : Nat) (obj : ObjId)
    (hinv : KeyCacheCellInv c)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hlen : len ≤ keyCacheMaxKey)
    (hslt : s < keyCacheSlots)
    (hslotNone : kcDecodeSlot c s = none)
    (hused : (kcStateAt m codec c).used < keyCacheMaxLoad) :
    KeyCacheCellValid
        (kcRememberKeyWrite c s ptrWord len obj) ∧
      KeyCacheImageValid
        (kcDecode (kcRememberKeyWrite c s ptrWord len obj)) := by
  have hentry : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj) := he
  have hslotGet : (kcDecode c).slots[s]? = some none := by
    unfold kcDecode
    have hr : ((List.range keyCacheSlots).map
        (fun i => kcDecodeSlot c i))[s]? =
        some (kcDecodeSlot c s) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hslt)]
      simp
    rw [hr, hslotNone]
  have hslotsLen : s < (kcDecode c).slots.length := by
    unfold kcDecode
    simp [hslt]
  have himgWrite := kcImageValid_writeSlotSome
    (kc := kcDecode c) hinv.2.1 hslotsLen hslotGet
    (by simpa [kcStateAt, KeyCacheImage.toKeyCacheStateAt, kcDecode] using hused)
    hentry hlen
  have husedMod : (kcReadUsed c + 1) % 2 ^ 32 = (kcDecode c).used + 1 := by
    have hlt : kcReadUsed c + 1 < 2 ^ 32 := by
      have hEq : kcReadUsed c = (kcStateAt m codec c).used := rfl
      have hm : keyCacheMaxLoad < 2 ^ 32 := by decide
      omega
    rw [Nat.mod_eq_of_lt hlt]
    rfl
  have hdec : kcDecode (kcRememberKeyWrite c s ptrWord len obj) =
      { kcDecode c with
        slots := (kcDecode c).slots.set s (some (kcRememberKeyEntry ptrWord len obj))
        used := (kcDecode c).used + 1 } := by
    unfold kcRememberKeyWrite
    rw [kcDecode_setUsed]
    have hwrite := kcDecode_writeSlotSome c s (kcRememberKeyEntry ptrWord len obj)
      hslt hentry
    rw [hwrite]
    simp only [husedMod]
  have hvalWrite := kcWriteSlotSome_valid hinv.1 s
    (kcRememberKeyEntry ptrWord len obj) hslt hentry
  have hval : KeyCacheCellValid (kcRememberKeyWrite c s ptrWord len obj) := by
    unfold kcRememberKeyWrite
    apply kcSetUsed_valid
    · exact hvalWrite
    · have hlt : kcReadUsed c + 1 < 2 ^ 32 := by
        have hEq : kcReadUsed c = (kcStateAt m codec c).used := rfl
        have hm : keyCacheMaxLoad < 2 ^ 32 := by decide
        omega
      exact hlt
  refine ⟨hval, ?_⟩
  rw [hdec]
  exact himgWrite

theorem kcRememberKeyWrite_inv (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (s : Nat) (ptrWord len : Nat) (obj : ObjId)
    (hinv : KeyCacheCellInv c)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hlen : len ≤ keyCacheMaxKey)
    (hslt : s < keyCacheSlots)
    (hslotNone : kcDecodeSlot c s = none)
    (hused : (kcStateAt m codec c).used < keyCacheMaxLoad) :
    KeyCacheCellInv (kcRememberKeyWrite c s ptrWord len obj) := by
  have himg := kcRememberKeyWrite_cell_image m codec c s ptrWord len obj
    hinv he hlen hslt hslotNone hused
  refine ⟨himg.1, himg.2, ?_⟩
  have hdec : kcDecode (kcRememberKeyWrite c s ptrWord len obj) =
      { kcDecode c with
        slots := (kcDecode c).slots.set s (some (kcRememberKeyEntry ptrWord len obj))
        used := (kcDecode c).used + 1 } := by
    unfold kcRememberKeyWrite
    rw [kcDecode_setUsed]
    have hwrite := kcDecode_writeSlotSome c s (kcRememberKeyEntry ptrWord len obj)
      hslt he
    rw [hwrite]
    have hlt : kcReadUsed c + 1 < 2 ^ 32 := by
      have hEq : kcReadUsed c = (kcStateAt m codec c).used := rfl
      have hm : keyCacheMaxLoad < 2 ^ 32 := by decide
      omega
    have hmod : (kcReadUsed c + 1) % 2 ^ 32 = kcReadUsed c + 1 :=
      Nat.mod_eq_of_lt hlt
    simp only [hmod]
    rfl
  rw [hdec]
  intro hdis
  have hdis' : (kcDecode c).disabled = false := by simpa using hdis
  exact hinv.2.2 hdis'

private theorem kc_firstEmpty_some {slots : List (Option KeyEntry)}
    {i : Nat} (h : firstEmpty? slots = some i) :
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

private theorem kc_rotated_getElem? {α : Type} (slots : List α)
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

private theorem kcFindEmptySlot_props {slots : List (Option KeyEntry)}
    {start s : Nat} (hstart : start < slots.length)
    (hslots : slots.length = keyCacheSlots)
    (h : findEmptySlot? slots start = some s) :
    s < keyCacheSlots ∧ slots.getD s none = none := by
  let rot := slots.drop start ++ slots.take start
  have hfind : findEmptySlot? slots start =
      match firstEmpty? rot with
      | none => none
      | some i => some ((start + i) % keyCacheSlots) := by
    simp only [findEmptySlot?, rot]
    rfl
  rw [hfind] at h
  cases hfirst : firstEmpty? rot with
  | none =>
      rw [hfirst] at h
      cases h
  | some i =>
      rw [hfirst] at h
      have hsEq : (start + i) % keyCacheSlots = s := Option.some.inj h
      have hfirstProps := kc_firstEmpty_some hfirst
      have hles : i < slots.length := by
        have hir := hfirstProps.1
        have hrotLen : rot.length = slots.length := by
          simp [rot, List.length_append, List.length_drop, List.length_take]
          have hle : start ≤ slots.length := Nat.le_of_lt hstart
          omega
        rwa [hrotLen] at hir
      have hrotGet := kc_rotated_getElem? slots hstart hles
      have hslotGet : slots[(start + i) % slots.length]? = some none := by
        rw [← hrotGet]
        exact hfirstProps.2
      have hmodLen : (start + i) % slots.length = s := by
        rw [hslots, hsEq]
      have hslot' : slots[s]? = some none := by
        rw [← hmodLen]
        exact hslotGet
      have hslt : s < keyCacheSlots := by
        rw [← hsEq]
        exact Nat.mod_lt _ (by decide)
      refine ⟨hslt, ?_⟩
      rw [List.getD_eq_getElem?_getD, hslot']
      rfl

private theorem kcDecodeSlot_none_of_stateSlot_none (m : Mem)
    (codec : KeyEntryPtrCodec) (c : Cell) {s : Nat}
    (hslt : s < keyCacheSlots)
    (hnone : (kcStateAt m codec c).slots.getD s none = none) :
    kcDecodeSlot c s = none := by
  have hstateSlot : cacheSlot (kcStateAt m codec c).slots s = none := by
    rw [cacheSlot_eq_getD]
    exact hnone
  have hrel := kcReadSlot_state m codec c hslt
  rw [hstateSlot] at hrel
  have hreadNone : kcReadSlot c s = none := by
    cases h : kcReadSlot c s with
    | none => rfl
    | some e =>
        exfalso
        rw [h] at hrel
        simp at hrel
  unfold kcReadSlot at hreadNone
  rw [if_pos hslt] at hreadNone
  exact hreadNone

private theorem kcRead_blocked_iff (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) :
    (kcReadDisabled c = true ∨ keyCacheMaxLoad ≤ kcReadUsed c) ↔
      ((kcStateAt m codec c).disabled = true ∨
        keyCacheMaxLoad ≤ (kcStateAt m codec c).used) := by
  simp [kcStateAt, KeyCacheImage.toKeyCacheStateAt, kcDecode,
    kcReadDisabled, kcReadUsed]

theorem kcRememberKeyCell_inv (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (ptrWord : Nat) (hinv : KeyCacheCellInv c)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hlen : len ≤ keyCacheMaxKey) :
    KeyCacheCellInv (kcRememberKeyCell m codec c bytes len obj ptrWord) := by
  unfold kcRememberKeyCell
  by_cases hblocked : kcReadDisabled c = true ∨ keyCacheMaxLoad ≤ kcReadUsed c
  · rw [if_pos hblocked]
    exact hinv
  · rw [if_neg hblocked]
    have hnotBlockedState : ¬ ((kcStateAt m codec c).disabled = true ∨
        keyCacheMaxLoad ≤ (kcStateAt m codec c).used) := by
      intro h
      rw [← kcRead_blocked_iff m codec c] at h
      exact hblocked h
    have hused : (kcStateAt m codec c).used < keyCacheMaxLoad :=
      Nat.lt_of_not_ge (fun h => hnotBlockedState (Or.inr h))
    cases hfind : findEmptySlot? (kcStateAt m codec c).slots
        (keyHashSlot bytes len) with
    | none =>
        simpa using hinv
    | some s =>
        change KeyCacheCellInv (kcRememberKeyWrite c s ptrWord len obj)
        have hslotsLen : (kcStateAt m codec c).slots.length = keyCacheSlots := by
          unfold kcStateAt KeyCacheImage.toKeyCacheStateAt kcDecode
          simp
        have hstart : keyHashSlot bytes len <
            (kcStateAt m codec c).slots.length := by
          rw [hslotsLen]
          exact keyHashSlot_lt bytes len
        obtain ⟨hslt, hgetD⟩ :=
          kcFindEmptySlot_props hstart hslotsLen hfind
        have hslotNone :=
          kcDecodeSlot_none_of_stateSlot_none m codec c hslt hgetD
        exact kcRememberKeyWrite_inv m codec c s ptrWord len obj
          hinv he hlen hslt hslotNone hused

theorem kcRememberKey_existing_refines {S : Singletons} {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {codec : KeyEntryPtrCodec}
    {c : Cell} {kc : KeyCacheState} {bytes : List UInt8} {len : Nat}
    {obj : ObjId} {ptrWord : Nat}
    (hst : st.keyCache = some kc)
    (hstate : kc = kcStateAt m codec c)
    (hinv : KeyCacheCellInv c)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hlen : len ≤ keyCacheMaxKey)
    (hbytes : (kcRememberKeyEntry ptrWord len obj).toKeyEntryAt m codec =
      rememberKeyEntry bytes len obj) :
    let out := FusedRememberKeyDenotes A m st kcCacheSize bytes len obj
    let c' := if ¬ st.cacheEnabled ∨ keyCacheMaxKey < len then c
      else kcRememberKeyCell m codec c bytes len obj ptrWord
    out.2 = m ∧ KeyCacheCellInv c' ∧
      (st.cacheEnabled = true → len ≤ keyCacheMaxKey →
        ∃ kc', out.1.keyCache = some kc' ∧
          kc' = kcStateAt m codec c') := by
  dsimp only
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · simp only [hgate, if_true]
    refine ⟨trivial, hinv, ?_⟩
    intro hen hlenle
    rcases hgate with h | h
    · exact absurd hen h
    · omega
  · simp only [hgate, if_false]
    have hkcDen : FusedKeyCacheDenotes A m st kcCacheSize =
        some (kc, st, m) := by
      simp [FusedKeyCacheDenotes, hst]
    simp only [hkcDen]
    by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
    · rw [if_pos hblocked]
      have hblockedRead : kcReadDisabled c = true ∨
          keyCacheMaxLoad ≤ kcReadUsed c := by
        rw [kcRead_blocked_iff, ← hstate]
        exact hblocked
      rw [kcRememberKeyCell_blocked m codec c bytes len obj ptrWord hblockedRead]
      refine ⟨rfl, hinv, ?_⟩
      intro _ _
      exact ⟨kc, hst, hstate⟩
    · rw [if_neg hblocked]
      have hnotBlockedRead : ¬ (kcReadDisabled c = true ∨
          keyCacheMaxLoad ≤ kcReadUsed c) := by
        intro h
        rw [kcRead_blocked_iff] at h
        rw [← hstate] at h
        exact hblocked h
      have hused : kc.used < keyCacheMaxLoad :=
        Nat.lt_of_not_ge (fun h => hblocked (Or.inr h))
      cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
      | none =>
          dsimp only
          have hfindState : findEmptySlot? (kcStateAt m codec c).slots
              (keyHashSlot bytes len) = none := by
            rw [← hstate]; exact hfind
          have hcell := kcRememberKeyCell_no_slot m codec c bytes len obj
            ptrWord hnotBlockedRead hfindState
          rw [hcell]
          refine ⟨rfl, hinv, ?_⟩
          intro _ _
          exact ⟨kc, hst, hstate⟩
      | some s =>
          dsimp only
          have hfindState : findEmptySlot? (kcStateAt m codec c).slots
              (keyHashSlot bytes len) = some s := by
            rw [← hstate]; exact hfind
          have hslotsLen : kc.slots.length = keyCacheSlots := by
            rw [hstate]
            unfold kcStateAt KeyCacheImage.toKeyCacheStateAt kcDecode
            simp
          have hstart : keyHashSlot bytes len < kc.slots.length := by
            rw [hslotsLen]
            exact keyHashSlot_lt bytes len
          obtain ⟨hslt, hgetD⟩ :=
            kcFindEmptySlot_props hstart hslotsLen hfind
          have hgetDState : (kcStateAt m codec c).slots.getD s none = none := by
            rw [← hstate]; exact hgetD
          have hslotNone :=
            kcDecodeSlot_none_of_stateSlot_none m codec c hslt hgetDState
          have hcell := kcRememberKeyCell_spec m codec c bytes len obj
            ptrWord s he hbytes hfindState
            (by
              have hdisF : kc.disabled = false := by
                cases hd : kc.disabled with
                | false => rfl
                | true => exact absurd (Or.inl hd) hblocked
              rw [← hstate]; exact hdisF)
            (by rw [← hstate]; exact hused)
          have hcellInv := kcRememberKeyCell_inv m codec c bytes len obj
            ptrWord hinv he hlen
          have hfindState2 : findEmptySlot? (kcStateAt m codec c).slots
              (keyHashSlot bytes len) = some s := hfindState
          have hcellEq : kcRememberKeyCell m codec c bytes len obj ptrWord =
              kcRememberKeyWrite c s ptrWord len obj := by
            unfold kcRememberKeyCell
            rw [if_neg hnotBlockedRead, hfindState2]
          have hcellInv' : KeyCacheCellInv
              (kcRememberKeyWrite c s ptrWord len obj) := by
            simpa [hcellEq] using hcellInv
          rw [hcellEq]
          have hstateWrite := kcRememberKeyWrite_spec m codec c bytes len obj
            ptrWord s he hbytes hslt
            (by rw [← hstate]; exact hused)
          refine ⟨rfl, hcellInv', ?_⟩
          intro _ _
          refine ⟨keyCacheInsert kc s (rememberKeyEntry bytes len obj), ?_, ?_⟩
          · simp [fusedRememberInsertState, FusedSetKeyCache]
          · rw [hstateWrite, hstate]

/-! ## Layout-level allocation and `rememberKey` refinement -/

private theorem map_replicate_none (n : Nat) (f : KeyEntrySource → KeyEntry) :
    (List.replicate n (none : Option KeyEntrySource)).map (Option.map f) =
      List.replicate n (none : Option KeyEntry) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ih]

private theorem replicate_none_getD {α : Type} (n i : Nat) (hi : i < n) :
    (List.replicate n (none : Option α)).getD i none = none := by
  rw [List.getD_eq_getElem?_getD]
  have hget : (List.replicate n (none : Option α))[i]? = some none := by
    rw [List.getElem?_eq_getElem (by simp [hi])]
    simp
  rw [hget]
  rfl

theorem emptyKeyCacheImage_toKeyCacheStateAt_eq (m : Mem)
    (codec : KeyEntryPtrCodec) :
    (emptyKeyCacheImage keyCacheSourceLayout).toKeyCacheStateAt m codec =
      emptyKeyCacheState := by
  unfold KeyCacheImage.toKeyCacheStateAt emptyKeyCacheImage emptyKeyCacheState
  have hsl : keyCacheSourceLayout.slots.count = keyCacheSlots := rfl
  simp only [hsl]
  have hmap := map_replicate_none keyCacheSlots
    (fun e : KeyEntrySource => e.toKeyEntryAt m codec)
  simp only [hmap]

theorem kcStateAt_initEmpty (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) :
    kcStateAt m codec (kcInitEmpty c) = emptyKeyCacheState := by
  unfold kcStateAt
  rw [kcInitEmpty_decode]
  exact emptyKeyCacheImage_toKeyCacheStateAt_eq m codec

/-- The layout-level allocation of a `KeyCache` cell and its initialization:
the allocated cell is overwritten with the zeroed slots and default scalars,
and the resulting decoded state is the empty logical cache. -/
def kcInitCellAt (m : Mem) (p : Ptr) : Mem :=
  match m.cells p.prov.id with
  | some c => m.setCell p.prov.id (kcInitEmpty c)
  | none => m

theorem kcInitCellAt_eq {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    kcInitCellAt m p = m.setCell p.prov.id (kcInitEmpty c) := by
  unfold kcInitCellAt
  rw [hc]

theorem kcInitCellAt_WF {m : Mem} {p : Ptr} {c : Cell}
    (hwf : m.WF) (hc : m.cells p.prov.id = some c) :
    (kcInitCellAt m p).WF := by
  rw [kcInitCellAt_eq hc]
  exact Mem.setCell_wf hwf hc rfl

theorem kcInitCellAt_self {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    (kcInitCellAt m p).cells p.prov.id = some (kcInitEmpty c) := by
  rw [kcInitCellAt_eq hc]
  simp [Mem.setCell]

theorem kcInitCellAt_other {m : Mem} {p : Ptr} {c : Cell}
    (hc : m.cells p.prov.id = some c) {id : AllocId}
    (hne : id ≠ p.prov.id) :
    (kcInitCellAt m p).cells id = m.cells id := by
  rw [kcInitCellAt_eq hc]
  simp [Mem.setCell, hne]

theorem kcKeyCache_alloc_layout_spec {A : AllocOp} (hA : A.Admissible)
    {m m1 : Mem} {p : Ptr} {st : FusedBuilderState}
    {c : Cell} (codec : KeyEntryPtrCodec)
    (hwf : m.WF) (hst : st.keyCache = none)
    (hs : sliceAlloc A m kcCacheSize 1 = .ok (some p) 1 m1)
    (hc : m1.cells p.prov.id = some c) :
    let m2 := kcInitCellAt m1 p
    m2.WF ∧
      m2.cells p.prov.id = some (kcInitEmpty c) ∧
      (∀ id : AllocId, id ≠ p.prov.id → m2.cells id = m.cells id) ∧
      KeyCacheCellInv (kcInitEmpty c) ∧
      kcStateAt m2 codec (kcInitEmpty c) = emptyKeyCacheState ∧
      (kcInitEmpty c).extent = kcCacheSize ∧
      FusedKeyCacheDenotes A m st kcCacheSize =
        some (emptyKeyCacheState, FusedSetKeyCache st emptyKeyCacheState, m1) := by
  obtain ⟨hwf1, -, hspec⟩ := sliceAlloc_ok_spec hA hwf hs
  obtain ⟨_, _, _, _, hcellSpec, hotherSpec⟩ := hspec p rfl
  obtain ⟨c0, hc0, hgen0, hown0, hext0, hrefs0, hbors0⟩ := hcellSpec
  have hcEq : c = c0 := by
    rw [hc] at hc0
    exact Option.some.inj hc0
  have hextC : (kcInitEmpty c).extent = kcCacheSize := by
    change c.extent = kcCacheSize
    rw [hcEq]
    simpa using hext0
  have hm2wf : (kcInitCellAt m1 p).WF := kcInitCellAt_WF hwf1 hc
  have hself : (kcInitCellAt m1 p).cells p.prov.id =
      some (kcInitEmpty c) := kcInitCellAt_self hc
  have hother : ∀ id : AllocId, id ≠ p.prov.id →
      (kcInitCellAt m1 p).cells id = m.cells id := by
    intro id hne
    rw [kcInitCellAt_other hc hne]
    exact hotherSpec id hne
  have hinitInv : KeyCacheCellInv (kcInitEmpty c) :=
    kcInitEmpty_inv c hextC
  have hstateInit : kcStateAt (kcInitCellAt m1 p) codec (kcInitEmpty c) =
      emptyKeyCacheState := by
    apply kcStateAt_initEmpty
  have hden : FusedKeyCacheDenotes A m st kcCacheSize =
      some (emptyKeyCacheState, FusedSetKeyCache st emptyKeyCacheState, m1) := by
    simp [FusedKeyCacheDenotes, hst, hs]
  dsimp only
  refine ⟨hm2wf, hself, hother, hinitInv, hstateInit, hextC, hden⟩

private theorem findEmptySlot_emptyKeyCacheState (start : Nat)
    (hstart : start < keyCacheSlots) :
    findEmptySlot? emptyKeyCacheState.slots start = some start := by
  let slots : List (Option KeyEntry) := List.replicate keyCacheSlots none
  let rot := slots.drop start ++ slots.take start
  have hlenSlots : slots.length = keyCacheSlots := by
    simp only [slots, List.length_replicate]
  have hstartLen : start < slots.length := by
    rw [hlenSlots]; exact hstart
  have hleft : 0 < (slots.drop start).length := by
    rw [List.length_drop, hlenSlots]
    omega
  have hrotLen : rot.length = keyCacheSlots := by
    dsimp only [rot]
    rw [List.length_append, List.length_drop, List.length_take, hlenSlots]
    have hmin : min start keyCacheSlots = start :=
      Nat.min_eq_left (Nat.le_of_lt hstart)
    rw [hmin]
    omega
  have hzero : rot[0]? = some none := by
    simp only [rot]
    rw [List.getElem?_append_left hleft, List.getElem?_drop, Nat.add_zero]
    rw [List.getElem?_eq_getElem hstartLen]
    have hslot : slots[start] = none := by
      simp only [slots, List.getElem_replicate]
    rw [hslot]
  have hfirst : firstEmpty? rot = some 0 := by
    cases hrot : rot with
    | nil =>
        have hlen : rot.length = 0 := by simp [hrot]
        omega
    | cons x xs =>
        have hx : x = none := by
          have hg := hzero
          rw [hrot] at hg
          simpa using hg
        rw [hx]
        rfl
  have hEq : findEmptySlot? emptyKeyCacheState.slots start =
      match firstEmpty? rot with
      | none => none
      | some i => some ((start + i) % keyCacheSlots) := by
    unfold findEmptySlot?
    rfl
  rw [hEq, hfirst]
  exact congrArg some (by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hstart])

theorem kcRememberKey_alloc_refines {S : Singletons} {A : AllocOp}
    {m m1 : Mem} {p : Ptr} {st : FusedBuilderState} {c : Cell}
    {codec : KeyEntryPtrCodec} {bytes : List UInt8} {len : Nat}
    {obj : ObjId} {ptrWord : Nat}
    (hA : A.Admissible) (hwf : m.WF)
    (hstNone : st.keyCache = none)
    (hs : sliceAlloc A m kcCacheSize 1 = .ok (some p) 1 m1)
    (hc : m1.cells p.prov.id = some c)
    (henabled : st.cacheEnabled = true) (hlen : len ≤ keyCacheMaxKey)
    (he : KeyCacheEntryInRange (kcRememberKeyEntry ptrWord len obj))
    (hbytes : (kcRememberKeyEntry ptrWord len obj).toKeyEntryAt
        (kcInitCellAt m1 p) codec = rememberKeyEntry bytes len obj) :
    let m2 := kcInitCellAt m1 p
    let c0 := kcInitEmpty c
    let s := keyHashSlot bytes len
    let c' := kcRememberKeyWrite c0 s ptrWord len obj
    let out := FusedRememberKeyDenotes A m st kcCacheSize bytes len obj
    out = (fusedRememberInsertState (FusedSetKeyCache st emptyKeyCacheState)
        (keyCacheInsert emptyKeyCacheState s
          (rememberKeyEntry bytes len obj)) obj, m1) ∧
      KeyCacheCellInv c' ∧
      kcStateAt m2 codec c' =
        keyCacheInsert emptyKeyCacheState s
          (rememberKeyEntry bytes len obj) := by
  dsimp only
  have hgateFalse : ¬ (¬ st.cacheEnabled ∨ keyCacheMaxKey < len) := by
    intro h
    rcases h with h | h
    · exact h henabled
    · omega
  have hslt : keyHashSlot bytes len < keyCacheSlots := keyHashSlot_lt bytes len
  have hfindEmpty : findEmptySlot? emptyKeyCacheState.slots
      (keyHashSlot bytes len) = some (keyHashSlot bytes len) :=
    findEmptySlot_emptyKeyCacheState _ hslt
  have hout : FusedRememberKeyDenotes A m st kcCacheSize bytes len obj =
      (fusedRememberInsertState (FusedSetKeyCache st emptyKeyCacheState)
        (keyCacheInsert emptyKeyCacheState (keyHashSlot bytes len)
          (rememberKeyEntry bytes len obj)) obj, m1) := by
    unfold FusedRememberKeyDenotes
    rw [if_neg hgateFalse]
    have hden : FusedKeyCacheDenotes A m st kcCacheSize =
        some (emptyKeyCacheState, FusedSetKeyCache st emptyKeyCacheState, m1) := by
      simp [FusedKeyCacheDenotes, hstNone, hs]
    rw [hden]
    dsimp only
    have hblockFalse : ¬ (emptyKeyCacheState.disabled = true ∨
        keyCacheMaxLoad ≤ emptyKeyCacheState.used) := by
      simp [emptyKeyCacheState, keyCacheMaxLoad]
    rw [if_neg hblockFalse, hfindEmpty]
  have hinit := kcKeyCache_alloc_layout_spec (A := A) hA codec hwf hstNone hs hc
  dsimp only at hinit
  have hstateInit : kcStateAt (kcInitCellAt m1 p) codec (kcInitEmpty c) =
      emptyKeyCacheState := hinit.2.2.2.2.1
  have hinitInv : KeyCacheCellInv (kcInitEmpty c) := hinit.2.2.2.1
  have hslt' : keyHashSlot bytes len < keyCacheSlots := hslt
  have hslotNone : kcDecodeSlot (kcInitEmpty c) (keyHashSlot bytes len) = none := by
    apply kcDecodeSlot_none_of_stateSlot_none (kcInitCellAt m1 p) codec (kcInitEmpty c)
    · exact hslt'
    · rw [hstateInit]
      exact replicate_none_getD keyCacheSlots (keyHashSlot bytes len) hslt
  have hused : (kcStateAt (kcInitCellAt m1 p) codec (kcInitEmpty c)).used <
      keyCacheMaxLoad := by
    rw [hstateInit]
    simp [emptyKeyCacheState, keyCacheMaxLoad]
  have hcellInv := kcRememberKeyWrite_inv (kcInitCellAt m1 p) codec
    (kcInitEmpty c) (keyHashSlot bytes len) ptrWord len obj
    hinitInv he hlen hslt' hslotNone hused
  have hstateWrite := kcRememberKeyWrite_spec (kcInitCellAt m1 p) codec
    (kcInitEmpty c) bytes len obj ptrWord (keyHashSlot bytes len)
    he hbytes hslt' hused
  refine ⟨hout, hcellInv, ?_⟩
  rw [hstateWrite, hstateInit]

/-! ## Layout-level deinit bridge -/

theorem keyCache_deinitIds_eq {st : FusedDomState} {m : Mem}
    {codec : KeyEntryPtrCodec} {c : Cell}
    (hkc : st.base.keyCache = some (kcStateAt m codec c)) :
    st.deinitIds =
      st.base.refs.stackIds ++ st.base.refs.root.toList ++ (kcDecode c).ids := by
  unfold FusedDomState.deinitIds FusedDomState.trackedIds
  rw [hkc]
  unfold kcStateAt
  dsimp only
  rw [KeyCacheImage.toKeyCacheStateAt_ids m codec (kcDecode c)]

theorem keyCache_deinit_slot_order_release (m : Mem)
    (codec : KeyEntryPtrCodec) (c : Cell) :
    ((kcDecode c).toKeyCacheStateAt m codec).ids = (kcDecode c).ids :=
  KeyCacheImage.toKeyCacheStateAt_ids m codec (kcDecode c)

/-- The layout-level `Fused.deinit` bridge: the key-cache release list is the
slot-order decoded list, the cache cell is freed, and every other managed cell
is preserved.  The theorem is conditional on the existing release-word
contract for the tracked objects, exactly as `Fused_deinit_contract` is. -/
theorem keyCache_deinit_layout_refines {S : Singletons} {m : Mem}
    {st : FusedDomState} {codec : KeyEntryPtrCodec} {c : Cell} {p : Ptr}
    (hinv : FusedDomInv S m st)
    (hkc : st.base.keyCache = some (kcStateAt m codec c))
    (hcp : st.cachePtr = some p)
    (hcell : m.cells p.prov.id = some c)
    (hrel : ∀ o ∈ st.deinitIds, o ∉ st.base.refs.inv.errRefs)
    (hword : ∀ o ∈ st.deinitIds, ∀ c : HeapObject,
      st.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c) :
    let out := FusedDeinitDenotes m st
    out.2.WF ∧
      st.deinitIds =
        st.base.refs.stackIds ++ st.base.refs.root.toList ++ (kcDecode c).ids ∧
      out.1.base.refs.inv = releaseOneAll st.base.refs.inv st.deinitIds ∧
      (∀ o, out.1.base.refs.inv.owned.occurs o =
        st.base.refs.inv.owned.occurs o - st.deinitIds.occurs o) ∧
      out.2.cells p.prov.id = none ∧
      (∀ id : AllocId, id ≠ p.prov.id →
        (∀ sp : Ptr, st.base.onHeap = true → st.stackPtr = some sp →
          id ≠ sp.prov.id) →
        (∀ q : Ptr, st.base.scratch.ptr = some q → id ≠ q.prov.id) →
        out.2.cells id = m.cells id) := by
  have hcontract := Fused_deinit_contract (S := S) hinv hrel hword
  dsimp only at hcontract
  obtain ⟨hwf', hrelease, -, hocc, -, -, -, -, -, -, -, -, -, -, -, -,
    hkillStack, hkillCache, hkillScratch, hpreserve, -, -⟩ := hcontract
  have hids := keyCache_deinitIds_eq hkc
  have hkcNe : st.base.keyCache ≠ none := by rw [hkc]; simp
  have hkill : (FusedDeinitDenotes m st).2.cells p.prov.id = none :=
    hkillCache p hkcNe hcp
  have hpres : ∀ id : AllocId, id ≠ p.prov.id →
      (∀ sp : Ptr, st.base.onHeap = true → st.stackPtr = some sp →
        id ≠ sp.prov.id) →
      (∀ q : Ptr, st.base.scratch.ptr = some q → id ≠ q.prov.id) →
      (FusedDeinitDenotes m st).2.cells id = m.cells id := by
    intro id hne hstack hscratch
    apply hpreserve id (fun sp hon hsp => hstack sp hon hsp)
    · intro sp' hk hcp'
      have hpEq : sp' = p := by
        have hh : some p = some sp' := by
          rw [← hcp, ← hcp']
        exact (Option.some.inj hh).symm
      subst sp'
      exact hne
    · exact hscratch
  refine ⟨hwf', hids, hrelease, hocc, hkill, hpres⟩

theorem keyCache_deinit_doc_preserved {S : Singletons} {m : Mem}
    {st : FusedDomState} {codec : KeyEntryPtrCodec} {c : Cell} {p : Ptr}
    (hinv : FusedDomInv S m st)
    (hkc : st.base.keyCache = some (kcStateAt m codec c))
    (hcp : st.cachePtr = some p)
    (hcell : m.cells p.prov.id = some c)
    (hrel : ∀ o ∈ st.deinitIds, o ∉ st.base.refs.inv.errRefs)
    (hword : ∀ o ∈ st.deinitIds, ∀ c : HeapObject,
      st.base.refs.inv.heap.lookup o = some c →
        ∃ w : RefcountWord, ReleaseWordMatches w c)
    {id : AllocId} (hidCache : id ≠ p.prov.id)
    (hidStack : ∀ sp : Ptr, st.stackPtr = some sp → id ≠ sp.prov.id)
    (hidScratch : ∀ q : Ptr, st.base.scratch.ptr = some q → id ≠ q.prov.id) :
    (FusedDeinitDenotes m st).2.cells id = m.cells id := by
  have hres := keyCache_deinit_layout_refines (S := S) (m := m) (st := st)
    (codec := codec) (c := c) (p := p) hinv hkc hcp hcell hrel hword
  exact hres.2.2.2.2.2 id hidCache
    (fun sp _ hsp => hidStack sp hsp)
    hidScratch

/-! ## Concrete non-vacuous M1 witnesses -/

def kcWitnessDocCell : Cell :=
  { gen := 0, extent := 64,
    bytes := fun i => if i = 0 then 0x61 else if i = 1 then 0x62 else 0,
    init := fun _ => true, refs := 0, borrows := 0, owner := .cpython }

def kcWitnessCell0 : Cell := kcInitEmpty (Cell.fresh 0 kcCacheSize .zig)

def kcWitnessPtr0 : Ptr := ⟨⟨0, 0⟩, 0, 1, false, false⟩

def kcWitnessDocBase : Ptr := ⟨⟨1, 0⟩, 0, 1, true, false⟩

def kcWitnessMem : Mem :=
  { cells := fun id =>
      if id = 0 then some kcWitnessCell0
      else if id = 1 then some kcWitnessDocCell
      else none
    gens := fun _ => 0, nextId := 2, freeList := [] }

def kcWitnessCodec : KeyEntryPtrCodec :=
  docRelativeCodec kcWitnessDocBase 64 (by decide)

theorem kcWitnessMem_WF : kcWitnessMem.WF := by
  refine ⟨by simp [kcWitnessMem], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [kcWitnessMem] at hj
  · intro j c hc
    simp only [kcWitnessMem] at hc ⊢
    by_cases h0 : j = 0
    · subst j
      simp only [if_true] at hc ⊢
      rw [Option.some.injEq] at hc
      subst hc
      rfl
    · by_cases h1 : j = 1
      · subst j
        simp only [h0, if_false, if_true] at hc ⊢
        rw [Option.some.injEq] at hc
        subst hc
        rfl
      · simp [h0, h1] at hc
  · intro j hj
    simp [kcWitnessMem] at hj
  · intro j hc
    change j < 2
    by_cases h0 : j = 0
    · rw [h0]; decide
    · by_cases h1 : j = 1
      · rw [h1]; decide
      · exfalso
        apply hc
        simp [kcWitnessMem, h0, h1]
  · intro j hj
    change 2 ≤ j at hj
    simp only [kcWitnessMem]
    by_cases h0 : j = 0
    · omega
    · by_cases h1 : j = 1
      · omega
      · simp [h0, h1]

private theorem kcWitnessEntry_toKeyEntryAt :
    (kcRememberKeyEntry 0 2 5).toKeyEntryAt kcWitnessMem kcWitnessCodec =
      rememberKeyEntry [0x61, 0x62] 2 5 := by
  unfold KeyEntrySource.toKeyEntryAt KeyEntrySource.docBytes rememberKeyEntry
    kcRememberKeyEntry
  dsimp only
  have hptr : kcWitnessCodec.ptrOf 0 = some kcWitnessDocBase := by
    simp [kcWitnessCodec, docRelativeCodec, docPtrOf, kcWitnessDocBase]
  rw [hptr]
  dsimp only
  have hbytes : (List.range 2).map (fun i =>
      memByte kcWitnessMem kcWitnessDocBase
        (kcWitnessDocBase.offset + i * kcWitnessDocBase.width)) = [0x61, 0x62] := by
    decide
  rw [hbytes]
  rfl

private theorem kcFindKeyAux_empty (m : Mem) (codec : KeyEntryPtrCodec)
    (c : Cell) (bytes : List UInt8) (len slot fuel : Nat)
    (hnone : kcReadSlot c slot = none)
    (hused : kcReadUsed c < keyCacheMaxLoad) :
    kcFindKeyAux m codec c bytes len slot fuel = (none, c) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      unfold kcFindKeyAux
      rw [hnone]
      simp [Nat.not_le.mpr hused]

private theorem rememberKeyEntry_matchesB (bytes : List UInt8) (len : Nat)
    (obj : ObjId) :
    (rememberKeyEntry bytes len obj).matchesB bytes len = true := by
  unfold KeyEntry.matchesB rememberKeyEntry
  simp [List.take_take]

private theorem keyCacheLookupAux_insert_hit (kc : KeyCacheState) (s : Nat)
    (hslotsLen : kc.slots.length = keyCacheSlots) (hslt : s < keyCacheSlots)
    (bytes : List UInt8) (len : Nat) (obj : ObjId) (fuel : Nat) :
    (keyCacheLookupAux bytes len
      (keyCacheInsert kc s (rememberKeyEntry bytes len obj)) s (fuel + 1)).1 =
      some obj := by
  have hget : cacheSlot (slotUpdate kc.slots s
      (some (rememberKeyEntry bytes len obj))) s =
      some (rememberKeyEntry bytes len obj) := by
    rw [cacheSlot_eq_getD]
    exact slotUpdate_getD_self (slots := kc.slots) (idx := s)
      (v := some (rememberKeyEntry bytes len obj))
      (by rw [hslotsLen]; exact hslt)
  unfold keyCacheLookupAux keyCacheInsert
  rw [hget]
  simp [KeyEntry.matchesB, rememberKeyEntry, List.take_take]

theorem witness_keyCache_initialized :
    kcWitnessMem.WF ∧
      kcWitnessCell0.extent = kcCacheSize ∧
      KeyCacheCellInv kcWitnessCell0 ∧
      kcStateAt kcWitnessMem kcWitnessCodec kcWitnessCell0 = emptyKeyCacheState ∧
      (kcFindKeyCell kcWitnessMem kcWitnessCodec kcWitnessCell0
        [0x61, 0x62] 2).1 = none := by
  have hwf := kcWitnessMem_WF
  have hext : kcWitnessCell0.extent = kcCacheSize := by
    simp [kcWitnessCell0, kcInitEmpty, kcZeroSlots, Cell.fresh,
      Cell.writeBytes_extent]
  have hinv := kcInitEmpty_inv (Cell.fresh 0 kcCacheSize .zig) rfl
  have hstate := kcStateAt_initEmpty kcWitnessMem kcWitnessCodec
    (Cell.fresh 0 kcCacheSize .zig)
  refine ⟨hwf, hext, ?_, ?_, ?_⟩
  · simpa [kcWitnessCell0] using hinv
  · simpa [kcWitnessCell0] using hstate
  · have hdis : kcReadDisabled kcWitnessCell0 = false := by
      unfold kcWitnessCell0
      change (kcDecode (kcInitEmpty (Cell.fresh 0 kcCacheSize .zig))).disabled = false
      rw [kcInitEmpty_disabled]
    have hused0 : kcReadUsed kcWitnessCell0 = 0 := by
      unfold kcWitnessCell0
      change (kcDecode (kcInitEmpty (Cell.fresh 0 kcCacheSize .zig))).used = 0
      rw [kcInitEmpty_used]
    have husedLt : kcReadUsed kcWitnessCell0 < keyCacheMaxLoad := by
      rw [hused0]
      decide
    have hslotNone : kcReadSlot kcWitnessCell0
        (keyHashSlot [0x61, 0x62] 2) = none := by
      unfold kcReadSlot
      rw [if_pos (keyHashSlot_lt [0x61, 0x62] 2)]
      unfold kcWitnessCell0
      unfold kcDecodeSlot
      have htag : kcTagByte (kcInitEmpty (Cell.fresh 0 kcCacheSize .zig))
          (keyHashSlot [0x61, 0x62] 2) = 0 := by
        apply kcInitEmpty_tag
        exact keyHashSlot_lt [0x61, 0x62] 2
      rw [htag]
      simp
    unfold kcFindKeyCell
    simp only [hdis, Bool.false_eq_true, if_false]
    rw [kcFindKeyAux_empty kcWitnessMem kcWitnessCodec kcWitnessCell0
      [0x61, 0x62] 2 (keyHashSlot [0x61, 0x62] 2) keyCacheSlots
      hslotNone husedLt]

theorem witness_keyCache_remember_and_find :
    let s := keyHashSlot [0x61, 0x62] 2
    let c' := kcRememberKeyCell kcWitnessMem kcWitnessCodec kcWitnessCell0
      [0x61, 0x62] 2 5 0
    c' = kcRememberKeyWrite kcWitnessCell0 s 0 2 5 ∧
      KeyCacheCellInv c' ∧
      kcStateAt kcWitnessMem kcWitnessCodec c' =
        keyCacheInsert emptyKeyCacheState s
          (rememberKeyEntry [0x61, 0x62] 2 5) ∧
      (kcFindKeyCell kcWitnessMem kcWitnessCodec c' [0x61, 0x62] 2).1 = some 5 := by
  dsimp only
  let s := keyHashSlot [0x61, 0x62] 2
  let entry := kcRememberKeyEntry 0 2 5
  have hwf := kcWitnessMem_WF
  have hscell : kcWitnessMem.cells 0 = some kcWitnessCell0 := rfl
  have hcell : kcWitnessMem.cells kcWitnessPtr0.prov.id = some kcWitnessCell0 := rfl
  have hinv : KeyCacheCellInv kcWitnessCell0 := by
    have hext : kcWitnessCell0.extent = kcCacheSize := by
      simp [kcWitnessCell0, kcInitEmpty, kcZeroSlots, Cell.fresh,
        Cell.writeBytes_extent]
    simpa [kcWitnessCell0] using
      (kcInitEmpty_inv (Cell.fresh 0 kcCacheSize .zig) rfl)
  have hstate0 : kcStateAt kcWitnessMem kcWitnessCodec kcWitnessCell0 =
      emptyKeyCacheState := by
    simpa [kcWitnessCell0] using
      (kcStateAt_initEmpty kcWitnessMem kcWitnessCodec
        (Cell.fresh 0 kcCacheSize .zig))
  have hfindState : findEmptySlot? (kcStateAt kcWitnessMem kcWitnessCodec
      kcWitnessCell0).slots (keyHashSlot [0x61, 0x62] 2) = some s := by
    rw [hstate0]
    exact findEmptySlot_emptyKeyCacheState s (keyHashSlot_lt [0x61, 0x62] 2)
  have hblocked : ¬ (kcReadDisabled kcWitnessCell0 = true ∨
      keyCacheMaxLoad ≤ kcReadUsed kcWitnessCell0) := by
    have hdis : kcReadDisabled kcWitnessCell0 = false := by
      unfold kcWitnessCell0
      change (kcDecode (kcInitEmpty (Cell.fresh 0 kcCacheSize .zig))).disabled = false
      rw [kcInitEmpty_disabled]
    have hused0 : kcReadUsed kcWitnessCell0 = 0 := by
      unfold kcWitnessCell0
      change (kcDecode (kcInitEmpty (Cell.fresh 0 kcCacheSize .zig))).used = 0
      rw [kcInitEmpty_used]
    rw [hdis, hused0]
    decide
  have he : KeyCacheEntryInRange entry := by
    simp [entry, kcRememberKeyEntry, KeyCacheEntryInRange]
  have hlen : (2 : Nat) ≤ keyCacheMaxKey := by decide
  have hcellEq : kcRememberKeyCell kcWitnessMem kcWitnessCodec kcWitnessCell0
      [0x61, 0x62] 2 5 0 = kcRememberKeyWrite kcWitnessCell0 s 0 2 5 := by
    unfold kcRememberKeyCell
    rw [if_neg hblocked, hfindState]
  have hused : (kcStateAt kcWitnessMem kcWitnessCodec kcWitnessCell0).used <
      keyCacheMaxLoad := by
    rw [hstate0]
    simp [emptyKeyCacheState, keyCacheMaxLoad]
  have hdisState : (kcStateAt kcWitnessMem kcWitnessCodec kcWitnessCell0).disabled =
      false := by
    rw [hstate0]
    simp [emptyKeyCacheState]
  have hstateWrite := kcRememberKeyWrite_spec kcWitnessMem kcWitnessCodec
    kcWitnessCell0 [0x61, 0x62] 2 5 0 s
    (by simpa [entry] using he)
    (by simpa [entry] using kcWitnessEntry_toKeyEntryAt)
    (by simpa [s] using keyHashSlot_lt [0x61, 0x62] 2)
    hused
  have hcellInv := kcRememberKeyCell_inv kcWitnessMem kcWitnessCodec
    kcWitnessCell0 [0x61, 0x62] 2 5 0 hinv
    (by simpa [entry] using he) hlen
  have hstateC' : kcStateAt kcWitnessMem kcWitnessCodec
      (kcRememberKeyWrite kcWitnessCell0 s 0 2 5) =
      keyCacheInsert emptyKeyCacheState s
        (rememberKeyEntry [0x61, 0x62] 2 5) := by
    have hw := hstateWrite
    rw [hstate0] at hw
    exact hw
  refine ⟨hcellEq, hcellInv, ?_, ?_⟩
  · rw [hcellEq]; exact hstateC'
  · have hstateEq := hstateC'
    rw [← hcellEq] at hstateEq
    have hvalid : KeyCacheImageValid
        (kcDecode (kcRememberKeyCell kcWitnessMem kcWitnessCodec kcWitnessCell0
          [0x61, 0x62] 2 5 0)) := hcellInv.2.1
    have hdis : (kcStateAt kcWitnessMem kcWitnessCodec
        (kcRememberKeyCell kcWitnessMem kcWitnessCodec kcWitnessCell0
          [0x61, 0x62] 2 5 0)).disabled = false := by
      rw [hstateEq]
      simp [keyCacheInsert, emptyKeyCacheState]
    have hspec := kcFindKeyCell_spec_enabled kcWitnessMem kcWitnessCodec
      (kcRememberKeyCell kcWitnessMem kcWitnessCodec kcWitnessCell0
        [0x61, 0x62] 2 5 0) [0x61, 0x62] 2 hvalid hdis
    rw [hspec.1]
    rw [hstateEq]
    have hslotsLen : (keyCacheInsert emptyKeyCacheState s
        (rememberKeyEntry [0x61, 0x62] 2 5)).slots.length = keyCacheSlots := by
      unfold keyCacheInsert emptyKeyCacheState
      rw [slotUpdate_length]
      exact List.length_replicate
    have hfuel : keyCacheSlots = (keyCacheSlots - 1) + 1 := by decide
    change (keyCacheLookupAux [0x61, 0x62] 2
      (keyCacheInsert emptyKeyCacheState s
        (rememberKeyEntry [0x61, 0x62] 2 5))
      s keyCacheSlots).1 = some 5
    rw [hfuel]
    exact keyCacheLookupAux_insert_hit emptyKeyCacheState s hslotsLen
      (keyHashSlot_lt [0x61, 0x62] 2) [0x61, 0x62] 2 5 (keyCacheSlots - 1)

theorem witness_keyCache_free :
    let m' := rawFree kcWitnessMem kcWitnessPtr0
    m'.WF ∧
      m'.cells kcWitnessPtr0.prov.id = none ∧
      m'.cells kcWitnessDocBase.prov.id = some kcWitnessDocCell := by
  have hc : kcWitnessMem.cells kcWitnessPtr0.prov.id = some kcWitnessCell0 := rfl
  have hgen : kcWitnessCell0.gen = kcWitnessPtr0.prov.gen := rfl
  have hown : kcWitnessCell0.owner = .zig := rfl
  have hrefs : kcWitnessCell0.refs = 0 := rfl
  have hbor : kcWitnessCell0.borrows = 0 := rfl
  have hoff : kcWitnessPtr0.offset = 0 := rfl
  have hborp : kcWitnessPtr0.borrowed = false := rfl
  have hfree := rawFree_of_cell hc hgen hown hrefs hbor hoff hborp
  have hwf : (rawFree kcWitnessMem kcWitnessPtr0).WF := by
    rw [hfree.2]
    exact Mem.free_wf kcWitnessMem_WF hfree.1
  have hkill : (rawFree kcWitnessMem kcWitnessPtr0).cells
      kcWitnessPtr0.prov.id = none := by
    rw [hfree.2]
    exact Mem.free_kills hfree.1
  have hpres : (rawFree kcWitnessMem kcWitnessPtr0).cells
      kcWitnessDocBase.prov.id = some kcWitnessDocCell := by
    rw [hfree.2]
    simp [Mem.eraseCell, kcWitnessMem, kcWitnessPtr0, kcWitnessDocBase]
  exact ⟨hwf, hkill, hpres⟩

/-! ## Axiom census -/

#print axioms keyCacheClosure_source_pins
#print axioms emptyKeyCacheImage_valid
#print axioms kcInitEmpty_inv
#print axioms kcFindKeyCell_inv
#print axioms keyCache_findKey_closed_contract
#print axioms kcRememberKeyCell_inv
#print axioms kcRememberKey_existing_refines
#print axioms emptyKeyCacheImage_toKeyCacheStateAt_eq
#print axioms kcInitCellAt_WF
#print axioms kcKeyCache_alloc_layout_spec
#print axioms kcRememberKey_alloc_refines
#print axioms keyCache_deinitIds_eq
#print axioms keyCache_deinit_slot_order_release
#print axioms keyCache_deinit_layout_refines
#print axioms keyCache_deinit_doc_preserved
#print axioms kcWitnessMem_WF
#print axioms witness_keyCache_initialized
#print axioms witness_keyCache_remember_and_find
#print axioms witness_keyCache_free

end Zjson.MemoryBridge
