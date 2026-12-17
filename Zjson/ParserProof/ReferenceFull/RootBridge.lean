/-
# The root dispatch link and the root glue

`CoveredPre` fixes the producer entry array, the reference bounds and the
`UInt8.ofNat` losslessness bound.  At the root the machine's staged dispatch
(`parseValueAtFull`) reads entry `0` and dispatches the value frame at entry
`1`; the reference (`parseBytes`) skips whitespace from `0` and parses one
value.  This module proves that the two root runs are the same run: the
dispatch guard is always satisfied on the covered domain (section A), the `ok`
cursor is at most the logical length (section B), a byte-order-marked carrier
has no reference parse (section C), the forward unfolding of `parseBytes`'s
five ordered checks for the `ok`, invalid and limit outcomes (section D), the
reverse direction for acceptance only (a reference acceptance is a model
acceptance, section E), and the root correspondence those support
(section F).  Reverse rejection classes are not proved here.
-/
import Zjson.ParserProof.ReferenceFull.Simulation
import Zjson.ParserProof.Reference.Bytes
import Zjson.ParserProof.Stage1.Filter

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## A. The root dispatch link -/

/-- The value-frame input at the root: dispatch byte at entry 0, one entry consumed. -/
def rootValueInput (i : EntryInput) : ValueInput :=
  { base := i.base, p := ModelFull.epAt i.base 0, depth := 0,
    k := 1, ip := ModelFull.epAt i.base 1 }

/-- The root entry is the whitespace skip from `0` in the reference view. -/
theorem epAt_root {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    ModelFull.epAt i.base 0 = skipFrom (refBytes i s) 0 := by
  have hspec := h.2.2.2.2.2.1
  have hlen := coveredPre_docLen h
  have hzero := Stage1.spec_zero s.doc i.base.n i.base.ep hlen hspec
  have hk : 0 < i.base.ep.length := by have := coveredPre_epLen h; omega
  have hget : ModelFull.epAt i.base 0 = i.base.ep.getD 0 0 := by
    unfold ModelFull.epAt
    rw [if_pos hk]
  rw [hget, hzero, refBytes_eq_literal]

/-- The root's next entry is at most the logical length (the guard's second conjunct). -/
theorem epAt_root_one_le {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    ModelFull.epAt i.base 1 ≤ i.base.n :=
  epAt_le_n h.2.2.2.2.2.1 1

/-- The root dispatch position is outside a string. -/
theorem alignCarry_root {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base 0)).inside = false := by
  rw [epAt_root h, refBytes_eq_literal, Stage1.skipFrom_literal_eq]
  have hlen : (docU8 s.doc i.base.n).length = i.base.n := by
    unfold docU8
    rw [List.length_map, List.length_take, Nat.min_eq_left (coveredPre_docLen h)]
  have hspaces : ∀ k, 0 ≤ k → k < skipFromL (docU8 s.doc i.base.n) 0 →
      IsSpaceB (alignByte (docU8 s.doc i.base.n) k) = true := by
    intro k _ hk
    have hle := Stage1.skipFromL_le (bs := docU8 s.doc i.base.n) (i := 0) (by omega)
    have hklt : k < (docU8 s.doc i.base.n).length := by omega
    rw [Stage1.alignByte_of_lt hklt]
    exact Stage1.skipFromL_spaces (bs := docU8 s.doc i.base.n) (i := 0) (k := k)
      (Nat.zero_le k) hk
  rw [Stage1.alignCarry_initial_of_spaces (bs := docU8 s.doc i.base.n) (i := 0)
    (j := skipFromL (docU8 s.doc i.base.n) 0) (Stage1.skipFromL_ge _ 0) rfl hspaces]

/-- The root staged dispatch is the value frame at the machine fuel. -/
theorem parseValueAtFull_root_eq {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    parseValueAtFull { base := i.base, depth := 0, k := 0 } s =
      valueAtFull (machineFuel i.base) (rootValueInput i) s := by
  have hspec := h.2.2.2.2.2.1
  have heplen := coveredPre_epLen h
  have hget (k : Nat) (hk : k < i.base.ep.length) :
      ModelFull.epAt i.base k = i.base.ep.getD k 0 := by
    unfold ModelFull.epAt
    rw [if_pos hk]
  have h1 : 0 + 1 < i.base.ep.length := by omega
  have h2 : ModelFull.epAt i.base (0 + 1) ≤ i.base.n := epAt_root_one_le h
  have h3 : ModelFull.epAt i.base 0 < ModelFull.epAt i.base (0 + 1) ∨
      i.base.n ≤ ModelFull.epAt i.base 0 := by
    have hlink : Stage1.StagingLink i.base.n i.base.ep 0 := by
      have hlink0 := Stage1.entryArray_stagingLink s.doc i.base.n 0
        (by rw [← hspec]; exact h1)
      rwa [← hspec] at hlink0
    unfold Stage1.StagingLink at hlink
    rcases hlink with ⟨-, -, hdisj⟩
    have hk0 : 0 < i.base.ep.length := by omega
    rcases hdisj with hlt | hge
    · left
      rw [hget 0 hk0, hget 1 h1]
      exact hlt
    · right
      rw [hget 0 hk0]
      exact hge
  unfold parseValueAtFull
  rw [if_pos ⟨h1, h2, h3⟩]
  rfl

/-- The root walk as `rootCheck` over that value frame. -/
theorem walkFull_root_eq {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    walkFull i s = rootCheck i s (valueAtFull (machineFuel i.base) (rootValueInput i) s) := by
  unfold walkFull
  rw [parseValueAtFull_root_eq h]

/-- The root value frame agrees through the settled simulation interface. -/
theorem valueAt_root_sim {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s) :
    ValueAgrees i s (machineFuel i.base) (rootValueInput i) Limits.default.maxDepth :=
  valueAt_sim (machineFuel i.base) i s (rootValueInput i) Limits.default.maxDepth
    (simInv_of_coveredPre h) hbody rfl
    (machineFuel_ge_valueFuelAt i.base 0)
    (Nat.zero_le _)
    rfl
    (Nat.le_refl 1)
    rfl rfl
    (alignCarry_root h)
    (by rw [h.1.2.2.1]; exact Nat.one_pos)

/-! ## B. The capacity cursor bound -/

/-- A tape push never touches the read surface, so it preserves the document. -/
theorem pushWord_doc (s : PhaseState) (w : Nat) : (pushWord s w).1.doc = s.doc := by
  by_cases h : s.count < s.capacity
  · have hg : (pushWord s w).2 = true := by simp [pushWord, h]
    rw [(pushWord_spec s w).2.1 hg]
  · have hg : (pushWord s w).2 = false := by simp [pushWord, h]
    rw [(pushWord_spec s w).2.2 hg]

/-- A successful value frame preserves the document. -/
theorem valueAt_doc_of_ok {f : Nat} {i : ValueInput} {s : PhaseState}
    (hok : (valueAtFull f i s).res = .ok) :
    (valueAtFull f i s).state.doc = s.doc :=
  (Shape.step_of_ok (valueAt_shape f i s) hok).frame.1

/-- A successful string body preserves the document. -/
theorem stringCore_doc_of_ok {base : PhaseInput} {p close k : Nat} {s : PhaseState}
    (hok : (stringCoreFull base p close k s).res = .ok) :
    (stringCoreFull base p close k s).state.doc = s.doc :=
  (Shape.step_of_ok (stringCore_shape base p close k s) hok).frame.1

mutual
/-- A value frame's `ok` cursor is at most the logical length. -/
theorem valueAt_ok_k_le : ∀ (f : Nat) (i : EntryInput) (s : PhaseState) (vi : ValueInput),
    i.base.ep = entryArray s.doc i.base.n →
    vi.base = i.base →
    1 ≤ vi.k →
    vi.p = ModelFull.epAt i.base (vi.k - 1) →
    (valueAtFull f vi s).res = .ok →
    (valueAtFull f vi s).k ≤ i.base.n
  | 0, i, s, vi, _, _, _, _, hok => by
      simp only [valueAtFull] at hok
      exact absurd hok (by simp [invOut])
  | f + 1, i, s, vi, hspec, hbase, hk1, hp, hok => by
      simp only [valueAtFull] at hok ⊢
      rw [hbase] at hok ⊢
      by_cases h1 : i.base.n ≤ vi.p
      · rw [if_pos h1] at hok
        exact absurd hok (by simp [invOut])
      · rw [if_neg h1] at hok ⊢
        by_cases h2 : s.doc.getD vi.p 0 = 0x7B
        · rw [if_pos h2] at hok ⊢
          by_cases h3 : vi.depth ≥ i.base.depthLimit
          · rw [if_pos h3] at hok
            exact absurd hok (by simp [limOut])
          · rw [if_neg h3] at hok ⊢
            by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT vi.p (vi.p + 1))).2 = true
            · rw [if_pos h4] at hok ⊢
              exact objectLoop_ok_k_le f i
                (pushWord s (packedWord TAG_OPEN_OBJECT vi.p (vi.p + 1))).1
                { base := i.base, depth := vi.depth + 1 } vi.k
                (by rw [pushWord_doc]; exact hspec) rfl hok
            · rw [if_neg h4] at hok
              exact absurd hok (by simp [abortOut])
        · rw [if_neg h2] at hok ⊢
          by_cases h5 : s.doc.getD vi.p 0 = 0x5B
          · rw [if_pos h5] at hok ⊢
            by_cases h6 : vi.depth ≥ i.base.depthLimit
            · rw [if_pos h6] at hok
              exact absurd hok (by simp [limOut])
            · rw [if_neg h6] at hok ⊢
              by_cases h7 : (pushWord s (packedWord TAG_OPEN_ARRAY vi.p (vi.p + 1))).2 = true
              · rw [if_pos h7] at hok ⊢
                exact arrayLoop_ok_k_le f i
                  (pushWord s (packedWord TAG_OPEN_ARRAY vi.p (vi.p + 1))).1
                  { base := i.base, depth := vi.depth + 1 } vi.k
                  (by rw [pushWord_doc]; exact hspec) rfl hok
              · rw [if_neg h7] at hok
                exact absurd hok (by simp [abortOut])
          · rw [if_neg h5] at hok ⊢
            by_cases h8 : s.doc.getD vi.p 0 = 0x22
            · rw [if_pos h8] at hok ⊢
              have hclose : ModelFull.epAt i.base vi.k < i.base.n := by
                by_cases hc : ModelFull.epAt i.base vi.k < i.base.n
                · exact hc
                · unfold stringCoreFull at hok
                  rw [if_neg hc] at hok
                  exact absurd hok (by simp [invOut])
              rw [stringCore_k]
              have hklt : vi.k < i.base.n := epAt_lt_of_lt hspec hclose
              omega
            · rw [if_neg h8] at hok ⊢
              by_cases h9 : scalarStart (s.doc.getD vi.p 0) = true
              · rw [if_pos h9] at hok ⊢
                by_cases h10 : s.count < s.capacity
                · rw [if_pos h10] at hok ⊢
                  rw [scalarFull_k]
                  have hpn : vi.p < i.base.n := Nat.lt_of_not_le h1
                  have hkl : vi.k - 1 < i.base.n :=
                    epAt_lt_of_lt hspec (by rw [← hp]; exact hpn)
                  omega
                · rw [if_neg h10] at hok
                  exact absurd hok (by simp [abortOut])
              · rw [if_neg h9] at hok
                exact absurd hok (by simp [invOut])

/-- A container loop frame at entry index `k`. -/
theorem objectLoop_ok_k_le : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k : Nat),
    i.base.ep = entryArray s.doc i.base.n →
    ci.base = i.base →
    (objectLoopFull f ci s k).res = .ok →
    (objectLoopFull f ci s k).k ≤ i.base.n
  | 0, i, s, ci, k, _, _, hok => by
      simp only [objectLoopFull] at hok
      exact absurd hok (by simp [invOut])
  | f + 1, i, s, ci, k, hspec, hbase, hok => by
      simp only [objectLoopFull] at hok ⊢
      rw [hbase] at hok ⊢
      by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
      · rw [if_pos h1] at hok
        exact absurd hok (by simp [invOut])
      · rw [if_neg h1] at hok ⊢
        by_cases h2 : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x7D
        · rw [if_pos h2] at hok ⊢
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT (ModelFull.epAt i.base k)
              (ModelFull.epAt i.base k + 1))).2 = true
          · rw [if_pos h3] at hok ⊢
            simp only [okOut]
            have hpk : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
            have hklt : k < i.base.n := epAt_lt_of_lt hspec hpk
            omega
          · rw [if_neg h3] at hok
            exact absurd hok (by simp [abortOut])
        · rw [if_neg h2] at hok ⊢
          by_cases h4 : s.doc.getD (ModelFull.epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4] at hok
            exact absurd hok (by simp [invOut])
          · rw [if_neg h4] at hok ⊢
            exact objectKey_ok_k_le f i s ci (k + 1) (ModelFull.epAt i.base k) hspec hbase hok

/-- One object member frame at entry index `k`: key, colon, value, after. -/
theorem objectKey_ok_k_le : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k quote : Nat),
    i.base.ep = entryArray s.doc i.base.n →
    ci.base = i.base →
    (objectKeyFull f ci s k quote).res = .ok →
    (objectKeyFull f ci s k quote).k ≤ i.base.n
  | 0, i, s, ci, k, quote, _, _, hok => by
      simp only [objectKeyFull] at hok
      exact absurd hok (by simp [invOut])
  | f + 1, i, s, ci, k, quote, hspec, hbase, hok => by
      simp only [objectKeyFull] at hok ⊢
      rw [hbase] at hok ⊢
      generalize hrb : stringCoreFull i.base quote (ModelFull.epAt i.base k) k s = rb at hok ⊢
      by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
      · rw [if_pos h1] at hok
        exact absurd hok (by simp [invOut])
      · rw [if_neg h1] at hok ⊢
        generalize hcp : ModelFull.epAt i.base (k + 1) = cp at hok ⊢
        by_cases h2 : rb.res = .ok
        · rw [if_pos h2] at hok ⊢
          by_cases h3 : i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A
          · rw [if_pos h3] at hok
            exact absurd hok (by simp [invOut])
          · rw [if_neg h3] at hok ⊢
            by_cases h4 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true
            · rw [if_pos h4] at hok ⊢
              generalize hs2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 = s2
                at hok ⊢
              generalize hvi : (⟨i.base, ModelFull.epAt i.base (k + 2), ci.depth,
                  k + 3, ModelFull.epAt i.base (k + 3)⟩ : ValueInput) = vi at hok ⊢
              generalize hrv : valueAtFull f vi s2 = rv at hok ⊢
              by_cases h5 : rv.res = .ok
              · rw [if_pos h5] at hok ⊢
                have h2' : (stringCoreFull i.base quote (ModelFull.epAt i.base k) k s).res = .ok := by
                  rw [hrb]; exact h2
                have hrb_doc : rb.state.doc = s.doc := by
                  rw [← hrb]; exact stringCore_doc_of_ok h2'
                have h5' : (valueAtFull f vi s2).res = .ok := by rw [hrv]; exact h5
                have hrv_doc : rv.state.doc = s.doc := by
                  rw [← hrv, valueAt_doc_of_ok h5', ← hs2, pushWord_doc]
                  exact hrb_doc
                exact objectAfter_ok_k_le f i rv.state ci rv.k
                  (by rw [hrv_doc]; exact hspec) hbase hok
              · rw [if_neg h5] at hok
                exact absurd hok h5
            · rw [if_neg h4] at hok
              exact absurd hok (by simp [abortOut])
        · rw [if_neg h2] at hok
          exact absurd hok h2

/-- The object frame's after-value at entry index `k`. -/
theorem objectAfter_ok_k_le : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k : Nat),
    i.base.ep = entryArray s.doc i.base.n →
    ci.base = i.base →
    (objectAfterFull f ci s k).res = .ok →
    (objectAfterFull f ci s k).k ≤ i.base.n
  | 0, i, s, ci, k, _, _, hok => by
      simp only [objectAfterFull] at hok
      exact absurd hok (by simp [invOut])
  | f + 1, i, s, ci, k, hspec, hbase, hok => by
      simp only [objectAfterFull] at hok ⊢
      rw [hbase] at hok ⊢
      generalize ha : ModelFull.epAt i.base k = a at hok ⊢
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1] at hok
        exact absurd hok (by simp [invOut])
      · rw [if_neg h1] at hok ⊢
        by_cases h2 : s.doc.getD a 0 = 0x7D
        · rw [if_pos h2] at hok ⊢
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true
          · rw [if_pos h3] at hok ⊢
            simp only [okOut]
            have hklt : k < i.base.n :=
              epAt_lt_of_lt (k := k) hspec (by rw [ha]; exact Nat.lt_of_not_le h1)
            omega
          · rw [if_neg h3] at hok
            exact absurd hok (by simp [abortOut])
        · rw [if_neg h2] at hok ⊢
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4] at hok
            exact absurd hok (by simp [invOut])
          · rw [if_neg h4] at hok ⊢
            by_cases h5 : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · rw [if_pos h5] at hok ⊢
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2 at hok ⊢
              generalize hpk : ModelFull.epAt i.base (k + 1) = pk at hok ⊢
              by_cases h6 : i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22
              · rw [if_pos h6] at hok
                exact absurd hok (by simp [invOut])
              · rw [if_neg h6] at hok ⊢
                exact objectKey_ok_k_le f i s2 ci (k + 2) pk
                  (by rw [← hs2, pushWord_doc]; exact hspec) hbase hok
            · rw [if_neg h5] at hok
              exact absurd hok (by simp [abortOut])

/-- An array loop frame at entry index `k`. -/
theorem arrayLoop_ok_k_le : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k : Nat),
    i.base.ep = entryArray s.doc i.base.n →
    ci.base = i.base →
    (arrayLoopFull f ci s k).res = .ok →
    (arrayLoopFull f ci s k).k ≤ i.base.n
  | 0, i, s, ci, k, _, _, hok => by
      simp only [arrayLoopFull] at hok
      exact absurd hok (by simp [invOut])
  | f + 1, i, s, ci, k, hspec, hbase, hok => by
      simp only [arrayLoopFull] at hok ⊢
      rw [hbase] at hok ⊢
      generalize hp : ModelFull.epAt i.base k = p at hok ⊢
      by_cases h1 : i.base.n ≤ p
      · rw [if_pos h1] at hok
        exact absurd hok (by simp [invOut])
      · rw [if_neg h1] at hok ⊢
        by_cases h2 : s.doc.getD p 0 = 0x5D
        · rw [if_pos h2] at hok ⊢
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true
          · rw [if_pos h3] at hok ⊢
            simp only [okOut]
            have hklt : k < i.base.n :=
              epAt_lt_of_lt (k := k) hspec (by rw [hp]; exact Nat.lt_of_not_le h1)
            omega
          · rw [if_neg h3] at hok
            exact absurd hok (by simp [abortOut])
        · rw [if_neg h2] at hok ⊢
          generalize hvi : (⟨i.base, p, ci.depth, k + 1,
              ModelFull.epAt i.base (k + 1)⟩ : ValueInput) = vi at hok ⊢
          generalize hrv : valueAtFull f vi s = rv at hok ⊢
          by_cases h4 : rv.res = .ok
          · rw [if_pos h4] at hok ⊢
            have h4' : (valueAtFull f vi s).res = .ok := by rw [hrv]; exact h4
            have hrv_doc : rv.state.doc = s.doc := by
              rw [← hrv, valueAt_doc_of_ok h4']
            exact arrayAfter_ok_k_le f i rv.state ci rv.k
              (by rw [hrv_doc]; exact hspec) hbase hok
          · rw [if_neg h4] at hok
            exact absurd hok h4

/-- The array frame's after-value at entry index `k`. -/
theorem arrayAfter_ok_k_le : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k : Nat),
    i.base.ep = entryArray s.doc i.base.n →
    ci.base = i.base →
    (arrayAfterFull f ci s k).res = .ok →
    (arrayAfterFull f ci s k).k ≤ i.base.n
  | 0, i, s, ci, k, _, _, hok => by
      simp only [arrayAfterFull] at hok
      exact absurd hok (by simp [invOut])
  | f + 1, i, s, ci, k, hspec, hbase, hok => by
      simp only [arrayAfterFull] at hok ⊢
      rw [hbase] at hok ⊢
      generalize ha : ModelFull.epAt i.base k = a at hok ⊢
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1] at hok
        exact absurd hok (by simp [invOut])
      · rw [if_neg h1] at hok ⊢
        by_cases h2 : s.doc.getD a 0 = 0x5D
        · rw [if_pos h2] at hok ⊢
          by_cases h3 : (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true
          · rw [if_pos h3] at hok ⊢
            simp only [okOut]
            have hklt : k < i.base.n :=
              epAt_lt_of_lt (k := k) hspec (by rw [ha]; exact Nat.lt_of_not_le h1)
            omega
          · rw [if_neg h3] at hok
            exact absurd hok (by simp [abortOut])
        · rw [if_neg h2] at hok ⊢
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4] at hok
            exact absurd hok (by simp [invOut])
          · rw [if_neg h4] at hok ⊢
            by_cases h5 : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · rw [if_pos h5] at hok ⊢
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2 at hok ⊢
              generalize hvi : (⟨i.base, ModelFull.epAt i.base (k + 1), ci.depth,
                  k + 2, ModelFull.epAt i.base (k + 2)⟩ : ValueInput) = vi at hok ⊢
              generalize hrv : valueAtFull f vi s2 = rv at hok ⊢
              by_cases h6 : rv.res = .ok
              · rw [if_pos h6] at hok ⊢
                have h6' : (valueAtFull f vi s2).res = .ok := by rw [hrv]; exact h6
                have hrv_doc : rv.state.doc = s.doc := by
                  rw [← hrv, valueAt_doc_of_ok h6', ← hs2, pushWord_doc]
                exact arrayAfter_ok_k_le f i rv.state ci rv.k
                  (by rw [hrv_doc]; exact hspec) hbase hok
              · rw [if_neg h6] at hok
                exact absurd hok h6
            · rw [if_neg h5] at hok
              exact absurd hok (by simp [abortOut])
end

/-- Tokens fit the caller's capacity: the count is a zero-based prefix of the cursor. -/
theorem tokens_le_maxTokens {n len ks : Nat}
    (hn : n ≤ Limits.default.maxInput) (h1 : len ≤ ks) (hks : ks ≤ n) :
    len ≤ Limits.default.maxTokens := by
  have h1' : Limits.default.maxInput = 1048576 := rfl
  have h2' : Limits.default.maxTokens = 1048576 := rfl
  omega

/-- The root value frame's `ok` cursor is at most the logical length. -/
theorem root_ok_cursor_le {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s)
    (hok : (valueAtFull (machineFuel i.base) (rootValueInput i) s).res = .ok) :
    (valueAtFull (machineFuel i.base) (rootValueInput i) s).k ≤ i.base.n :=
  valueAt_ok_k_le (machineFuel i.base) i s (rootValueInput i) h.2.2.2.2.2.1 rfl
    (Nat.le_refl 1) rfl hok

/-! ## C. Byte-order-mark freedom -/

/-- A byte-order-marked carrier has no successful parse at the root: the mark's first byte is
not a value start. -/
theorem head_not_bom {bs : Bytes} {d : Nat} (hbom : HasBOMB bs = true) :
    parseValue bs (skipFrom bs 0) d = .fail (.invalid (.unexpectedByte 0 0xEF)) := by
  obtain ⟨h0, _, _⟩ := hasBOMB_reads.mp hbom
  have hsp : IsSpaceB 0xEF = false := by decide
  have hskip : skipFrom bs 0 = 0 := skipFrom_eq_self_of_not_space h0 hsp
  rw [hskip]
  exact parseValue_unexpected_eq h0 (by decide) (by decide)

theorem hasBOMB_false_of_parseValue_done {bs : Bytes} {d : Nat}
    {pv : Parsed (skipFrom bs 0)}
    (h : parseValue bs (skipFrom bs 0) d = .done pv) : HasBOMB bs = false := by
  by_cases hbom : HasBOMB bs = true
  · rw [head_not_bom hbom] at h
    cases h
  · cases hb : HasBOMB bs with
    | false => rfl
    | true => exact absurd hb hbom

theorem hasBOMB_false_of_parseValue_limit {bs : Bytes} {d : Nat}
    (h : parseValue bs (skipFrom bs 0) d = .fail .depthExceeded) : HasBOMB bs = false := by
  by_cases hbom : HasBOMB bs = true
  · rw [head_not_bom hbom] at h
    cases h
  · cases hb : HasBOMB bs with
    | false => rfl
    | true => exact absurd hb hbom

/-! ## D. Forward reference lemmas -/

/-- The logical length of the reference view. -/
theorem refBytes_length_of_le {s : PhaseState} {n : Nat} (hn : n ≤ s.doc.length) :
    (docBytes s n).length = n := by
  unfold Zjson.ParserProof.Agreement.docBytes
  rw [Zjson.ParserProof.Reference.bytesOf_length, List.length_take, Nat.min_eq_left hn]

/-- A scalar byte is not whitespace. -/
theorem docScalar_space_false {bs : List UInt8} {j : Nat}
    (h : docScalar bs j = true) : IsSpaceB (alignByte bs j) = false := by
  cases hs : IsSpaceB (alignByte bs j) with
  | false => rfl
  | true =>
      rw [Stage1.docScalar_eq_false_of_space (j := j) hs] at h
      cases h

/-- The reference skip is the identity at a scalar byte below the logical length. -/
theorem skipFrom_eq_self_of_docScalar {i : EntryInput} {s : PhaseState} {p : Nat}
    (h : CoveredPre i s) (hp : p < i.base.n)
    (hsc : docScalar (docU8 s.doc i.base.n) p = true) :
    skipFrom (refBytes i s) p = p := by
  have hinv := simInv_of_coveredPre h
  have hbyte : (refBytes i s)[p]? = some (UInt8.ofNat (s.doc.getD p 0)) :=
    refBytes_getElem?_of_doc hinv hp (h.2.2.2.2.2.2.2.2.2 p hp) rfl
  have hsp : IsSpaceB (UInt8.ofNat (s.doc.getD p 0)) = false := by
    have hspace := docScalar_space_false hsc
    rwa [alignByte_eq_docU8_getD hinv hp] at hspace
  exact skipFrom_eq_self_of_not_space hbyte hsp

/-- A reference value accepted at the root with no residue and capacity is a reference `ok`,
with the exact tape. -/
theorem parseBytes_ok_of_value_done {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) {pv : Parsed (skipFrom (refBytes i s) 0)}
    (hval : parseValue (refBytes i s) (skipFrom (refBytes i s) 0) Limits.default.maxDepth = .done pv)
    (htrail : ¬ skipFrom (refBytes i s) pv.next < i.base.n)
    (hcap : pv.tokens.length ≤ Limits.default.maxTokens) :
    parseBytes Limits.default (docBytes s i.base.n) = .ok ⟨docBytes s i.base.n, pv.tokens⟩ := by
  have hlen : (docBytes s i.base.n).length = i.base.n :=
    refBytes_length_of_le (coveredPre_docLen h)
  have hnm : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  have hvalD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth = .done pv := by
    simpa [refBytes_eq_docBytes] using hval
  have hbom : HasBOMB (docBytes s i.base.n) = false :=
    hasBOMB_false_of_parseValue_done (bs := docBytes s i.base.n) (d := Limits.default.maxDepth) hvalD
  unfold parseBytes
  rw [if_neg (by rw [hlen]; omega)]
  rw [if_neg (by rw [hbom]; simp)]
  cases hv : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth with
  | fail e =>
      rw [hv] at hvalD
      cases hvalD
  | done p =>
      rw [hv] at hvalD
      cases hvalD
      dsimp only
      rw [if_neg (by rw [hlen]; exact htrail)]
      rw [if_pos hcap]

/-- A same-node reference failure is a reference invalid (the BOM check may change the reason,
so the conclusion is existential). -/
theorem exists_parseBytes_invalid_of_value_fail {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) {e : Reject}
    (hval : parseValue (refBytes i s) (skipFrom (refBytes i s) 0) Limits.default.maxDepth =
      .fail (.invalid e)) :
    ∃ e', parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e') := by
  have hlen : (docBytes s i.base.n).length = i.base.n :=
    refBytes_length_of_le (coveredPre_docLen h)
  have hnm : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  have hvalD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth = .fail (.invalid e) := by
    simpa [refBytes_eq_docBytes] using hval
  by_cases hbom : HasBOMB (docBytes s i.base.n) = true
  · refine ⟨.byteOrderMark, ?_⟩
    unfold parseBytes
    rw [if_neg (by rw [hlen]; omega), if_pos hbom]
  · refine ⟨e, ?_⟩
    unfold parseBytes
    rw [if_neg (by rw [hlen]; omega), if_neg hbom]
    cases hv : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
        Limits.default.maxDepth with
    | done p =>
        rw [hv] at hvalD
        cases hvalD
    | fail e' =>
        rw [hv] at hvalD
        cases hvalD
        dsimp only

/-- A reference limit is a reference depth rejection. -/
theorem parseBytes_limit_of_value_fail {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s)
    (hval : parseValue (refBytes i s) (skipFrom (refBytes i s) 0) Limits.default.maxDepth =
      .fail .depthExceeded) :
    parseBytes Limits.default (docBytes s i.base.n) = .error .depthExceeded := by
  have hlen : (docBytes s i.base.n).length = i.base.n :=
    refBytes_length_of_le (coveredPre_docLen h)
  have hnm : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  have hvalD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth = .fail .depthExceeded := by
    simpa [refBytes_eq_docBytes] using hval
  have hbom : HasBOMB (docBytes s i.base.n) = false :=
    hasBOMB_false_of_parseValue_limit (bs := docBytes s i.base.n) (d := Limits.default.maxDepth) hvalD
  unfold parseBytes
  rw [if_neg (by rw [hlen]; omega), if_neg (by rw [hbom]; simp)]
  cases hv : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth with
  | done p =>
      rw [hv] at hvalD
      cases hvalD
  | fail e' =>
      rw [hv] at hvalD
      cases hvalD
      dsimp only

/-- A reference value accepted at a strict prefix is reference trailing data (or BOM): the
invalid class follows. -/
theorem exists_parseBytes_invalid_of_skip {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) {pv : Parsed (skipFrom (refBytes i s) 0)}
    (hdone : parseValue (refBytes i s) (skipFrom (refBytes i s) 0) Limits.default.maxDepth =
      .done pv)
    (hlt : skipFrom (refBytes i s) pv.next < i.base.n) :
    ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e) := by
  have hlen : (docBytes s i.base.n).length = i.base.n :=
    refBytes_length_of_le (coveredPre_docLen h)
  have hnm : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  have hdoneD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth = .done pv := by
    simpa [refBytes_eq_docBytes] using hdone
  by_cases hbom : HasBOMB (docBytes s i.base.n) = true
  · refine ⟨.byteOrderMark, ?_⟩
    unfold parseBytes
    rw [if_neg (by rw [hlen]; omega), if_pos hbom]
  · refine ⟨.trailingData (skipFrom (refBytes i s) pv.next), ?_⟩
    unfold parseBytes
    rw [if_neg (by rw [hlen]; omega), if_neg hbom]
    cases hv : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
        Limits.default.maxDepth with
    | done p =>
        rw [hv] at hdoneD
        cases hdoneD
        dsimp only
        rw [if_pos (by rw [hlen]; exact hlt)]
        rfl
    | fail e' =>
        rw [hv] at hdoneD
        cases hdoneD

/-- The invalid-prefix residue form: a scalar residue makes the skip the identity, so the
value's prefix is trailing data. -/
theorem exists_parseBytes_invalid_of_prefix {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) {pv : Parsed (skipFrom (refBytes i s) 0)}
    (hdone : parseValue (refBytes i s) (skipFrom (refBytes i s) 0) Limits.default.maxDepth =
      .done pv)
    (hnext : pv.next < ModelFull.epAt i.base 1)
    (hscalar : docScalar (docU8 s.doc i.base.n) pv.next = true) :
    ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e) := by
  have hpn : pv.next < i.base.n := by
    have hle := epAt_root_one_le h
    omega
  have hself : skipFrom (refBytes i s) pv.next = pv.next :=
    skipFrom_eq_self_of_docScalar h hpn hscalar
  exact exists_parseBytes_invalid_of_skip h hdone (by rw [hself]; exact hpn)

/-! ## E. The reverse direction -/

/-- A reference acceptance is a model acceptance. -/
theorem walk_ok_of_parseBytes_ok {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s) {tape : Tape}
    (href : parseBytes Limits.default (docBytes s i.base.n) = .ok tape) :
    (walkFull i s).res = .ok := by
  have hlen : (docBytes s i.base.n).length = i.base.n :=
    refBytes_length_of_le (coveredPre_docLen h)
  have hnm : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  have hex : ∃ pv : Parsed (skipFrom (docBytes s i.base.n) 0),
      parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
        Limits.default.maxDepth = .done pv ∧
      ¬ skipFrom (docBytes s i.base.n) pv.next < i.base.n := by
    unfold parseBytes at href
    rw [if_neg (by rw [hlen]; omega)] at href
    by_cases hbom : HasBOMB (docBytes s i.base.n) = true
    · rw [if_pos hbom] at href
      cases href
    · rw [if_neg hbom] at href
      cases hval : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
          Limits.default.maxDepth with
      | fail e =>
          rw [hval] at href
          cases href
      | done pv =>
          rw [hval] at href
          dsimp only at href
          by_cases htr : skipFrom (docBytes s i.base.n) pv.next <
              (docBytes s i.base.n).length
          · rw [if_pos htr] at href
            cases href
          · rw [if_neg htr] at href
            exact ⟨pv, rfl, by rwa [hlen] at htr⟩
  obtain ⟨pv, hval, htrail⟩ := hex
  have hrec : rootValueInput i =
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) := by
    unfold rootValueInput
    rw [epAt_root h]
  have hsim : ValueAgrees i s (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput)
      Limits.default.maxDepth :=
    valueAt_sim (machineFuel i.base) i s (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) Limits.default.maxDepth
      (simInv_of_coveredPre h) hbody rfl
      (machineFuel_ge_valueFuelAt i.base 0) (Nat.zero_le _) rfl (Nat.le_refl 1)
      (by show skipFrom (refBytes i s) 0 = ModelFull.epAt i.base 0
          exact (epAt_root h).symm)
      rfl
      (by rw [← epAt_root h]; exact alignCarry_root h)
      (by rw [h.1.2.2.1]; exact Nat.one_pos)
  rw [walkFull_root_eq h]
  rw [hrec]
  unfold ValueAgrees at hsim
  generalize hV : ModelFull.valueAtFull (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) s = r
  rw [hV] at hsim
  cases r with
  | mk st' ks res =>
    by_cases hres : res = .ok
    · subst hres
      obtain ⟨pw, hvalw, _, _, _, _, hexit⟩ := hsim
      have hdoneEq : (LeanLLVM.JSON.Step.done pv :
          LeanLLVM.JSON.Step (Parsed (skipFrom (refBytes i s) 0))) = .done pw := by
        have hvalD : parseValue (refBytes i s) (skipFrom (refBytes i s) 0)
            Limits.default.maxDepth = .done pv := by
          simpa [refBytes_eq_docBytes] using hval
        exact hvalD.symm.trans hvalw
      cases hdoneEq
      have hexitD : ModelFull.epAt i.base ks = skipFrom (docBytes s i.base.n) pv.next := by
        simpa [refBytes_eq_docBytes] using hexit
      unfold rootCheck
      rw [if_pos rfl]
      by_cases ht : ModelFull.epAt i.base ks < i.base.n
      · rw [if_pos ht]
        exact absurd (by rw [← hexitD]; exact ht) htrail
      · rw [if_neg ht]
        rfl
    · have hvalR : parseValue (refBytes i s) (skipFrom (refBytes i s) 0)
          Limits.default.maxDepth = .done pv := by
        simpa [refBytes_eq_docBytes] using hval
      cases res with
      | ok => exact absurd rfl hres
      | invalid =>
          rcases hsim with ⟨e, hfail, _⟩ | ⟨pw, hdone, hnext, _htend, _hscp, _hstartp, hscalar⟩
          · rw [hfail] at hvalR
            cases hvalR
          · have hEq : (LeanLLVM.JSON.Step.done pv :
                LeanLLVM.JSON.Step (Parsed (skipFrom (refBytes i s) 0))) = .done pw := by
              exact hvalR.symm.trans hdone
            cases hEq
            have hnext' : pv.next < ModelFull.epAt i.base 1 := by simpa using hnext
            have hpn : pv.next < i.base.n := by
              have hle := epAt_root_one_le h
              omega
            have hself : skipFrom (refBytes i s) pv.next = pv.next :=
              skipFrom_eq_self_of_docScalar h hpn hscalar
            have hselfD : skipFrom (docBytes s i.base.n) pv.next = pv.next := by
              simpa [refBytes_eq_docBytes] using hself
            exact absurd (by rw [hselfD]; exact hpn) htrail
      | limit =>
          obtain ⟨off, hoff, hfail⟩ := hsim
          rw [hfail] at hvalR
          cases hvalR
      | aborted => cases hsim

/-! ## F. The root correspondence -/

/-- Model acceptance implies a reference acceptance, with the model tape exactly the input tape
plus the reference tokens. -/
theorem root_ok_ref {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s)
    (hok : (walkFull i s).res = .ok) :
    ∃ tape, parseBytes Limits.default (docBytes s i.base.n) = .ok tape ∧
      (walkFull i s).state.tape = s.tape ++ packedTokens tape.tokens := by
  have hspec := h.2.2.2.2.2.1
  have hrec : rootValueInput i =
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) := by
    unfold rootValueInput
    rw [epAt_root h]
  have hsim : ValueAgrees i s (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput)
      Limits.default.maxDepth :=
    valueAt_sim (machineFuel i.base) i s (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) Limits.default.maxDepth
      (simInv_of_coveredPre h) hbody rfl
      (machineFuel_ge_valueFuelAt i.base 0) (Nat.zero_le _) rfl (Nat.le_refl 1)
      (by show skipFrom (refBytes i s) 0 = ModelFull.epAt i.base 0
          exact (epAt_root h).symm)
      rfl
      (by rw [← epAt_root h]; exact alignCarry_root h)
      (by rw [h.1.2.2.1]; exact Nat.one_pos)
  rw [walkFull_root_eq h] at hok ⊢
  rw [hrec] at hok ⊢
  generalize hV : ModelFull.valueAtFull (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) s = r
  rw [hV] at hok
  unfold ValueAgrees at hsim
  rw [hV] at hsim
  cases r with
  | mk st' ks res =>
    by_cases hres : res = .ok
    · subst hres
      obtain ⟨pv, hvalw, hstep, htape, hcnt, hcntle, hexit⟩ := hsim
      have hks : ks ≤ i.base.n := by
        have hokV : (valueAtFull (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) s).res = .ok := by
          rw [hV]
        have hk := valueAt_ok_k_le (machineFuel i.base) i s (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput)
          hspec rfl (Nat.le_refl 1)
          (by show skipFrom (refBytes i s) 0 = ModelFull.epAt i.base 0
              exact (epAt_root h).symm) hokV
        rwa [hV] at hk
      have hcap : pv.tokens.length ≤ Limits.default.maxTokens := by
        have hzero : s.count = 0 := h.1.2.2.1
        have hlen : pv.tokens.length ≤ ks := by omega
        exact tokens_le_maxTokens h.2.2.2.2.2.2.2.1 hlen hks
      have htrail : ¬ skipFrom (refBytes i s) pv.next < i.base.n := by
        unfold rootCheck at hok
        rw [if_pos rfl] at hok
        by_cases ht : ModelFull.epAt i.base ks < i.base.n
        · rw [if_pos ht] at hok
          exact absurd hok (by simp [invOut])
        · rwa [hexit] at ht
      refine ⟨⟨docBytes s i.base.n, pv.tokens⟩,
        parseBytes_ok_of_value_done (pv := pv) h hvalw htrail hcap, ?_⟩
      unfold rootCheck
      rw [if_pos rfl]
      by_cases ht : ModelFull.epAt i.base ks < i.base.n
      · rw [if_pos ht]
        exact absurd (by rw [← hexit]; exact ht) htrail
      · rw [if_neg ht]
        simpa [okOut] using htape
    · have hroot : (rootCheck i s ⟨st', ks, res⟩).res = res := by
        unfold rootCheck
        rw [if_neg (by simpa using hres)]
      rw [hroot] at hok
      exact absurd hok hres

/-- Model invalidity implies a reference invalid (class only). -/
theorem root_invalid_ref {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s)
    (hinv : (walkFull i s).res = .invalid) :
    ∃ e, parseBytes Limits.default (docBytes s i.base.n) = .error (.invalid e) := by
  have hrec : rootValueInput i =
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) := by
    unfold rootValueInput
    rw [epAt_root h]
  have hsim : ValueAgrees i s (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput)
      Limits.default.maxDepth :=
    valueAt_sim (machineFuel i.base) i s (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) Limits.default.maxDepth
      (simInv_of_coveredPre h) hbody rfl
      (machineFuel_ge_valueFuelAt i.base 0) (Nat.zero_le _) rfl (Nat.le_refl 1)
      (by show skipFrom (refBytes i s) 0 = ModelFull.epAt i.base 0
          exact (epAt_root h).symm)
      rfl
      (by rw [← epAt_root h]; exact alignCarry_root h)
      (by rw [h.1.2.2.1]; exact Nat.one_pos)
  rw [walkFull_root_eq h] at hinv
  rw [hrec] at hinv
  generalize hV : ModelFull.valueAtFull (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) s = r
  rw [hV] at hinv
  unfold ValueAgrees at hsim
  rw [hV] at hsim
  cases r with
  | mk st' ks res =>
    by_cases hres : res = .ok
    · subst hres
      obtain ⟨pv, hvalw, hstep, htape, hcnt, hcntle, hexit⟩ := hsim
      unfold rootCheck at hinv
      rw [if_pos rfl] at hinv
      by_cases ht : ModelFull.epAt i.base ks < i.base.n
      · rw [if_pos ht] at hinv
        exact exists_parseBytes_invalid_of_skip h hvalw (by rw [← hexit]; exact ht)
      · rw [if_neg ht] at hinv
        exact absurd hinv (by simp [okOut])
    · have hroot : (rootCheck i s ⟨st', ks, res⟩).res = res := by
        unfold rootCheck
        rw [if_neg (by simpa using hres)]
      rw [hroot] at hinv
      subst hinv
      rcases hsim with ⟨e, hfail, _⟩ | ⟨pv, hdone, hnext, _htend, _hscp, _hstartp, hscalar⟩
      · exact exists_parseBytes_invalid_of_value_fail h hfail
      · exact exists_parseBytes_invalid_of_prefix h hdone hnext hscalar

/-- A model limit implies a reference depth rejection. -/
theorem root_limit_ref {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) (hbody : BodyOracle i s)
    (hlim : (walkFull i s).res = .limit) :
    parseBytes Limits.default (docBytes s i.base.n) = .error .depthExceeded := by
  have hrec : rootValueInput i =
      (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) := by
    unfold rootValueInput
    rw [epAt_root h]
  have hsim : ValueAgrees i s (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput)
      Limits.default.maxDepth :=
    valueAt_sim (machineFuel i.base) i s (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) Limits.default.maxDepth
      (simInv_of_coveredPre h) hbody rfl
      (machineFuel_ge_valueFuelAt i.base 0) (Nat.zero_le _) rfl (Nat.le_refl 1)
      (by show skipFrom (refBytes i s) 0 = ModelFull.epAt i.base 0
          exact (epAt_root h).symm)
      rfl
      (by rw [← epAt_root h]; exact alignCarry_root h)
      (by rw [h.1.2.2.1]; exact Nat.one_pos)
  rw [walkFull_root_eq h] at hlim
  rw [hrec] at hlim
  generalize hV : ModelFull.valueAtFull (machineFuel i.base) (⟨i.base, skipFrom (refBytes i s) 0, 0, 1, ModelFull.epAt i.base 1⟩ : ValueInput) s = r
  rw [hV] at hlim
  unfold ValueAgrees at hsim
  rw [hV] at hsim
  cases r with
  | mk st' ks res =>
    by_cases hres : res = .ok
    · subst hres
      unfold rootCheck at hlim
      rw [if_pos rfl] at hlim
      by_cases ht : ModelFull.epAt i.base ks < i.base.n
      · rw [if_pos ht] at hlim
        cases hlim
      · rw [if_neg ht] at hlim
        cases hlim
    · have hroot : (rootCheck i s ⟨st', ks, res⟩).res = res := by
        unfold rootCheck
        rw [if_neg (by simpa using hres)]
      rw [hroot] at hlim
      subst hlim
      obtain ⟨off, hoff, hfail⟩ := hsim
      exact parseBytes_limit_of_value_fail h hfail

/-! ## Axiom census -/

#print axioms rootValueInput
#print axioms epAt_root
#print axioms epAt_root_one_le
#print axioms alignCarry_root
#print axioms parseValueAtFull_root_eq
#print axioms walkFull_root_eq
#print axioms valueAt_root_sim
#print axioms pushWord_doc
#print axioms valueAt_doc_of_ok
#print axioms stringCore_doc_of_ok
#print axioms valueAt_ok_k_le
#print axioms objectLoop_ok_k_le
#print axioms objectKey_ok_k_le
#print axioms objectAfter_ok_k_le
#print axioms arrayLoop_ok_k_le
#print axioms arrayAfter_ok_k_le
#print axioms tokens_le_maxTokens
#print axioms root_ok_cursor_le
#print axioms head_not_bom
#print axioms hasBOMB_false_of_parseValue_done
#print axioms hasBOMB_false_of_parseValue_limit
#print axioms refBytes_length_of_le
#print axioms docScalar_space_false
#print axioms skipFrom_eq_self_of_docScalar
#print axioms parseBytes_ok_of_value_done
#print axioms exists_parseBytes_invalid_of_value_fail
#print axioms parseBytes_limit_of_value_fail
#print axioms exists_parseBytes_invalid_of_skip
#print axioms exists_parseBytes_invalid_of_prefix
#print axioms walk_ok_of_parseBytes_ok
#print axioms root_ok_ref
#print axioms root_invalid_ref
#print axioms root_limit_ref

end Zjson.ParserProof.ReferenceFull
