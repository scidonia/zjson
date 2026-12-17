/-
# Abort freedom on the covered domain

`pushWord` and the scalar guard are the machine's only sources of `.aborted`:
every abort branch is reached exactly when a push finds `count = capacity`.
The machine never grows the count except through one successful push, and every
push happens at an entry index `k` of the staged array with `epAt k < n`. Under
the producer entry array (`base.ep = entryArray doc n`) such an index is itself
below `n`; with `count ≤ k < n ≤ maxInput = maxTokens ≤ capacity` the guard
holds. This module proves that bound along the whole walk and concludes that
`walkFull` never returns `.aborted` on `CoveredPre`.

The invariant is carried per entry index: a container loop or after-value frame
at entry `k` has `count ≤ k`; a key frame at entry `k` has `count < k` (it
pushes its key, colon, and value at entries `k`, `k+1`, `k+2`); a value at
`k` has `count < k` and reads its dispatch byte at `epAt (k - 1)`. Each push
advances the count by one and the next frame's entry index by at least one, so
the bound propagates. `RoomOut` carries the three facts the callers consume:
no abort, the count of an `ok` result against the entry index it left, and the
untouched capacity.
-/
import Zjson.ParserProof.ReferenceFull.Alignment
import Zjson.ParserProof.ModelFull.GapTrailing

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Entry indices against the logical length -/

/-- Under the producer entry array, an entry read below the logical length
indexes a real entry, hence the index itself is below the logical length. -/
theorem epAt_lt_index {base : PhaseInput} {doc : List Nat}
    (hspec : base.ep = entryArray doc base.n) {k p : Nat}
    (hk : ModelFull.epAt base k = p) (hp : p < base.n) : k < base.n := by
  by_cases hklt : k < base.ep.length
  · rw [ModelFull.epAt_of_lt hklt, hspec] at hk
    by_cases hL : k < (stage1Positions (docU8 doc base.n)).length
    · have := stage1Positions_docU8_length_le doc base.n
      omega
    · have hge : (stage1Positions (docU8 doc base.n)).length ≤ k :=
        Nat.le_of_not_lt hL
      have hkn : k < base.n + 8 := by
        have h := hklt
        rw [hspec, entryArray_length] at h
        exact h
      have hsent := entryArray_sentinel doc base.n k hge hkn
      rw [hsent] at hk
      omega
  · have hge : base.ep.length ≤ k := Nat.le_of_not_lt hklt
    rw [ModelFull.epAt_of_ge hge] at hk
    omega

/-- The same bound from an `epAt` read already known below `n`. -/
theorem epAt_lt_of_lt {base : PhaseInput} {doc : List Nat}
    (hspec : base.ep = entryArray doc base.n) {k : Nat}
    (hk : ModelFull.epAt base k < base.n) : k < base.n :=
  epAt_lt_index hspec rfl hk

/-- Equal positions read the same entry. -/
theorem epAt_congr {base : PhaseInput} {a b : Nat} (h : a = b) :
    ModelFull.epAt base a = ModelFull.epAt base b := by
  rw [h]

/-- A count at or below an entry index below `n` leaves a tape slot. -/
theorem count_lt_capacity (s : PhaseState) {n : Nat}
    (hnmax : n ≤ Limits.default.maxInput)
    (hcap : Limits.default.maxTokens ≤ s.capacity)
    {k : Nat} (hk : k < n) (hc : s.count ≤ k) : s.count < s.capacity := by
  have h1 : Limits.default.maxInput = 1048576 := rfl
  have h2 : Limits.default.maxTokens = 1048576 := rfl
  omega

/-! ## Push projections -/

theorem pushWord_capacity (s : PhaseState) (w : Nat) :
    (pushWord s w).1.capacity = s.capacity := by
  unfold pushWord
  split <;> rfl

theorem pushWord_count_of_room (s : PhaseState) (w : Nat)
    (h : s.count < s.capacity) : (pushWord s w).1.count = s.count + 1 := by
  have ht : (pushWord s w).2 = true := (pushWord_spec s w).1.mpr h
  cases hw : pushWord s w with
  | mk s' b =>
    have hb : b = true := by simpa [hw] using ht
    subst hb
    simpa [hw] using (pushWord_tape_true hw).2

/-! ## The room invariant -/

/-- No abort, the count of an `ok` result against the entry index it left, and
the capacity of the starting state. -/
structure RoomOut (s : PhaseState) (o : FullOut) : Prop where
  noAbort : o.res ≠ .aborted
  okCount : o.res = .ok → o.state.count ≤ o.k
  cap : o.state.capacity = s.capacity

theorem RoomOut.mono {s s' : PhaseState} {o : FullOut}
    (h : RoomOut s' o) (hc : s'.capacity = s.capacity) : RoomOut s o :=
  ⟨h.noAbort, h.okCount, by rw [h.cap, hc]⟩

theorem invOut_room {s : PhaseState} {k : Nat} {r : LoadsReason} {off : Nat} :
    RoomOut s (invOut s k r off) :=
  ⟨(fun h => by cases h), (fun hok => by cases hok), rfl⟩

theorem limOut_room {s : PhaseState} {k : Nat} {off : Nat} :
    RoomOut s (limOut s k off) :=
  ⟨(fun h => by cases h), (fun hok => by cases hok), rfl⟩

theorem okOut_room {s s' : PhaseState} {k : Nat} (hcount : s'.count ≤ k)
    (hcap : s'.capacity = s.capacity) : RoomOut s (okOut s' k) :=
  ⟨(fun h => by cases h), fun _ => hcount, hcap⟩

/-- The entry index a string body leaves is the index it was entered with. -/
theorem stringCore_k (base : PhaseInput) (p close k : Nat) (s : PhaseState) :
    (stringCoreFull base p close k s).k = k := by
  simp only [stringCoreFull]
  by_cases hc : close < base.n
  · rw [if_pos hc]
    cases hb : bodyVerdict s.doc p close with
    | none =>
        by_cases hp : (pushWord s (packedWord TAG_STRING p (close + 1))).2 = true
        · rw [if_pos hp]; rfl
        · rw [if_neg hp]; rfl
    | some x => rfl
  · rw [if_neg hc]; rfl

/-- The string body pushes at most once, so an entry index above the count
stays above the resulting count. -/
theorem stringCore_room_lt (base : PhaseInput) (p close k : Nat) (s : PhaseState)
    (hcnt : s.count < k) (hroom : s.count < s.capacity) :
    RoomOut s (stringCoreFull base p close k s) := by
  simp only [stringCoreFull]
  by_cases hc : close < base.n
  · rw [if_pos hc]
    cases hb : bodyVerdict s.doc p close with
    | none =>
        have hguard : (pushWord s (packedWord TAG_STRING p (close + 1))).2 = true :=
          (pushWord_spec s _).1.mpr hroom
        rw [if_pos hguard]
        exact okOut_room (by rw [pushWord_count_of_room s _ hroom]; omega)
          (pushWord_capacity s _)
    | some x => exact invOut_room
  · rw [if_neg hc]
    exact invOut_room

/-- The scalar run pushes at most one record and never aborts. -/
theorem scalarFull_room (i : ValueInput) (s : PhaseState)
    (hcnt : s.count < i.k) (hroom : s.count < s.capacity) :
    RoomOut s (scalarFull i s) := by
  by_cases hb : scalarPreB i s
  · have hpre := (scalarPreB_iff i s).1 hb
    rcases scalarAt_strong { base := i.base, p := i.p, ip := i.ip, k := i.k } s hpre with
      ⟨s', c, hrun, hpip, hc, hacc⟩ | ⟨s', reason, off, hrun, hreason, hrej⟩
    · have hsf : scalarFull i s = ⟨s', i.k, .ok⟩ := by
        simp [scalarFull, if_pos hb, hrun]
      rw [hsf]
      have hpush : ∃ tag st sp, AcceptPush s s' tag st sp := by
        rcases hacc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · exact ⟨_, _, _, h⟩
        · exact ⟨_, _, _, h⟩
        · exact ⟨_, _, _, h⟩
        · exact ⟨_, _, _, h⟩
      obtain ⟨tag, st, sp, haccp⟩ := hpush
      have hcount : s'.count = s.count + 1 := haccp.1.2
      have hcap' : s'.capacity = s.capacity := haccp.2.2.2.2.2.2.1
      refine ⟨(fun h => by cases h), ?_, hcap'⟩
      intro _
      show s'.count ≤ i.k
      omega
    · have hsf : scalarFull i s = ⟨s', i.k, .invalid⟩ := by
        simp [scalarFull, if_pos hb, hrun]
      rw [hsf]
      obtain ⟨he, hr, hx, hf⟩ := hrej.1
      exact ⟨(fun h => by cases h), (fun hok => by cases hok), hf.2.2.1⟩
  · have hsf : scalarFull i s = invOut s i.k .unexpectedByte i.p := by
      simp [scalarFull, hb]
    rw [hsf]
    exact invOut_room

/-! ## The walk's room invariant -/

mutual
/-- A value at entry index `i.k - 1` (its dispatch byte at `i.p`). -/
theorem valueAt_room : ∀ (f : Nat) (i : ValueInput) (s : PhaseState) (doc : List Nat),
    i.base.ep = entryArray doc i.base.n →
    i.base.n ≤ Limits.default.maxInput →
    Limits.default.maxTokens ≤ s.capacity →
    1 ≤ i.k → i.p = ModelFull.epAt i.base (i.k - 1) → s.count < i.k →
    RoomOut s (valueAtFull f i s)
  | 0, i, s, doc, _, _, _, _, _, _ => by
      simp only [valueAtFull]
      exact invOut_room
  | f + 1, i, s, doc, hspec, hnmax, hcap, hk1, hp, hcnt => by
      simp only [valueAtFull]
      by_cases h1 : i.base.n ≤ i.p
      · rw [if_pos h1]
        exact invOut_room
      · rw [if_neg h1]
        have hpn : i.p < i.base.n := Nat.lt_of_not_le h1
        have hklt : i.k - 1 < i.base.n :=
          epAt_lt_of_lt hspec (by rw [← hp]; exact hpn)
        have hroom : s.count < s.capacity :=
          count_lt_capacity s hnmax hcap hklt (by omega)
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · rw [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · rw [if_pos h3]
            exact limOut_room
          · rw [if_neg h3]
            have hguard : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true :=
              (pushWord_spec s _).1.mpr hroom
            rw [if_pos hguard]
            have hloop : RoomOut (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1
                (objectLoopFull f { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k) :=
              objectLoop_room f { base := i.base, depth := i.depth + 1 }
                (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k doc hspec hnmax
                (by rw [pushWord_capacity]; exact hcap)
                (by rw [pushWord_count_of_room s _ hroom]; omega)
            exact hloop.mono (pushWord_capacity s _)
        · rw [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · rw [if_pos h5]
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · rw [if_pos h6]
              exact limOut_room
            · rw [if_neg h6]
              have hguard : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true :=
                (pushWord_spec s _).1.mpr hroom
              rw [if_pos hguard]
              have hloop : RoomOut (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1
                  (arrayLoopFull f { base := i.base, depth := i.depth + 1 }
                    (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k) :=
                arrayLoop_room f { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k doc hspec hnmax
                  (by rw [pushWord_capacity]; exact hcap)
                  (by rw [pushWord_count_of_room s _ hroom]; omega)
              exact hloop.mono (pushWord_capacity s _)
          · rw [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · rw [if_pos h8]
              exact stringCore_room_lt i.base i.p (ModelFull.epAt i.base i.k) (i.k + 1) s
                (by omega) hroom
            · rw [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · rw [if_pos h9]
                rw [if_pos hroom]
                exact scalarFull_room i s hcnt hroom
              · rw [if_neg h9]
                exact invOut_room

/-- A container loop frame at entry index `k`. -/
theorem objectLoop_room : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat)
    (doc : List Nat),
    i.base.ep = entryArray doc i.base.n →
    i.base.n ≤ Limits.default.maxInput →
    Limits.default.maxTokens ≤ s.capacity →
    s.count ≤ k →
    RoomOut s (objectLoopFull f i s k)
  | 0, i, s, k, doc, _, _, _, _ => by
      simp only [objectLoopFull]
      exact invOut_room
  | f + 1, i, s, k, doc, hspec, hnmax, hcap, hcnt => by
      simp only [objectLoopFull]
      by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
      · rw [if_pos h1]
        exact invOut_room
      · rw [if_neg h1]
        have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
        have hklt : k < i.base.n := epAt_lt_of_lt hspec hpn
        have hroom : s.count < s.capacity :=
          count_lt_capacity s hnmax hcap hklt hcnt
        by_cases h2 : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x7D
        · rw [if_pos h2]
          have hguard : (pushWord s (packedWord TAG_CLOSE_OBJECT (ModelFull.epAt i.base k)
              (ModelFull.epAt i.base k + 1))).2 = true :=
            (pushWord_spec s _).1.mpr hroom
          rw [if_pos hguard]
          exact okOut_room (by rw [pushWord_count_of_room s _ hroom]; omega)
            (pushWord_capacity s _)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD (ModelFull.epAt i.base k) 0 ≠ 0x22
          · rw [if_pos h4]
            exact invOut_room
          · rw [if_neg h4]
            exact objectKey_room f i s (k + 1) (ModelFull.epAt i.base k) doc hspec hnmax
              hcap (by omega)

/-- One object member frame at entry index `k`: key, colon, value, after. -/
theorem objectKey_room : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k quote : Nat)
    (doc : List Nat),
    i.base.ep = entryArray doc i.base.n →
    i.base.n ≤ Limits.default.maxInput →
    Limits.default.maxTokens ≤ s.capacity →
    s.count < k →
    RoomOut s (objectKeyFull f i s k quote)
  | 0, i, s, k, quote, doc, _, _, _, _ => by
      simp only [objectKeyFull]
      exact invOut_room
  | f + 1, i, s, k, quote, doc, hspec, hnmax, hcap, hcnt => by
      simp only [objectKeyFull]
      generalize hrb : stringCoreFull i.base quote (ModelFull.epAt i.base k) k s = rb
      by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
      · rw [if_pos h1]
        exact invOut_room
      · rw [if_neg h1]
        have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
        have hklt : k < i.base.n := epAt_lt_of_lt hspec hpn
        have hroom : s.count < s.capacity :=
          count_lt_capacity s hnmax hcap hklt (by omega)
        have hrbroom : RoomOut s rb := by
          rw [← hrb]
          exact stringCore_room_lt i.base quote (ModelFull.epAt i.base k) k s hcnt hroom
        have hrbk : rb.k = k := by
          rw [← hrb]
          exact stringCore_k i.base quote (ModelFull.epAt i.base k) k s
        by_cases h2 : rb.res = .ok
        · rw [if_pos h2]
          have hcntrb : rb.state.count ≤ k := by
            rw [← hrbk]
            exact hrbroom.okCount h2
          generalize hcp : ModelFull.epAt i.base (k + 1) = cp
          by_cases h3 : i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A
          · rw [if_pos h3]
            exact ⟨(fun h => by cases h), (fun hok => by cases hok), hrbroom.cap⟩
          · rw [if_neg h3]
            have hcpn : cp < i.base.n := by
              have : ¬ i.base.n ≤ cp := fun hh => h3 (Or.inl hh)
              omega
            have hk1lt : k + 1 < i.base.n :=
              epAt_lt_of_lt hspec (by rw [hcp]; exact hcpn)
            have hcaprb : Limits.default.maxTokens ≤ rb.state.capacity := by
              rw [hrbroom.cap]
              exact hcap
            have hroom2 : rb.state.count < rb.state.capacity :=
              count_lt_capacity rb.state hnmax hcaprb hk1lt (by omega)
            have hguard2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true :=
              (pushWord_spec rb.state _).1.mpr hroom2
            rw [if_pos hguard2]
            generalize hs2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 = s2
            generalize hvi : ({ base := i.base, p := ModelFull.epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := ModelFull.epAt i.base (k + 3) } : ValueInput) = vi
            generalize hrv : valueAtFull f vi s2 = rv
            have hcaps2 : Limits.default.maxTokens ≤ s2.capacity := by
              rw [← hs2, pushWord_capacity, hrbroom.cap]
              exact hcap
            have hcntv : s2.count < k + 3 := by
              rw [← hs2, pushWord_count_of_room rb.state _ hroom2]
              omega
            have hvr : RoomOut s2 rv := by
              rw [← hrv, ← hvi]
              exact valueAt_room f { base := i.base, p := ModelFull.epAt i.base (k + 2), depth := i.depth, k := k + 3, ip := ModelFull.epAt i.base (k + 3) } s2 doc
                hspec hnmax hcaps2 (by show (1 : Nat) ≤ k + 3; omega) (epAt_congr (show k + 2 = k + 3 - 1 by omega)) hcntv
            by_cases h5 : rv.res = .ok
            · rw [if_pos h5]
              have hcnt_after : rv.state.count ≤ rv.k := hvr.okCount h5
              have hcap_after : Limits.default.maxTokens ≤ rv.state.capacity := by
                rw [hvr.cap]
                exact hcaps2
              have hafter := objectAfter_room f i rv.state rv.k doc hspec hnmax
                hcap_after hcnt_after
              exact hafter.mono (by rw [hvr.cap, ← hs2, pushWord_capacity, hrbroom.cap])
            · rw [if_neg h5]
              exact hvr.mono (by rw [← hs2, pushWord_capacity, hrbroom.cap])
        · rw [if_neg h2]
          exact hrbroom

/-- The object frame's after-value at entry index `k`. -/
theorem objectAfter_room : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat)
    (doc : List Nat),
    i.base.ep = entryArray doc i.base.n →
    i.base.n ≤ Limits.default.maxInput →
    Limits.default.maxTokens ≤ s.capacity →
    s.count ≤ k →
    RoomOut s (objectAfterFull f i s k)
  | 0, i, s, k, doc, _, _, _, _ => by
      simp only [objectAfterFull]
      exact invOut_room
  | f + 1, i, s, k, doc, hspec, hnmax, hcap, hcnt => by
      simp only [objectAfterFull]
      generalize ha : ModelFull.epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1]
        exact invOut_room
      · rw [if_neg h1]
        have han : a < i.base.n := Nat.lt_of_not_le h1
        have hklt : k < i.base.n := epAt_lt_of_lt hspec (by rw [ha]; exact han)
        have hroom : s.count < s.capacity :=
          count_lt_capacity s hnmax hcap hklt hcnt
        by_cases h2 : s.doc.getD a 0 = 0x7D
        · rw [if_pos h2]
          have hguard : (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true :=
            (pushWord_spec s _).1.mpr hroom
          rw [if_pos hguard]
          exact okOut_room (by rw [pushWord_count_of_room s _ hroom]; omega)
            (pushWord_capacity s _)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4]
            exact invOut_room
          · rw [if_neg h4]
            have hguard : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true :=
              (pushWord_spec s _).1.mpr hroom
            rw [if_pos hguard]
            generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
            generalize hpk : ModelFull.epAt i.base (k + 1) = pk
            by_cases h6 : i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22
            · rw [if_pos h6]
              exact ⟨(fun h => by cases h), (fun hok => by cases hok),
                by
                  show s2.capacity = s.capacity
                  rw [← hs2]
                  exact pushWord_capacity s _⟩
            · rw [if_neg h6]
              have hcap2 : Limits.default.maxTokens ≤ s2.capacity := by
                rw [← hs2, pushWord_capacity]
                exact hcap
              have hcnt2 : s2.count < k + 2 := by
                rw [← hs2, pushWord_count_of_room s _ hroom]
                omega
              exact (objectKey_room f i s2 (k + 2) pk doc hspec hnmax hcap2 hcnt2).mono
                (by rw [← hs2, pushWord_capacity])

/-- An array loop frame at entry index `k`. -/
theorem arrayLoop_room : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat)
    (doc : List Nat),
    i.base.ep = entryArray doc i.base.n →
    i.base.n ≤ Limits.default.maxInput →
    Limits.default.maxTokens ≤ s.capacity →
    s.count ≤ k →
    RoomOut s (arrayLoopFull f i s k)
  | 0, i, s, k, doc, _, _, _, _ => by
      simp only [arrayLoopFull]
      exact invOut_room
  | f + 1, i, s, k, doc, hspec, hnmax, hcap, hcnt => by
      simp only [arrayLoopFull]
      generalize hp : ModelFull.epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · rw [if_pos h1]
        exact invOut_room
      · rw [if_neg h1]
        have hpn : p < i.base.n := Nat.lt_of_not_le h1
        have hklt : k < i.base.n := epAt_lt_of_lt hspec (by rw [hp]; exact hpn)
        have hroom : s.count < s.capacity :=
          count_lt_capacity s hnmax hcap hklt hcnt
        by_cases h2 : s.doc.getD p 0 = 0x5D
        · rw [if_pos h2]
          have hguard : (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true :=
            (pushWord_spec s _).1.mpr hroom
          rw [if_pos hguard]
          exact okOut_room (by rw [pushWord_count_of_room s _ hroom]; omega)
            (pushWord_capacity s _)
        · rw [if_neg h2]
          generalize hvi : ({ base := i.base, p := p, depth := i.depth, k := k + 1, ip := ModelFull.epAt i.base (k + 1) } : ValueInput) = vi
          generalize hrv : valueAtFull f vi s = rv
          have hcntv : s.count < k + 1 := by omega
          have hvr : RoomOut s rv := by
            rw [← hrv, ← hvi]
            exact valueAt_room f { base := i.base, p := p, depth := i.depth, k := k + 1, ip := ModelFull.epAt i.base (k + 1) } s doc hspec hnmax hcap (by show (1 : Nat) ≤ k + 1; omega)
              (by rw [← hp]; exact epAt_congr (show k = k + 1 - 1 by omega)) hcntv
          by_cases h4 : rv.res = .ok
          · rw [if_pos h4]
            have hcnt_after : rv.state.count ≤ rv.k := hvr.okCount h4
            have hcap_after : Limits.default.maxTokens ≤ rv.state.capacity := by
              rw [hvr.cap]
              exact hcap
            have hafter := arrayAfter_room f i rv.state rv.k doc hspec hnmax
              hcap_after hcnt_after
            exact hafter.mono hvr.cap
          · rw [if_neg h4]
            exact hvr

/-- The array frame's after-value at entry index `k`. -/
theorem arrayAfter_room : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat)
    (doc : List Nat),
    i.base.ep = entryArray doc i.base.n →
    i.base.n ≤ Limits.default.maxInput →
    Limits.default.maxTokens ≤ s.capacity →
    s.count ≤ k →
    RoomOut s (arrayAfterFull f i s k)
  | 0, i, s, k, doc, _, _, _, _ => by
      simp only [arrayAfterFull]
      exact invOut_room
  | f + 1, i, s, k, doc, hspec, hnmax, hcap, hcnt => by
      simp only [arrayAfterFull]
      generalize ha : ModelFull.epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · rw [if_pos h1]
        exact invOut_room
      · rw [if_neg h1]
        have han : a < i.base.n := Nat.lt_of_not_le h1
        have hklt : k < i.base.n := epAt_lt_of_lt hspec (by rw [ha]; exact han)
        have hroom : s.count < s.capacity :=
          count_lt_capacity s hnmax hcap hklt hcnt
        by_cases h2 : s.doc.getD a 0 = 0x5D
        · rw [if_pos h2]
          have hguard : (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true :=
            (pushWord_spec s _).1.mpr hroom
          rw [if_pos hguard]
          exact okOut_room (by rw [pushWord_count_of_room s _ hroom]; omega)
            (pushWord_capacity s _)
        · rw [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · rw [if_pos h4]
            exact invOut_room
          · rw [if_neg h4]
            have hguard : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true :=
              (pushWord_spec s _).1.mpr hroom
            rw [if_pos hguard]
            generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
            generalize hvi : ({ base := i.base, p := ModelFull.epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := ModelFull.epAt i.base (k + 2) } : ValueInput) = vi
            generalize hrv : valueAtFull f vi s2 = rv
            have hcaps2 : Limits.default.maxTokens ≤ s2.capacity := by
              rw [← hs2, pushWord_capacity]
              exact hcap
            have hcntv : s2.count < k + 2 := by
              rw [← hs2, pushWord_count_of_room s _ hroom]
              omega
            have hvr : RoomOut s2 rv := by
              rw [← hrv, ← hvi]
              exact valueAt_room f { base := i.base, p := ModelFull.epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := ModelFull.epAt i.base (k + 2) } s2 doc
                hspec hnmax hcaps2 (by show (1 : Nat) ≤ k + 2; omega) (epAt_congr (show k + 1 = k + 2 - 1 by omega)) hcntv
            by_cases h6 : rv.res = .ok
            · rw [if_pos h6]
              have hcnt_after : rv.state.count ≤ rv.k := hvr.okCount h6
              have hcap_after : Limits.default.maxTokens ≤ rv.state.capacity := by
                rw [hvr.cap]
                exact hcaps2
              have hafter := arrayAfter_room f i rv.state rv.k doc hspec hnmax
                hcap_after hcnt_after
              exact hafter.mono (by rw [hvr.cap, ← hs2, pushWord_capacity])
            · rw [if_neg h6]
              exact hvr.mono (by rw [← hs2, pushWord_capacity])
end

/-! ## The staged dispatch and the root -/

theorem parseValueAt_room_zero (i : EntryInput) (s : PhaseState) (doc : List Nat)
    (hspec : i.base.ep = entryArray doc i.base.n)
    (hnmax : i.base.n ≤ Limits.default.maxInput)
    (hcap : Limits.default.maxTokens ≤ s.capacity) (hcount : s.count = 0) :
    RoomOut s (parseValueAtFull { base := i.base, depth := 0, k := 0 } s) := by
  simp only [parseValueAtFull]
  by_cases h : 0 + 1 < i.base.ep.length ∧ ModelFull.epAt i.base (0 + 1) ≤ i.base.n ∧
      (ModelFull.epAt i.base 0 < ModelFull.epAt i.base (0 + 1) ∨
        i.base.n ≤ ModelFull.epAt i.base 0)
  · rw [if_pos h]
    exact valueAt_room (machineFuel i.base)
      { base := i.base, p := ModelFull.epAt i.base 0, depth := 0, k := 0 + 1, ip := ModelFull.epAt i.base (0 + 1) } s doc hspec hnmax hcap (by show (1 : Nat) ≤ 0 + 1; omega)
      (epAt_congr (show 0 = 0 + 1 - 1 by omega)) (by rw [hcount]; show (0 : Nat) < 0 + 1; omega)
  · rw [if_neg h]
    exact invOut_room

/-- The covered domain never pushes past the tape capacity, so the model's walk
never aborts. -/
theorem abort_free {i : EntryInput} {s : PhaseState} (h : CoveredPre i s) :
    (walkFull i s).res ≠ .aborted := by
  intro hab
  have hspec : i.base.ep = entryArray s.doc i.base.n := h.2.2.2.2.2.1
  have hnmax : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  have hcap : Limits.default.maxTokens ≤ s.capacity := h.2.2.2.2.2.2.2.2.1
  have hcount : s.count = 0 := h.1.2.2.1
  have hroom := parseValueAt_room_zero i s s.doc hspec hnmax hcap hcount
  simp only [walkFull, rootCheck] at hab
  by_cases hr : (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).res = .ok
  · rw [if_pos hr] at hab
    by_cases hn : ModelFull.epAt i.base (parseValueAtFull { base := i.base, depth := 0, k := 0 } s).k <
        i.base.n
    · rw [if_pos hn] at hab
      exact absurd hab (by intro hh; cases hh)
    · rw [if_neg hn] at hab
      exact absurd hab (by intro hh; cases hh)
  · rw [if_neg hr] at hab
    exact hroom.noAbort hab

end Zjson.ParserProof.ReferenceFull

#print axioms Zjson.ParserProof.ReferenceFull.epAt_lt_index
#print axioms Zjson.ParserProof.ReferenceFull.epAt_lt_of_lt
#print axioms Zjson.ParserProof.ReferenceFull.epAt_congr
#print axioms Zjson.ParserProof.ReferenceFull.count_lt_capacity
#print axioms Zjson.ParserProof.ReferenceFull.pushWord_capacity
#print axioms Zjson.ParserProof.ReferenceFull.pushWord_count_of_room
#print axioms Zjson.ParserProof.ReferenceFull.RoomOut.mono
#print axioms Zjson.ParserProof.ReferenceFull.invOut_room
#print axioms Zjson.ParserProof.ReferenceFull.limOut_room
#print axioms Zjson.ParserProof.ReferenceFull.okOut_room
#print axioms Zjson.ParserProof.ReferenceFull.stringCore_k
#print axioms Zjson.ParserProof.ReferenceFull.stringCore_room_lt
#print axioms Zjson.ParserProof.ReferenceFull.scalarFull_room
#print axioms Zjson.ParserProof.ReferenceFull.valueAt_room
#print axioms Zjson.ParserProof.ReferenceFull.objectLoop_room
#print axioms Zjson.ParserProof.ReferenceFull.objectKey_room
#print axioms Zjson.ParserProof.ReferenceFull.objectAfter_room
#print axioms Zjson.ParserProof.ReferenceFull.arrayLoop_room
#print axioms Zjson.ParserProof.ReferenceFull.arrayAfter_room
#print axioms Zjson.ParserProof.ReferenceFull.parseValueAt_room_zero
#print axioms Zjson.ParserProof.ReferenceFull.abort_free
