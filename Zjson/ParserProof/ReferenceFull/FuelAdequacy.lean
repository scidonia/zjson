/-
# Fuel adequacy for the full walk

The six walk frames (`valueAtFull`, `objectLoopFull`, `objectKeyFull`,
`objectAfterFull`, `arrayLoopFull`, `arrayAfterFull`, `ModelFull/Containers.lean:150-255`)
spend one fuel unit per step and pass one fewer unit to each recursive call.
This module fixes a per-frame fuel threshold at the entry cursor and proves
that a frame's outcome is unchanged once its fuel reaches its threshold. The
root allocation is `machineFuel base = 2 * (ep.length + 1) + 4`
(`ModelFull/Numbers.lean:63`); for `2 ≤ ep.length` it equals the pinned
value-frame threshold at the root, `machineFuel = valueFuelAt ep.length 1`, and
the covered entry array has `ep.length = n + 8`.

The threshold is a step-count bound: it is sufficient at every call site of the
six frames, and **no minimality is claimed**. The stability statement — the
outcome at the threshold equals the outcome at any larger fuel — is the formal
content of "the pinned fuel never truncates". The model carries no execution
trace, so no predicate over the zero-fuel arm is stated; the invariance form is
what a caller consumes when it unfolds a frame.

Anchors: `ModelFull/Containers.lean:150-255` (the six frames),
`ModelFull/Numbers.lean:63` (`machineFuel`),
`ModelFull/GapTrailing.lean:43-60` (`parseValueAtFull`, `rootCheck`, `walkFull`),
`ReferenceFull/Defs.lean` (`CoveredPre`), `Stage1/Defs.lean` (`entryArray`).
-/
import Zjson.ParserProof.ReferenceFull.AbortFree
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.Stage1.Defs

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.JsonSurface.Writer (packedWord)

/-! ## Fuel thresholds at the entry cursor -/

/-- The value frame's fuel threshold at entry cursor `k`. Below the staged array it
falls by two per entry (the array spine spends a value frame and a loop frame per
entry); past the array the entry read is the sentinel `n`, so the frame rejects at its
first check and the threshold is the constant 2 (the loop it calls needs one more). -/
def valueFuelAt (L k : Nat) : Nat := if k < L then 2 * (L - k) + 8 else 2

def objectLoopFuelAt (L k : Nat) : Nat := if k < L then 2 * (L - k) + 5 else 1

def objectKeyFuelAt (L k : Nat) : Nat := if k < L then 2 * (L - k) + 6 else 1

def objectAfterFuelAt (L k : Nat) : Nat := if k < L then 2 * (L - k) + 5 else 1

def arrayLoopFuelAt (L k : Nat) : Nat := if k < L then 2 * (L - k) + 7 else 1

def arrayAfterFuelAt (L k : Nat) : Nat := if k < L then 2 * (L - k) + 6 else 1

theorem valueFuelAt_pos (L k : Nat) : 1 ≤ valueFuelAt L k := by
  unfold valueFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem objectLoopFuelAt_pos (L k : Nat) : 1 ≤ objectLoopFuelAt L k := by
  unfold objectLoopFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem objectKeyFuelAt_pos (L k : Nat) : 1 ≤ objectKeyFuelAt L k := by
  unfold objectKeyFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem objectAfterFuelAt_pos (L k : Nat) : 1 ≤ objectAfterFuelAt L k := by
  unfold objectAfterFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem arrayLoopFuelAt_pos (L k : Nat) : 1 ≤ arrayLoopFuelAt L k := by
  unfold arrayLoopFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem arrayAfterFuelAt_pos (L k : Nat) : 1 ≤ arrayAfterFuelAt L k := by
  unfold arrayAfterFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem valueFuelAt_loop (L k : Nat) :
    objectLoopFuelAt L k + 1 ≤ valueFuelAt L k := by
  unfold valueFuelAt objectLoopFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

/-- The value frame may also recurse into the array loop at the same cursor, and the
array loop's threshold is two above the object loop's. -/
theorem valueFuelAt_arrayLoop (L k : Nat) :
    arrayLoopFuelAt L k + 1 ≤ valueFuelAt L k := by
  unfold valueFuelAt arrayLoopFuelAt
  by_cases h : k < L <;> simp [h] <;> omega

theorem objectLoopFuelAt_key (L k : Nat) (hk : k < L) :
    objectKeyFuelAt L (k + 1) + 1 ≤ objectLoopFuelAt L k := by
  unfold objectKeyFuelAt objectLoopFuelAt
  by_cases h : k + 1 < L <;> simp [hk, h] <;> omega

theorem objectKeyFuelAt_value (L k : Nat) (hk : k < L) :
    valueFuelAt L (k + 3) + 1 ≤ objectKeyFuelAt L k := by
  unfold valueFuelAt objectKeyFuelAt
  by_cases h : k + 3 < L <;> simp [hk, h] <;> omega

theorem objectKeyFuelAt_after (L k j : Nat) (hk : k < L) (hj : k + 3 ≤ j) :
    objectAfterFuelAt L j + 1 ≤ objectKeyFuelAt L k := by
  unfold objectAfterFuelAt objectKeyFuelAt
  by_cases h : j < L <;> simp [hk, h] <;> omega

theorem objectAfterFuelAt_key (L k : Nat) (hk : k < L) :
    objectKeyFuelAt L (k + 2) + 1 ≤ objectAfterFuelAt L k := by
  unfold objectKeyFuelAt objectAfterFuelAt
  by_cases h : k + 2 < L <;> simp [hk, h] <;> omega

theorem arrayLoopFuelAt_value (L k : Nat) (hk : k < L) :
    valueFuelAt L (k + 1) + 1 ≤ arrayLoopFuelAt L k := by
  unfold valueFuelAt arrayLoopFuelAt
  by_cases h : k + 1 < L <;> simp [hk, h] <;> omega

theorem arrayLoopFuelAt_after (L k j : Nat) (hk : k < L) (hj : k + 1 ≤ j) :
    arrayAfterFuelAt L j + 1 ≤ arrayLoopFuelAt L k := by
  unfold arrayAfterFuelAt arrayLoopFuelAt
  by_cases h : j < L <;> simp [hk, h] <;> omega

theorem arrayAfterFuelAt_value (L k : Nat) (hk : k < L) :
    valueFuelAt L (k + 2) + 1 ≤ arrayAfterFuelAt L k := by
  unfold valueFuelAt arrayAfterFuelAt
  by_cases h : k + 2 < L <;> simp [hk, h] <;> omega

theorem arrayAfterFuelAt_after (L k j : Nat) (hk : k < L) (hj : k + 2 ≤ j) :
    arrayAfterFuelAt L j + 1 ≤ arrayAfterFuelAt L k := by
  unfold arrayAfterFuelAt
  by_cases h : j < L <;> simp [hk, h] <;> omega

theorem machineFuel_ge_valueFuelAt (base : PhaseInput) (k : Nat) :
    valueFuelAt base.ep.length (k + 1) ≤ machineFuel base := by
  unfold valueFuelAt machineFuel
  by_cases h : k + 1 < base.ep.length <;> simp [h] <;> omega

theorem machineFuel_eq_valueFuelAt_one (base : PhaseInput) (h : 2 ≤ base.ep.length) :
    machineFuel base = valueFuelAt base.ep.length 1 := by
  unfold machineFuel valueFuelAt
  have h1 : 1 < base.ep.length := by omega
  simp [h1]
  omega

theorem lt_epLen_of_epAt_lt {base : PhaseInput} {k : Nat}
    (h : epAt base k < base.n) : k < base.ep.length := by
  by_cases hk : k < base.ep.length
  · exact hk
  · have hge : base.ep.length ≤ k := Nat.le_of_not_lt hk
    rw [epAt_of_ge hge] at h
    omega

/-- The scalar frame leaves the cursor unchanged in both arms. -/
theorem scalarFull_k (i : ValueInput) (s : PhaseState) :
    (scalarFull i s).k = i.k := by
  unfold scalarFull
  split
  · cases scalarAtRun { base := i.base, p := i.p, ip := i.ip, k := i.k } s <;> rfl
  · rfl

/-! ## Exit-cursor monotonicity -/

mutual
theorem valueAt_k_ge : ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
    i.k ≤ (valueAtFull f i s).k
  | 0, i, s => by
      simp [valueAtFull, invOut]
  | f + 1, i, s => by
      simp only [valueAtFull]
      by_cases h1 : i.base.n ≤ i.p
      · simp only [if_pos h1]; simp [invOut]
      · simp only [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · simp only [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · simp only [if_pos h3]; simp [limOut]
          · simp only [if_neg h3]
            by_cases hg : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · simp only [if_pos hg]
              exact objectLoop_k_ge f { base := i.base, depth := i.depth + 1 }
                (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k
            · simp only [if_neg hg]; simp [abortOut]
        · simp only [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · simp only [if_pos h5]
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · simp only [if_pos h6]; simp [limOut]
            · simp only [if_neg h6]
              by_cases hg : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · simp only [if_pos hg]
                exact arrayLoop_k_ge f { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k
              · simp only [if_neg hg]; simp [abortOut]
          · simp only [if_neg h5]
            by_cases h8 : s.doc.getD i.p 0 = 0x22
            · simp only [if_pos h8]
              rw [stringCore_k]
              omega
            · simp only [if_neg h8]
              by_cases h9 : scalarStart (s.doc.getD i.p 0) = true
              · simp only [if_pos h9]
                by_cases hg : s.count < s.capacity
                · simp only [if_pos hg]; rw [scalarFull_k]; omega
                · simp only [if_neg hg]; simp [abortOut]
              · simp only [if_neg h9]; simp [invOut]

theorem objectLoop_k_ge : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    k ≤ (objectLoopFull f i s k).k
  | 0, i, s, k => by
      simp [objectLoopFull, invOut]
  | f + 1, i, s, k => by
      simp only [objectLoopFull]
      generalize hp : epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · simp only [if_pos h1]; simp [invOut]
      · simp only [if_neg h1]
        by_cases h2 : s.doc.getD p 0 = 0x7D
        · simp only [if_pos h2]
          by_cases hg : (pushWord s (packedWord TAG_CLOSE_OBJECT p (p + 1))).2 = true
          · simp only [if_pos hg]; simp [okOut]
          · simp only [if_neg hg]; simp [abortOut]
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD p 0 ≠ 0x22
          · simp only [if_pos h4]; simp [invOut]
          · simp only [if_neg h4]
            exact Nat.le_trans (Nat.le_succ k) (objectKey_k_ge f i s (k + 1) p)

theorem objectKey_k_ge : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k quote : Nat), k ≤ (objectKeyFull f i s k quote).k
  | 0, i, s, k, quote => by
      simp [objectKeyFull, invOut]
  | f + 1, i, s, k, quote => by
      simp only [objectKeyFull]
      generalize hrb : stringCoreFull i.base quote (epAt i.base k) k s = rb
      generalize hcp : epAt i.base (k + 1) = cp
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1]; simp [invOut]
      · simp only [if_neg h1]
        have hrbk : rb.k = k := by
          rw [← hrb]
          exact stringCore_k i.base quote (epAt i.base k) k s
        by_cases h2 : rb.res = .ok
        · simp only [if_pos h2]
          by_cases h3 : i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A
          · simp only [if_pos h3, invOut]; omega
          · simp only [if_neg h3]
            by_cases hg : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true
            · simp only [if_pos hg]
              generalize hs2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 = s2
              generalize hvi : (⟨i.base, epAt i.base (k + 2), i.depth, k + 3,
                epAt i.base (k + 3)⟩ : ValueInput) = vi
              generalize hrv : valueAtFull f vi s2 = rv
              by_cases h5 : rv.res = .ok
              · simp only [if_pos h5]
                have hle : k + 3 ≤ rv.k := by
                  have hvk : vi.k ≤ (valueAtFull f vi s2).k := valueAt_k_ge f vi s2
                  rw [hrv] at hvk
                  have hvik : vi.k = k + 3 := by simp only [← hvi]
                  omega
                exact Nat.le_trans (by omega) (objectAfter_k_ge f i rv.state rv.k)
              · simp only [if_neg h5]
                have hvk : vi.k ≤ (valueAtFull f vi s2).k := valueAt_k_ge f vi s2
                rw [hrv] at hvk
                have hvik : vi.k = k + 3 := by simp only [← hvi]
                omega
            · simp only [if_neg hg, abortOut]; omega
        · simp only [if_neg h2]; omega

theorem objectAfter_k_ge : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    k ≤ (objectAfterFull f i s k).k
  | 0, i, s, k => by
      simp [objectAfterFull, invOut]
  | f + 1, i, s, k => by
      simp only [objectAfterFull]
      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · simp only [if_pos h1]; simp [invOut]
      · simp only [if_neg h1]
        by_cases h2 : s.doc.getD a 0 = 0x7D
        · simp only [if_pos h2]
          by_cases hg : (pushWord s (packedWord TAG_CLOSE_OBJECT a (a + 1))).2 = true
          · simp only [if_pos hg]; simp [okOut]
          · simp only [if_neg hg]; simp [abortOut]
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · simp only [if_pos h4]; simp [invOut]
          · simp only [if_neg h4]
            by_cases hg : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · simp only [if_pos hg]
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              generalize hpk : epAt i.base (k + 1) = pk
              by_cases h6 : i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22
              · simp only [if_pos h6]; simp [invOut]
              · simp only [if_neg h6]
                exact Nat.le_trans (by omega) (objectKey_k_ge f i s2 (k + 2) pk)
            · simp only [if_neg hg]; simp [abortOut]

theorem arrayLoop_k_ge : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    k ≤ (arrayLoopFull f i s k).k
  | 0, i, s, k => by
      simp [arrayLoopFull, invOut]
  | f + 1, i, s, k => by
      simp only [arrayLoopFull]
      generalize hp : epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · simp only [if_pos h1]; simp [invOut]
      · simp only [if_neg h1]
        by_cases h2 : s.doc.getD p 0 = 0x5D
        · simp only [if_pos h2]
          by_cases hg : (pushWord s (packedWord TAG_CLOSE_ARRAY p (p + 1))).2 = true
          · simp only [if_pos hg]; simp [okOut]
          · simp only [if_neg hg]; simp [abortOut]
        · simp only [if_neg h2]
          generalize hvi : (⟨i.base, p, i.depth, k + 1,
            epAt i.base (k + 1)⟩ : ValueInput) = vi
          generalize hrv : valueAtFull f vi s = rv
          by_cases h4 : rv.res = .ok
          · simp only [if_pos h4]
            have hle : k + 1 ≤ rv.k := by
              have hvk : vi.k ≤ (valueAtFull f vi s).k := valueAt_k_ge f vi s
              rw [hrv] at hvk
              have hvik : vi.k = k + 1 := by simp only [← hvi]
              omega
            exact Nat.le_trans (by omega) (arrayAfter_k_ge f i rv.state rv.k)
          · simp only [if_neg h4]
            have hvk : vi.k ≤ (valueAtFull f vi s).k := valueAt_k_ge f vi s
            rw [hrv] at hvk
            have hvik : vi.k = k + 1 := by simp only [← hvi]
            omega

theorem arrayAfter_k_ge : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat),
    k ≤ (arrayAfterFull f i s k).k
  | 0, i, s, k => by
      simp [arrayAfterFull, invOut]
  | f + 1, i, s, k => by
      simp only [arrayAfterFull]
      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · simp only [if_pos h1]; simp [invOut]
      · simp only [if_neg h1]
        by_cases h2 : s.doc.getD a 0 = 0x5D
        · simp only [if_pos h2]
          by_cases hg : (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true
          · simp only [if_pos hg]; simp [okOut]
          · simp only [if_neg hg]; simp [abortOut]
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · simp only [if_pos h4]; simp [invOut]
          · simp only [if_neg h4]
            by_cases hg : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · simp only [if_pos hg]
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              generalize hvi : (⟨i.base, epAt i.base (k + 1), i.depth, k + 2,
                epAt i.base (k + 2)⟩ : ValueInput) = vi
              generalize hrv : valueAtFull f vi s2 = rv
              by_cases h5 : rv.res = .ok
              · simp only [if_pos h5]
                have hle : k + 2 ≤ rv.k := by
                  have hvk : vi.k ≤ (valueAtFull f vi s2).k := valueAt_k_ge f vi s2
                  rw [hrv] at hvk
                  have hvik : vi.k = k + 2 := by simp only [← hvi]
                  omega
                exact Nat.le_trans (by omega) (arrayAfter_k_ge f i rv.state rv.k)
              · simp only [if_neg h5]
                have hvk : vi.k ≤ (valueAtFull f vi s2).k := valueAt_k_ge f vi s2
                rw [hrv] at hvk
                have hvik : vi.k = k + 2 := by simp only [← hvi]
                omega
            · simp only [if_neg hg]; simp [abortOut]
end

/-- One unfolding of the array frame's after-value at fuel `g + 1`, with the recursive
calls left at fuel `g`. Its body is the `arrayAfterFull` equation body, so the equation
below holds definitionally. -/
private def arrayAfterStep (g : Nat) (i : ContainerInput) (s : PhaseState) (k : Nat) :
    FullOut :=
  let a := epAt i.base k
  if i.base.n ≤ a then invOut s k .expectedComma a
  else if s.doc.getD a 0 = 0x5D then
    if (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).2 = true then
      okOut (pushWord s (packedWord TAG_CLOSE_ARRAY a (a + 1))).1 (k + 1)
    else abortOut s (k + 1) (a + 1) a
  else if s.doc.getD a 0 ≠ 0x2C then invOut s k .expectedComma a
  else if (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true then
    let s2 := (pushWord s (packedWord TAG_COMMA a (a + 1))).1
    let vi : ValueInput := { base := i.base, p := epAt i.base (k + 1), depth := i.depth, k := k + 2, ip := epAt i.base (k + 2) }
    let rv := valueAtFull g vi s2
    if rv.res = .ok then arrayAfterFull g i rv.state rv.k else rv
  else abortOut s (k + 1) (a + 1) a

private theorem arrayAfterFull_succ_eq (g : Nat) (i : ContainerInput) (s : PhaseState)
    (k : Nat) : arrayAfterFull (g + 1) i s k = arrayAfterStep g i s k := by
  simp only [arrayAfterFull, arrayAfterStep]

/-! ## Stability above the threshold -/

mutual
theorem valueAt_fuel_stable : ∀ (f : Nat) (i : ValueInput) (s : PhaseState),
    valueFuelAt i.base.ep.length i.k ≤ f →
    valueAtFull f i s = valueAtFull (f + 1) i s
  | 0, i, s, h => by
      have := valueFuelAt_pos i.base.ep.length i.k
      omega
  | f + 1, i, s, h => by
      simp only [valueAtFull]
      by_cases h1 : i.base.n ≤ i.p
      · simp only [if_pos h1] <;> rfl
      · simp only [if_neg h1]
        by_cases h2 : s.doc.getD i.p 0 = 0x7B
        · simp only [if_pos h2]
          by_cases h3 : i.depth ≥ i.base.depthLimit
          · simp only [if_pos h3] <;> rfl
          · simp only [if_neg h3]
            by_cases hg : (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).2 = true
            · simp only [if_pos hg]
              exact objectLoop_fuel_stable f { base := i.base, depth := i.depth + 1 }
                (pushWord s (packedWord TAG_OPEN_OBJECT i.p (i.p + 1))).1 i.k
                (by
                  show objectLoopFuelAt i.base.ep.length i.k ≤ f
                  have := valueFuelAt_loop i.base.ep.length i.k
                  omega)
            · simp only [if_neg hg] <;> rfl
        · simp only [if_neg h2]
          by_cases h5 : s.doc.getD i.p 0 = 0x5B
          · simp only [if_pos h5]
            by_cases h6 : i.depth ≥ i.base.depthLimit
            · simp only [if_pos h6] <;> rfl
            · simp only [if_neg h6]
              by_cases hg : (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).2 = true
              · simp only [if_pos hg]
                exact arrayLoop_fuel_stable f { base := i.base, depth := i.depth + 1 }
                  (pushWord s (packedWord TAG_OPEN_ARRAY i.p (i.p + 1))).1 i.k
                  (by
                    show arrayLoopFuelAt i.base.ep.length i.k ≤ f
                    have := valueFuelAt_arrayLoop i.base.ep.length i.k
                    omega)
              · simp only [if_neg hg] <;> rfl
          · simp only [if_neg h5]

theorem objectLoop_fuel_stable : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k : Nat), objectLoopFuelAt i.base.ep.length k ≤ f →
    objectLoopFull f i s k = objectLoopFull (f + 1) i s k
  | 0, i, s, k, h => by
      have := objectLoopFuelAt_pos i.base.ep.length k
      omega
  | f + 1, i, s, k, h => by
      simp only [objectLoopFull]
      generalize hp : epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · simp only [if_pos h1] <;> rfl
      · simp only [if_neg h1]
        have hkL : k < i.base.ep.length :=
          lt_epLen_of_epAt_lt (by rw [hp]; exact Nat.lt_of_not_le h1)
        by_cases h2 : s.doc.getD p 0 = 0x7D
        · simp only [if_pos h2]
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD p 0 ≠ 0x22
          · simp only [if_pos h4] <;> rfl
          · simp only [if_neg h4]
            exact objectKey_fuel_stable f i s (k + 1) p (by
              have := objectLoopFuelAt_key i.base.ep.length k hkL
              omega)

theorem objectKey_fuel_stable : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k quote : Nat), objectKeyFuelAt i.base.ep.length k ≤ f →
    objectKeyFull f i s k quote = objectKeyFull (f + 1) i s k quote
  | 0, i, s, k, quote, h => by
      have := objectKeyFuelAt_pos i.base.ep.length k
      omega
  | f + 1, i, s, k, quote, h => by
      simp only [objectKeyFull]
      generalize hrb : stringCoreFull i.base quote (epAt i.base k) k s = rb
      generalize hcp : epAt i.base (k + 1) = cp
      by_cases h1 : i.base.n ≤ epAt i.base k
      · simp only [if_pos h1] <;> rfl
      · simp only [if_neg h1]
        have hkL : k < i.base.ep.length :=
          lt_epLen_of_epAt_lt (Nat.lt_of_not_le h1)
        by_cases h2 : rb.res = .ok
        · simp only [if_pos h2]
          by_cases h3 : i.base.n ≤ cp ∨ s.doc.getD cp 0 ≠ 0x3A
          · simp only [if_pos h3] <;> rfl
          · simp only [if_neg h3]
            by_cases hg : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).2 = true
            · simp only [if_pos hg]
              generalize hs2 : (pushWord rb.state (packedWord TAG_COLON cp (cp + 1))).1 = s2
              generalize hvi : (⟨i.base, epAt i.base (k + 2), i.depth, k + 3,
                epAt i.base (k + 3)⟩ : ValueInput) = vi
              have hval : valueFuelAt vi.base.ep.length vi.k ≤ f := by
                have hrec : valueFuelAt vi.base.ep.length vi.k
                    = valueFuelAt i.base.ep.length (k + 3) := by simp only [← hvi]
                rw [hrec]
                have := objectKeyFuelAt_value i.base.ep.length k hkL
                omega
              have hrv_eq : valueAtFull f vi s2 = valueAtFull (f + 1) vi s2 :=
                valueAt_fuel_stable f vi s2 hval
              simp only [hrv_eq]
              by_cases h5 : (valueAtFull (f + 1) vi s2).res = .ok
              · simp only [if_pos h5]
                have hafter : objectAfterFuelAt i.base.ep.length
                    (valueAtFull (f + 1) vi s2).k ≤ f := by
                  have hge : vi.k ≤ (valueAtFull (f + 1) vi s2).k :=
                    valueAt_k_ge (f + 1) vi s2
                  have hvik : vi.k = k + 3 := by simp only [← hvi]
                  have hkey := objectKeyFuelAt_after i.base.ep.length k
                    (valueAtFull (f + 1) vi s2).k hkL (by omega)
                  omega
                exact objectAfter_fuel_stable f i (valueAtFull (f + 1) vi s2).state
                  (valueAtFull (f + 1) vi s2).k hafter
              · simp only [if_neg h5] <;> rfl
            · simp only [if_neg hg] <;> rfl
        · simp only [if_neg h2] <;> rfl

theorem objectAfter_fuel_stable : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k : Nat), objectAfterFuelAt i.base.ep.length k ≤ f →
    objectAfterFull f i s k = objectAfterFull (f + 1) i s k
  | 0, i, s, k, h => by
      have := objectAfterFuelAt_pos i.base.ep.length k
      omega
  | f + 1, i, s, k, h => by
      simp only [objectAfterFull]
      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · simp only [if_pos h1] <;> rfl
      · simp only [if_neg h1]
        have hkL : k < i.base.ep.length :=
          lt_epLen_of_epAt_lt (by rw [ha]; exact Nat.lt_of_not_le h1)
        by_cases h2 : s.doc.getD a 0 = 0x7D
        · simp only [if_pos h2]
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · simp only [if_pos h4] <;> rfl
          · simp only [if_neg h4]
            by_cases hg : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · simp only [if_pos hg]
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              generalize hpk : epAt i.base (k + 1) = pk
              by_cases h6 : i.base.n ≤ pk ∨ s.doc.getD pk 0 ≠ 0x22
              · simp only [if_pos h6] <;> rfl
              · simp only [if_neg h6]
                exact objectKey_fuel_stable f i s2 (k + 2) pk (by
                  have := objectAfterFuelAt_key i.base.ep.length k hkL
                  omega)
            · simp only [if_neg hg] <;> rfl

theorem arrayLoop_fuel_stable : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k : Nat), arrayLoopFuelAt i.base.ep.length k ≤ f →
    arrayLoopFull f i s k = arrayLoopFull (f + 1) i s k
  | 0, i, s, k, h => by
      have := arrayLoopFuelAt_pos i.base.ep.length k
      omega
  | f + 1, i, s, k, h => by
      simp only [arrayLoopFull]
      generalize hp : epAt i.base k = p
      by_cases h1 : i.base.n ≤ p
      · simp only [if_pos h1] <;> rfl
      · simp only [if_neg h1]
        have hkL : k < i.base.ep.length :=
          lt_epLen_of_epAt_lt (by rw [hp]; exact Nat.lt_of_not_le h1)
        by_cases h2 : s.doc.getD p 0 = 0x5D
        · simp only [if_pos h2]
        · simp only [if_neg h2]
          generalize hvi : (⟨i.base, p, i.depth, k + 1,
            epAt i.base (k + 1)⟩ : ValueInput) = vi
          have hval : valueFuelAt vi.base.ep.length vi.k ≤ f := by
            have hrec : valueFuelAt vi.base.ep.length vi.k
                = valueFuelAt i.base.ep.length (k + 1) := by simp only [← hvi]
            rw [hrec]
            have := arrayLoopFuelAt_value i.base.ep.length k hkL
            omega
          have hrv_eq : valueAtFull f vi s = valueAtFull (f + 1) vi s :=
            valueAt_fuel_stable f vi s hval
          simp only [hrv_eq]
          by_cases h4 : (valueAtFull (f + 1) vi s).res = .ok
          · simp only [if_pos h4]
            have hafter : arrayAfterFuelAt i.base.ep.length
                (valueAtFull (f + 1) vi s).k ≤ f := by
              have hge : vi.k ≤ (valueAtFull (f + 1) vi s).k :=
                valueAt_k_ge (f + 1) vi s
              have hvik : vi.k = k + 1 := by simp only [← hvi]
              have hloop := arrayLoopFuelAt_after i.base.ep.length k
                (valueAtFull (f + 1) vi s).k hkL (by omega)
              omega
            exact arrayAfter_fuel_stable f i (valueAtFull (f + 1) vi s).state
              (valueAtFull (f + 1) vi s).k hafter
          · simp only [if_neg h4] <;> rfl

theorem arrayAfter_fuel_stable : ∀ (f : Nat) (i : ContainerInput) (s : PhaseState)
    (k : Nat), arrayAfterFuelAt i.base.ep.length k ≤ f →
    arrayAfterFull f i s k = arrayAfterFull (f + 1) i s k
  | 0, i, s, k, h => by
      have := arrayAfterFuelAt_pos i.base.ep.length k
      omega
  | f + 1, i, s, k, h => by
      rw [arrayAfterFull_succ_eq f i s k, arrayAfterFull_succ_eq (f + 1) i s k]
      simp only [arrayAfterStep]
      generalize ha : epAt i.base k = a
      by_cases h1 : i.base.n ≤ a
      · simp only [if_pos h1] <;> rfl
      · simp only [if_neg h1]
        have hkL : k < i.base.ep.length :=
          lt_epLen_of_epAt_lt (by rw [ha]; exact Nat.lt_of_not_le h1)
        by_cases h2 : s.doc.getD a 0 = 0x5D
        · simp only [if_pos h2]
        · simp only [if_neg h2]
          by_cases h4 : s.doc.getD a 0 ≠ 0x2C
          · simp only [if_pos h4] <;> rfl
          · simp only [if_neg h4]
            by_cases hg : (pushWord s (packedWord TAG_COMMA a (a + 1))).2 = true
            · simp only [if_pos hg]
              generalize hs2 : (pushWord s (packedWord TAG_COMMA a (a + 1))).1 = s2
              generalize hvi : (⟨i.base, epAt i.base (k + 1), i.depth, k + 2,
                epAt i.base (k + 2)⟩ : ValueInput) = vi
              have hval : valueFuelAt vi.base.ep.length vi.k ≤ f := by
                have hrec : valueFuelAt vi.base.ep.length vi.k
                    = valueFuelAt i.base.ep.length (k + 2) := by simp only [← hvi]
                rw [hrec]
                have := arrayAfterFuelAt_value i.base.ep.length k hkL
                omega
              have hrv_eq : valueAtFull f vi s2 = valueAtFull (f + 1) vi s2 :=
                valueAt_fuel_stable f vi s2 hval
              simp only [hrv_eq]
              by_cases h5 : (valueAtFull (f + 1) vi s2).res = .ok
              · simp only [if_pos h5]
                have hafter : arrayAfterFuelAt i.base.ep.length
                    (valueAtFull (f + 1) vi s2).k ≤ f := by
                  have hge : vi.k ≤ (valueAtFull (f + 1) vi s2).k :=
                    valueAt_k_ge (f + 1) vi s2
                  have hvik : vi.k = k + 2 := by simp only [← hvi]
                  have haf := arrayAfterFuelAt_after i.base.ep.length k
                    (valueAtFull (f + 1) vi s2).k hkL (by omega)
                  omega
                exact arrayAfter_fuel_stable f i (valueAtFull (f + 1) vi s2).state
                  (valueAtFull (f + 1) vi s2).k hafter
              · simp only [if_neg h5] <;> rfl
            · simp only [if_neg hg] <;> rfl
end

/-! ## The pinned root fuel -/

theorem valueAt_fuel_pinned (i : ValueInput) (s : PhaseState) {f : Nat}
    (h : valueFuelAt i.base.ep.length i.k ≤ f) :
    valueAtFull f i s = valueAtFull (valueFuelAt i.base.ep.length i.k) i s := by
  obtain ⟨d, rfl⟩ : ∃ d, f = valueFuelAt i.base.ep.length i.k + d :=
    ⟨f - valueFuelAt i.base.ep.length i.k, by omega⟩
  clear h
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Nat.add_succ]
      exact (valueAt_fuel_stable (valueFuelAt i.base.ep.length i.k + d) i s
        (by omega)).symm.trans ih

/-- The staged dispatcher at an explicit fuel; definitionally `parseValueAtFull` at
`machineFuel`. -/
def parseValueAtFuel (fuel : Nat) (i : ParseInput) (s : PhaseState) : FullOut :=
  if i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k) then
    valueAtFull fuel
      { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1,
        ip := epAt i.base (i.k + 1) } s
  else invOut s i.k .unexpectedByte (epAt i.base i.k)

def walkFuel (fuel : Nat) (i : EntryInput) (s : PhaseState) : FullOut :=
  rootCheck i s (parseValueAtFuel fuel { base := i.base, depth := 0, k := 0 } s)

theorem parseValueAtFuel_machineFuel (i : ParseInput) (s : PhaseState) :
    parseValueAtFuel (machineFuel i.base) i s = parseValueAtFull i s := rfl

theorem walkFuel_machineFuel (i : EntryInput) (s : PhaseState) :
    walkFuel (machineFuel i.base) i s = walkFull i s := rfl

/-- The dispatched value frame's own-threshold step lemma: one more unit of dispatcher
fuel does not change the outcome once that frame is at its threshold. -/
theorem parseValueAtFuel_succ (i : ParseInput) (s : PhaseState) (f : Nat)
    (h : valueFuelAt i.base.ep.length (i.k + 1) ≤ f) :
    parseValueAtFuel f i s = parseValueAtFuel (f + 1) i s := by
  simp only [parseValueAtFuel]
  by_cases hg : i.k + 1 < i.base.ep.length ∧ epAt i.base (i.k + 1) ≤ i.base.n ∧
      (epAt i.base i.k < epAt i.base (i.k + 1) ∨ i.base.n ≤ epAt i.base i.k)
  · simp only [if_pos hg, if_pos hg]
    exact valueAt_fuel_stable f
      { base := i.base, p := epAt i.base i.k, depth := i.depth, k := i.k + 1, ip := epAt i.base (i.k + 1) } s h
  · simp only [if_neg hg, if_neg hg]

theorem parseValueAtFuel_stable (i : ParseInput) (s : PhaseState) (m : Nat) :
    parseValueAtFuel (machineFuel i.base) i s =
      parseValueAtFuel (machineFuel i.base + m) i s := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [ih]
      exact parseValueAtFuel_succ i s (machineFuel i.base + m) (by
        have := machineFuel_ge_valueFuelAt i.base i.k
        omega)

/-- The pinned root fuel is never truncating: the walk's outcome is the outcome at any
larger fuel, so no frame of a covered run depends on the zero-fuel arm. -/
theorem walkFull_fuel_adequate (i : EntryInput) (s : PhaseState) (m : Nat) :
    walkFull i s = walkFuel (machineFuel i.base + m) i s := by
  simp only [walkFull, walkFuel]
  exact congrArg (rootCheck i s)
    (parseValueAtFuel_stable { base := i.base, depth := 0, k := 0 } s m)

/-! ## Witnesses -/

/-- The sentinel value input: document `{}` with `n = 2` and the staged array `[0, 1]`,
so the entry at cursor `2` is the sentinel `n`. -/
private def valueSentinelState : PhaseState :=
  { doc := [0x7B, 0x7D], win := [0x7B, 0x7D], scratch := [], tape := [], count := 0,
    capacity := 4, anyHi := false, error := none, refusal := none }

private def valueSentinelValue : ValueInput :=
  { base := { n := 2, ep := [0, 1], xp := [], nxp := 0, depthLimit := Limits.default.maxDepth },
    p := 0, depth := 0, k := 2, ip := 1 }

/-- At the sentinel cursor, fuel 1 is not enough for the value frame: the shared push is
made, but the loop receives fuel 0 and its zero branch reports offset `0`, while at fuel 2
the loop receives 1, sees `n ≤ epAt k`, and reports offset `n`. -/
theorem valueAt_one_ne_two_sentinel :
    valueAtFull 1 valueSentinelValue valueSentinelState ≠
      valueAtFull 2 valueSentinelValue valueSentinelState := by
  decide +kernel

private def fuelWitnessState : PhaseState :=
  { doc := [0x74, 0x72, 0x75, 0x65], win := [0x74, 0x72, 0x75, 0x65], scratch := [],
    tape := [], count := 0, capacity := Limits.default.maxTokens, anyHi := false,
    error := none, refusal := none }

private def fuelWitnessInput : EntryInput :=
  { cfg := { validateOnly := false, empty := false, policy := true, paddedBase := false, fastNum := false },
    base := { n := 4, ep := Stage1.entryArray [0x74, 0x72, 0x75, 0x65] 4, xp := [], nxp := 0, depthLimit := Limits.default.maxDepth } }

theorem fuelWitness_covered : CoveredPre fuelWitnessInput fuelWitnessState := by
  have hpre : walkContract.pre fuelWitnessInput fuelWitnessState := by
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · with_unfolding_all decide
    · change 4 + 8 ≤ (Stage1.entryArray [0x74, 0x72, 0x75, 0x65] 4).length
      rw [Stage1.entryArray_length]
      omega
    · with_unfolding_all decide
    · with_unfolding_all decide
  refine ⟨hpre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · rfl
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide
  · intro j hj
    have hd : fuelWitnessState.doc = [0x74, 0x72, 0x75, 0x65] := rfl
    have hn : fuelWitnessInput.base.n = 4 := rfl
    rw [hn] at hj
    match j, hj with
    | 0, _ => rw [hd]; decide
    | 1, _ => rw [hd]; decide
    | 2, _ => rw [hd]; decide
    | 3, _ => rw [hd]; decide
    | k + 4, hk => omega

theorem walkFuel_witness_true :
    walkFull fuelWitnessInput fuelWitnessState =
      walkFuel (machineFuel fuelWitnessInput.base + 3) fuelWitnessInput fuelWitnessState := by
  decide +kernel

/-! ## Axiom census -/

#print axioms valueFuelAt
#print axioms objectLoopFuelAt
#print axioms objectKeyFuelAt
#print axioms objectAfterFuelAt
#print axioms arrayLoopFuelAt
#print axioms arrayAfterFuelAt
#print axioms valueFuelAt_pos
#print axioms objectLoopFuelAt_pos
#print axioms objectKeyFuelAt_pos
#print axioms objectAfterFuelAt_pos
#print axioms arrayLoopFuelAt_pos
#print axioms arrayAfterFuelAt_pos
#print axioms valueFuelAt_loop
#print axioms valueFuelAt_arrayLoop
#print axioms objectLoopFuelAt_key
#print axioms objectKeyFuelAt_value
#print axioms objectKeyFuelAt_after
#print axioms objectAfterFuelAt_key
#print axioms arrayLoopFuelAt_value
#print axioms arrayLoopFuelAt_after
#print axioms arrayAfterFuelAt_value
#print axioms arrayAfterFuelAt_after
#print axioms machineFuel_ge_valueFuelAt
#print axioms machineFuel_eq_valueFuelAt_one
#print axioms lt_epLen_of_epAt_lt
#print axioms scalarFull_k
#print axioms valueAt_k_ge
#print axioms objectLoop_k_ge
#print axioms objectKey_k_ge
#print axioms objectAfter_k_ge
#print axioms arrayLoop_k_ge
#print axioms arrayAfter_k_ge
#print axioms valueAt_fuel_stable
#print axioms objectLoop_fuel_stable
#print axioms objectKey_fuel_stable
#print axioms objectAfter_fuel_stable
#print axioms arrayLoop_fuel_stable
#print axioms arrayAfter_fuel_stable
#print axioms arrayAfterStep
#print axioms arrayAfterFull_succ_eq
#print axioms valueAt_fuel_pinned
#print axioms parseValueAtFuel
#print axioms walkFuel
#print axioms parseValueAtFuel_machineFuel
#print axioms walkFuel_machineFuel
#print axioms parseValueAtFuel_succ
#print axioms parseValueAtFuel_stable
#print axioms walkFull_fuel_adequate
#print axioms valueSentinelState
#print axioms valueSentinelValue
#print axioms valueAt_one_ne_two_sentinel
#print axioms fuelWitnessState
#print axioms fuelWitnessInput
#print axioms fuelWitness_covered
#print axioms walkFuel_witness_true
