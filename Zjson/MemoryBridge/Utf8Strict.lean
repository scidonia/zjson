/-
Strict UTF-8 source denotations and contracts for `utf8StepStrict` and
`scanUtf8Body`, over `utf8MemByte` at readable pointer spans.

The step denotation models the strict sequence recognizer and its contract states
the pre-end refusal, the span-only reads, and congruence with bytes inside the
declared end.  The body denotation models the scan loop and its contract states
getter congruence and the exact result shape.
-/
import Zjson.MemoryBridge.BuilderSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## U1 — `utf8StepStrict` denotation and contract -/

/-- Pure denotation of the strict UTF-8 step at `i` over bytes `get` up to `end`. -/
def utf8StepStrictDenote (get : Nat → UInt8) (i «end» : Nat) : Option (Nat × Nat) :=
  if i ≥ «end» then none
  else
    let c := get i
    if c < 0x80 then some (c.toNat, 1)
    else
      let bounds :=
        if 0xC2 ≤ c ∧ c ≤ 0xDF then some (2, 0x80, 0xBF)
        else if c = 0xE0 then some (3, 0xA0, 0xBF)
        else if 0xE1 ≤ c ∧ c ≤ 0xEC then some (3, 0x80, 0xBF)
        else if c = 0xED then some (3, 0x80, 0x9F)
        else if 0xEE ≤ c ∧ c ≤ 0xEF then some (3, 0x80, 0xBF)
        else if c = 0xF0 then some (4, 0x90, 0xBF)
        else if 0xF1 ≤ c ∧ c ≤ 0xF3 then some (4, 0x80, 0xBF)
        else if c = 0xF4 then some (4, 0x80, 0x8F)
        else none
      match bounds with
      | none => none
      | some (need, lo, hi) =>
          if i + need > «end» then none
          else if get (i + 1) < lo ∨ hi < get (i + 1) then none
          else if (List.range (need - 2)).all
              (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) then
            some (utf8SeqCpStepNat (fun k => get (i + k)), need)
          else none

/-- The lead-byte bound table of the strict recognizer. -/
private def strictBounds (c : UInt8) : Option (Nat × UInt8 × UInt8) :=
  if 0xC2 ≤ c ∧ c ≤ 0xDF then some (2, 0x80, 0xBF)
  else if c = 0xE0 then some (3, 0xA0, 0xBF)
  else if 0xE1 ≤ c ∧ c ≤ 0xEC then some (3, 0x80, 0xBF)
  else if c = 0xED then some (3, 0x80, 0x9F)
  else if 0xEE ≤ c ∧ c ≤ 0xEF then some (3, 0x80, 0xBF)
  else if c = 0xF0 then some (4, 0x90, 0xBF)
  else if 0xF1 ≤ c ∧ c ≤ 0xF3 then some (4, 0x80, 0xBF)
  else if c = 0xF4 then some (4, 0x80, 0x8F)
  else none

/-- The continuation and decode tail of the strict recognizer. -/
private def strictTail (get : Nat → UInt8) (i stop need : Nat) (lo hi : UInt8) :
    Option (Nat × Nat) :=
  if i + need > stop then none
  else if get (i + 1) < lo ∨ hi < get (i + 1) then none
  else if (List.range (need - 2)).all
      (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) then
    some (utf8SeqCpStepNat (fun k => get (i + k)), need)
  else none

private theorem utf8StepStrictDenote_eq (get : Nat → UInt8) (i stop : Nat) :
    utf8StepStrictDenote get i stop =
      if i ≥ stop then none
      else
        let c := get i
        if c < 0x80 then some (c.toNat, 1)
        else
          match strictBounds c with
          | none => none
          | some (need, lo, hi) => strictTail get i stop need lo hi := by
  unfold utf8StepStrictDenote strictBounds strictTail
  rfl

private theorem strictBounds_cases (c : UInt8) :
    strictBounds c = none ∨
    (∃ lo hi : UInt8, strictBounds c = some (2, lo, hi) ∧ c < 0xE0) ∨
    (∃ lo hi : UInt8, strictBounds c = some (3, lo, hi) ∧ c < 0xF0) ∨
    (∃ lo hi : UInt8, strictBounds c = some (4, lo, hi)) := by
  unfold strictBounds
  split
  · rename_i h
    right; left
    refine ⟨0x80, 0xBF, rfl, ?_⟩
    show c.toNat < (0xE0 : UInt8).toNat
    have h2 : c.toNat ≤ (0xDF : UInt8).toNat := h.2
    have hd : (0xDF : UInt8).toNat = 0xDF := by decide
    have he : (0xE0 : UInt8).toNat = 0xE0 := by decide
    omega
  · split
    · rename_i h
      right; right; left
      refine ⟨0xA0, 0xBF, rfl, ?_⟩
      subst c
      decide
    · split
      · rename_i h
        right; right; left
        refine ⟨0x80, 0xBF, rfl, ?_⟩
        show c.toNat < (0xF0 : UInt8).toNat
        have h2 : c.toNat ≤ (0xEC : UInt8).toNat := h.2
        have hc : (0xEC : UInt8).toNat = 0xEC := by decide
        have hf : (0xF0 : UInt8).toNat = 0xF0 := by decide
        omega
      · split
        · rename_i h
          right; right; left
          refine ⟨0x80, 0x9F, rfl, ?_⟩
          subst c
          decide
        · split
          · rename_i h
            right; right; left
            refine ⟨0x80, 0xBF, rfl, ?_⟩
            show c.toNat < (0xF0 : UInt8).toNat
            have h2 : c.toNat ≤ (0xEF : UInt8).toNat := h.2
            have hc : (0xEF : UInt8).toNat = 0xEF := by decide
            have hf : (0xF0 : UInt8).toNat = 0xF0 := by decide
            omega
          · split
            · right; right; right
              refine ⟨0x90, 0xBF, rfl⟩
            · split
              · right; right; right
                refine ⟨0x80, 0xBF, rfl⟩
              · split
                · right; right; right
                  refine ⟨0x80, 0x8F, rfl⟩
                · left; rfl

private theorem strictTail_some {get : Nat → UInt8} {i stop cp len need : Nat} {lo hi : UInt8}
    (hneed : 2 ≤ need ∧ need ≤ 4)
    (h : strictTail get i stop need lo hi = some (cp, len)) :
    i < stop ∧ 1 ≤ len ∧ len ≤ 4 ∧ i + len ≤ stop ∧
      cp = utf8SeqCpStepNat (fun k => get (i + k)) := by
  unfold strictTail at h
  split at h
  · cases h
  · rename_i hcross
    have hile : i + need ≤ stop := by omega
    split at h
    · cases h
    · split at h
      · rename_i hall
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hcp, hlen⟩ := h
        subst cp
        subst len
        exact ⟨by omega, by omega, by omega, by omega, rfl⟩
      · cases h

private theorem all_congr_mem_local {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x, x ∈ l → f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      rw [List.all_cons, List.all_cons, h a (List.mem_cons_self ..)]
      rw [ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

private theorem strictTail_congr {get get' : Nat → UInt8} {i stop need : Nat} {lo hi : UInt8}
    (hagree : ∀ k, k < stop → get' k = get k)
    (hneed : need = 2 ∨ need = 3 ∨ need = 4)
    (h2 : need = 2 → get i < 0xE0)
    (h3 : need = 3 → get i < 0xF0) :
    strictTail get' i stop need lo hi = strictTail get i stop need lo hi := by
  unfold strictTail
  by_cases hcross : i + need > stop
  · simp [hcross]
  · have hile : i + need ≤ stop := by omega
    have hneedge : 2 ≤ need := by rcases hneed with rfl | rfl | rfl <;> omega
    have hlt : i < stop := by omega
    have h1 : get' (i + 1) = get (i + 1) := hagree (i + 1) (by omega)
    have hngt : ¬ stop < i + need := by omega
    simp only [hngt, ↓reduceIte]
    rw [h1]
    by_cases hcont : get (i + 1) < lo ∨ hi < get (i + 1)
    · simp only [hcont, ↓reduceIte]
    · simp only [hcont, ↓reduceIte]
      have hall_eq :
          (List.range (need - 2)).all
              (fun k => Nat.land (get' (i + 2 + k)).toNat 0xC0 = 0x80) =
            (List.range (need - 2)).all
              (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) := by
        apply all_congr_mem_local
        intro k hk
        have hklt : k < need - 2 := List.mem_range.mp hk
        have e := hagree (i + 2 + k) (by omega)
        simp [e]
      have hcp :
          utf8SeqCpStepNat (fun k => get' (i + k)) =
            utf8SeqCpStepNat (fun k => get (i + k)) := by
        rcases hneed with rfl | rfl | rfl
        · have hE : get i < 0xE0 := h2 rfl
          have e0 := hagree i hlt
          have e1 := hagree (i + 1) (by omega)
          unfold utf8SeqCpStepNat
          by_cases h80 : get i < 0x80
          · have h80' : get' i < 0x80 := by rw [e0]; exact h80
            simp [h80, h80', e0]
          · have h80' : ¬ get' i < 0x80 := by rw [e0]; exact h80
            have hE' : get' i < 0xE0 := by rw [e0]; exact hE
            simp [h80, h80', hE, hE', e0, e1]
        · have hF : get i < 0xF0 := h3 rfl
          have e0 := hagree i hlt
          have e1 := hagree (i + 1) (by omega)
          have e2 := hagree (i + 2) (by omega)
          unfold utf8SeqCpStepNat
          by_cases h80 : get i < 0x80
          · have h80' : get' i < 0x80 := by rw [e0]; exact h80
            simp [h80, h80', e0]
          · have h80' : ¬ get' i < 0x80 := by rw [e0]; exact h80
            by_cases hE : get i < 0xE0
            · have hE' : get' i < 0xE0 := by rw [e0]; exact hE
              simp [h80, h80', hE, hE', e0, e1]
            · have hE' : ¬ get' i < 0xE0 := by rw [e0]; exact hE
              have hF' : get' i < 0xF0 := by rw [e0]; exact hF
              simp [h80, h80', hE, hE', hF, hF', e0, e1, e2]
        · have e0 := hagree i hlt
          have e1 := hagree (i + 1) (by omega)
          have e2 := hagree (i + 2) (by omega)
          have e3 := hagree (i + 3) (by omega)
          unfold utf8SeqCpStepNat
          by_cases h80 : get i < 0x80
          · have h80' : get' i < 0x80 := by rw [e0]; exact h80
            simp [h80, h80', e0]
          · have h80' : ¬ get' i < 0x80 := by rw [e0]; exact h80
            by_cases hE : get i < 0xE0
            · have hE' : get' i < 0xE0 := by rw [e0]; exact hE
              simp [h80, h80', hE, hE', e0, e1]
            · have hE' : ¬ get' i < 0xE0 := by rw [e0]; exact hE
              by_cases hF : get i < 0xF0
              · have hF' : get' i < 0xF0 := by rw [e0]; exact hF
                simp [h80, h80', hE, hE', hF, hF', e0, e1, e2]
              · have hF' : ¬ get' i < 0xF0 := by rw [e0]; exact hF
                simp [h80, h80', hE, hE', hF, hF', e0, e1, e2, e3]
      rw [hall_eq, hcp]

private theorem utf8StepStrictDenote_some {get : Nat → UInt8} {i stop cp len : Nat}
    (h : utf8StepStrictDenote get i stop = some (cp, len)) :
    i < stop ∧ 1 ≤ len ∧ len ≤ 4 ∧ i + len ≤ stop ∧
      cp = utf8SeqCpStepNat (fun k => get (i + k)) := by
  rw [utf8StepStrictDenote_eq] at h
  by_cases hge : i ≥ stop
  · simp [hge] at h
  · have hi : i < stop := by omega
    simp only [hge, ↓reduceIte] at h
    by_cases hc : get i < 0x80
    · simp [hc] at h
      obtain ⟨hcp, hlen⟩ := h
      subst cp
      subst len
      refine ⟨hi, by omega, by omega, by omega, ?_⟩
      simp [utf8SeqCpStepNat, hc]
    · simp only [hc, ↓reduceIte] at h
      rcases strictBounds_cases (get i) with hnone | h2 | h3 | h4
      · rw [hnone] at h
        simp at h
      · rcases h2 with ⟨lo, hi', hb, hlt⟩
        rw [hb] at h
        simp only at h
        exact strictTail_some (need := 2) (lo := lo) (hi := hi') (by omega) h
      · rcases h3 with ⟨lo, hi', hb, hlt⟩
        rw [hb] at h
        simp only at h
        exact strictTail_some (need := 3) (lo := lo) (hi := hi') (by omega) h
      · rcases h4 with ⟨lo, hi', hb⟩
        rw [hb] at h
        simp only at h
        exact strictTail_some (need := 4) (lo := lo) (hi := hi') (by omega) h

private theorem utf8StepStrictDenote_congr {get get' : Nat → UInt8} {i stop : Nat}
    (hagree : ∀ k, k < stop → get' k = get k) :
    utf8StepStrictDenote get' i stop = utf8StepStrictDenote get i stop := by
  rw [utf8StepStrictDenote_eq, utf8StepStrictDenote_eq]
  by_cases hge : i ≥ stop
  · simp [hge]
  · have hi : i < stop := by omega
    have hci : get' i = get i := hagree i hi
    rw [hci]
    simp only [hge, ↓reduceIte]
    by_cases hc : get i < 0x80
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rcases strictBounds_cases (get i) with hnone | h2 | h3 | h4
      · rw [hnone]
      · rcases h2 with ⟨lo, hi', hb, hlt⟩
        rw [hb]
        exact strictTail_congr hagree (Or.inl rfl) (fun _ => hlt) (fun h => by omega)
      · rcases h3 with ⟨lo, hi', hb, hlt⟩
        rw [hb]
        exact strictTail_congr hagree (Or.inr (Or.inl rfl))
          (fun h => by omega) (fun _ => hlt)
      · rcases h4 with ⟨lo, hi', hb⟩
        rw [hb]
        exact strictTail_congr hagree (Or.inr (Or.inr rfl))
          (fun h => by omega) (fun h => by omega)

theorem utf8StepStrict_contract {p : Ptr} {m : Mem} {i «end» : Nat}
    (hread : ∀ k, k < «end» → p.Readable m k) :
    (i ≥ «end» → utf8StepStrictDenote (utf8MemByte p m) i «end» = none) ∧
    (∀ cp len,
      utf8StepStrictDenote (utf8MemByte p m) i «end» = some (cp, len) →
      i < «end» ∧ 1 ≤ len ∧ len ≤ 4 ∧ i + len ≤ «end» ∧
        (∀ k, k < len → i + k < «end» ∧ p.Readable m (i + k)) ∧
        cp = utf8SeqCpStepNat (fun k => utf8MemByte p m (i + k))) ∧
    (∀ get' : Nat → UInt8,
      (∀ k, k < «end» → get' k = utf8MemByte p m k) →
      utf8StepStrictDenote get' i «end» =
        utf8StepStrictDenote (utf8MemByte p m) i «end») := by
  refine ⟨?_, ?_, ?_⟩
  · intro hge
    simp [utf8StepStrictDenote, hge]
  · intro cp sl h
    rcases utf8StepStrictDenote_some h with ⟨hi, h1, h4, hle, hcp⟩
    refine ⟨hi, h1, h4, hle, ?_, hcp⟩
    intro k hk
    have hklt : i + k < «end» := by omega
    exact ⟨hklt, hread (i + k) hklt⟩
  · intro get' hget
    exact utf8StepStrictDenote_congr hget

/-! ## U2 — `scanUtf8Body` denotation and contract -/

/-- Fuel-indexed scan of the body's strict UTF-8 sequences. -/
def scanUtf8BodyAux (get : Nat → UInt8) (len : Nat) : Nat → Nat → Nat → Nat →
    Nat × Nat × Bool
  | 0, i, nchars, maxchar =>
      if i < len then (0, 0, false) else (nchars, maxchar, true)
  | fuel + 1, i, nchars, maxchar =>
      if i < len then
        match utf8StepStrictDenote get i len with
        | none => (0, 0, false)
        | some (cp, sl) =>
            scanUtf8BodyAux get len fuel (i + sl) (nchars + 1)
              (Nat.max maxchar cp)
      else (nchars, maxchar, true)

/-- The body scan running with `len + 1` steps of fuel from the zero state. -/
def scanUtf8BodyDenote (get : Nat → UInt8) (len : Nat) : Nat × Nat × Bool :=
  scanUtf8BodyAux get len (len + 1) 0 0 0

/-- A successful sequential scan from position `i` covering `len`, with the
accumulated character count and maximum code point. -/
inductive ScanTrace (get : Nat → UInt8) (len : Nat) :
    Nat → Nat → Nat → Prop
  | done {i n m} (hi : i = len) : ScanTrace get len i n m
  | step {i n m cp sl} (hi : i < len)
      (hs : utf8StepStrictDenote get i len = some (cp, sl))
      (hpos : 0 < sl) (hle : i + sl ≤ len)
      (hr : ScanTrace get len (i + sl) (n + 1) (Nat.max m cp)) :
      ScanTrace get len i n m

/-- A failed scan at position `i`, where the strict step refuses and the loop
returns `(0, 0, false)`. -/
inductive ScanFail (get : Nat → UInt8) (len : Nat) : Nat → Prop
  | here {i} (hi : i < len)
      (hs : utf8StepStrictDenote get i len = none) : ScanFail get len i
  | later {i cp sl} (hi : i < len)
      (hs : utf8StepStrictDenote get i len = some (cp, sl))
      (hpos : 0 < sl) (hle : i + sl ≤ len)
      (hf : ScanFail get len (i + sl)) : ScanFail get len i

private theorem scanUtf8BodyAux_congr {get get' : Nat → UInt8} {len : Nat}
    (hagree : ∀ k, k < len → get' k = get k) :
    ∀ fuel i n m, scanUtf8BodyAux get' len fuel i n m =
      scanUtf8BodyAux get len fuel i n m := by
  intro fuel
  induction fuel with
  | zero =>
      intro i n m
      simp only [scanUtf8BodyAux]
  | succ fuel ih =>
      intro i n m
      simp only [scanUtf8BodyAux]
      by_cases hi : i < len
      · simp only [hi, ↓reduceIte]
        rw [utf8StepStrictDenote_congr hagree]
        cases hstep : utf8StepStrictDenote get i len with
        | none => simp [hstep]
        | some q =>
            rcases q with ⟨cp, sl⟩
            simp only [hstep]
            exact ih (i + sl) (n + 1) (Nat.max m cp)
      · simp [hi]

private theorem scanUtf8BodyAux_spec (get : Nat → UInt8) (len : Nat) :
    ∀ fuel i n m, i ≤ len → len - i ≤ fuel →
      (∃ n' m', scanUtf8BodyAux get len fuel i n m = (n', m', true) ∧
          ∀ n0 m0, ScanTrace get len i n0 m0) ∨
      (scanUtf8BodyAux get len fuel i n m = (0, 0, false) ∧
          ScanFail get len i) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i n m hi hle
      have hiz : i = len := by omega
      left
      refine ⟨n, m, ?_, ?_⟩
      · simp [scanUtf8BodyAux, hiz]
      · intro n0 m0
        exact ScanTrace.done hiz
  | succ fuel ih =>
      intro i n m hi hle
      by_cases hilt : i < len
      · simp only [scanUtf8BodyAux, hilt, ↓reduceIte]
        cases hstep : utf8StepStrictDenote get i len with
        | none =>
            right
            refine ⟨?_, ScanFail.here hilt hstep⟩
            simp [hstep]
        | some q =>
            rcases q with ⟨cp, sl⟩
            have hb := utf8StepStrictDenote_some hstep
            rcases hb with ⟨_, hpos, h4, hslle, _⟩
            simp only [hstep]
            have hrec := ih (i + sl) (n + 1) (Nat.max m cp)
              (by omega) (by omega)
            rcases hrec with hsucc | hfail
            · rcases hsucc with ⟨n', m', hres, htrace⟩
              left
              refine ⟨n', m', hres, ?_⟩
              intro n0 m0
              exact ScanTrace.step hilt hstep (by omega) hslle
                (htrace (n0 + 1) (Nat.max m0 cp))
            · rcases hfail with ⟨hres, hfail⟩
              right
              refine ⟨hres, ?_⟩
              exact ScanFail.later hilt hstep (by omega) hslle hfail
      · have hiz : i = len := by omega
        left
        refine ⟨n, m, ?_, ?_⟩
        · simp [scanUtf8BodyAux, hilt]
        · intro n0 m0
          exact ScanTrace.done hiz

theorem scanUtf8Body_contract {p : Ptr} {m : Mem} {len : Nat}
    (hread : ∀ k, k < len → p.Readable m k) :
    (∀ get' : Nat → UInt8,
      (∀ k, k < len → get' k = utf8MemByte p m k) →
      scanUtf8BodyDenote get' len =
        scanUtf8BodyDenote (utf8MemByte p m) len) ∧
    ((∃ n m', scanUtf8BodyDenote (utf8MemByte p m) len = (n, m', true) ∧
        ScanTrace (utf8MemByte p m) len 0 n m') ∨
     (scanUtf8BodyDenote (utf8MemByte p m) len = (0, 0, false) ∧
        ∃ i, i < len ∧ ScanFail (utf8MemByte p m) len i)) := by
  refine ⟨?_, ?_⟩
  · intro get' hget
    unfold scanUtf8BodyDenote
    exact scanUtf8BodyAux_congr hget (len + 1) 0 0 0
  · have hspec := scanUtf8BodyAux_spec (utf8MemByte p m) len (len + 1) 0 0 0
      (by omega) (by omega)
    unfold scanUtf8BodyDenote
    rcases hspec with hsucc | hfail
    · left
      rcases hsucc with ⟨n, m', hres, htrace⟩
      exact ⟨n, m', hres, htrace n m'⟩
    · right
      rcases hfail with ⟨hres, hscan⟩
      have hpos : 0 < len := by
        cases hscan with
        | here hlt _ => exact hlt
        | later hlt _ _ _ _ => exact hlt
      exact ⟨hres, 0, hpos, hscan⟩

/-! ## Read traces for `utf8StepStrict` and `scanUtf8Body` -/

private def strictContinuationReadsAux (get : Nat → UInt8) (base : Nat) :
    Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, off =>
      if Nat.land (get (base + off)).toNat 0xC0 = 0x80 then
        (base + off) :: strictContinuationReadsAux get base n (off + 1)
      else [base + off]

private def strictContinuationReads (get : Nat → UInt8) (i need : Nat) : List Nat :=
  strictContinuationReadsAux get (i + 2) (need - 2) 0

private theorem strictContinuationReadsAux_lt (get : Nat → UInt8) (base : Nat) :
    ∀ n off k, k ∈ strictContinuationReadsAux get base n off →
      k < base + off + n := by
  intro n
  induction n with
  | zero =>
      intro off k hk
      simp [strictContinuationReadsAux] at hk
  | succ n ih =>
      intro off k hk
      simp only [strictContinuationReadsAux] at hk
      by_cases hgood : Nat.land (get (base + off)).toNat 0xC0 = 0x80
      · simp only [hgood, ↓reduceIte] at hk
        rcases List.mem_cons.mp hk with hhead | htail
        · subst hhead
          omega
        · have := ih (off + 1) k htail
          omega
      · simp only [hgood, ↓reduceIte] at hk
        rcases List.mem_singleton.mp hk with rfl
        omega

private theorem strictContinuationReadsAux_congr {get get' : Nat → UInt8}
    {bound base : Nat} (hagree : ∀ k, k < bound → get' k = get k) :
    ∀ n off, base + off + n ≤ bound →
      strictContinuationReadsAux get' base n off =
      strictContinuationReadsAux get base n off := by
  intro n
  induction n with
  | zero =>
      intro off _; rfl
  | succ n ih =>
      intro off hle
      simp only [strictContinuationReadsAux]
      have hidx : get' (base + off) = get (base + off) := hagree _ (by omega)
      rw [hidx]
      by_cases hgood : Nat.land (get (base + off)).toNat 0xC0 = 0x80
      · simp only [hgood, ↓reduceIte]
        rw [ih (off + 1) (by omega)]
      · simp only [hgood, ↓reduceIte]

private theorem strictContinuationReads_congr {get get' : Nat → UInt8}
    {i need stop : Nat} (hagree : ∀ k, k < stop → get' k = get k)
    (hneed : 2 ≤ need) (hile : i + need ≤ stop) :
    strictContinuationReads get' i need = strictContinuationReads get i need := by
  unfold strictContinuationReads
  apply strictContinuationReadsAux_congr hagree (need - 2) 0
  omega

private theorem strictContinuationReads_lt_bound (get : Nat → UInt8) {i need stop : Nat}
    (hneed : 2 ≤ need) (hile : i + need ≤ stop) :
    ∀ k ∈ strictContinuationReads get i need, k < stop := by
  intro k hk
  unfold strictContinuationReads at hk
  have hlt := strictContinuationReadsAux_lt get (i + 2) (need - 2) 0 k hk
  omega

/-- Read trace of the strict UTF-8 step, mirroring the source control flow. -/
def utf8StepStrictReads (get : Nat → UInt8) (i «end» : Nat) : List Nat :=
  if i ≥ «end» then []
  else if get i < 0x80 then [i]
  else
    match strictBounds (get i) with
    | none => [i]
    | some (need, lo, hi) =>
        if i + need > «end» then [i]
        else if get (i + 1) < lo ∨ hi < get (i + 1) then [i, i + 1]
        else if (List.range (need - 2)).all
            (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) then
          ([i, i + 1] ++ strictContinuationReads get i need) ++
            ((List.range need).map (fun k => i + k))
        else [i, i + 1] ++ strictContinuationReads get i need

private theorem strictTailReads_lt {get : Nat → UInt8} {i stop need : Nat}
    {lo hi : UInt8} (hneed : 2 ≤ need) (hile : i + need ≤ stop) :
    ∀ k ∈
      (if i + need > stop then [i]
       else if get (i + 1) < lo ∨ hi < get (i + 1) then [i, i + 1]
       else if (List.range (need - 2)).all
           (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) then
         ([i, i + 1] ++ strictContinuationReads get i need) ++
           ((List.range need).map (fun k => i + k))
       else [i, i + 1] ++ strictContinuationReads get i need),
      k < stop := by
  intro k hk
  have hngt : ¬ stop < i + need := by omega
  simp only [hngt, ↓reduceIte] at hk
  by_cases hcont : get (i + 1) < lo ∨ hi < get (i + 1)
  · simp only [hcont, ↓reduceIte] at hk
    simp at hk
    rcases hk with rfl | rfl <;> omega
  · simp only [hcont, ↓reduceIte] at hk
    by_cases hall : ((List.range (need - 2)).all
        (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80)) = true
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hk
      rw [List.mem_append] at hk
      rcases hk with hAB | hcp
      · rw [List.mem_append] at hAB
        rcases hAB with h12 | hcontReads
        · simp at h12
          rcases h12 with rfl | rfl <;> omega
        · exact strictContinuationReads_lt_bound get hneed hile k hcontReads
      · simp only [List.mem_map, List.mem_range] at hcp
        rcases hcp with ⟨j, hj, rfl⟩
        omega
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hk
      rw [List.mem_append] at hk
      rcases hk with h12 | hcontReads
      · simp at h12
        rcases h12 with rfl | rfl <;> omega
      · exact strictContinuationReads_lt_bound get hneed hile k hcontReads

private theorem utf8StepStrictReads_lt (get : Nat → UInt8) (i stop : Nat) :
    ∀ k ∈ utf8StepStrictReads get i stop, k < stop := by
  intro k hk
  unfold utf8StepStrictReads at hk
  by_cases hge : i ≥ stop
  · simp [hge] at hk
  · have hi : i < stop := by omega
    simp only [hge, ↓reduceIte] at hk
    by_cases hc : get i < 0x80
    · simp only [hc, ↓reduceIte] at hk
      simp at hk
      subst hk
      exact hi
    · simp only [hc, ↓reduceIte] at hk
      rcases strictBounds_cases (get i) with hnone | h2 | h3 | h4
      · rw [hnone] at hk
        simp at hk
        subst hk
        exact hi
      · rcases h2 with ⟨lo, hi', hb, hlt⟩
        rw [hb] at hk
        simp only at hk
        by_cases hcross : i + 2 > stop
        · simp only [hcross, ↓reduceIte] at hk
          simp at hk
          subst hk
          exact hi
        · have hile : i + 2 ≤ stop := by omega
          exact strictTailReads_lt (lo := lo) (hi := hi') (by omega) hile k hk
      · rcases h3 with ⟨lo, hi', hb, hlt⟩
        rw [hb] at hk
        simp only at hk
        by_cases hcross : i + 3 > stop
        · simp only [hcross, ↓reduceIte] at hk
          simp at hk
          subst hk
          exact hi
        · have hile : i + 3 ≤ stop := by omega
          exact strictTailReads_lt (lo := lo) (hi := hi') (by omega) hile k hk
      · rcases h4 with ⟨lo, hi', hb⟩
        rw [hb] at hk
        simp only at hk
        by_cases hcross : i + 4 > stop
        · simp only [hcross, ↓reduceIte] at hk
          simp at hk
          subst hk
          exact hi
        · have hile : i + 4 ≤ stop := by omega
          exact strictTailReads_lt (lo := lo) (hi := hi') (by omega) hile k hk

private theorem strictTailReads_congr {get get' : Nat → UInt8}
    {i stop need : Nat} {lo hi : UInt8}
    (hagree : ∀ k, k < stop → get' k = get k) (hneed : 2 ≤ need) :
    (if i + need > stop then [i]
     else if get' (i + 1) < lo ∨ hi < get' (i + 1) then [i, i + 1]
     else if (List.range (need - 2)).all
         (fun k => Nat.land (get' (i + 2 + k)).toNat 0xC0 = 0x80) then
       ([i, i + 1] ++ strictContinuationReads get' i need) ++
         ((List.range need).map (fun k => i + k))
     else [i, i + 1] ++ strictContinuationReads get' i need) =
    (if i + need > stop then [i]
     else if get (i + 1) < lo ∨ hi < get (i + 1) then [i, i + 1]
     else if (List.range (need - 2)).all
         (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) then
       ([i, i + 1] ++ strictContinuationReads get i need) ++
         ((List.range need).map (fun k => i + k))
     else [i, i + 1] ++ strictContinuationReads get i need) := by
  by_cases hcross : i + need > stop
  · have hngt : stop < i + need := by omega
    simp only [hngt, ↓reduceIte]
  · have hile : i + need ≤ stop := by omega
    have hngt : ¬ stop < i + need := by omega
    simp only [hngt, ↓reduceIte]
    have h1 : get' (i + 1) = get (i + 1) := hagree (i + 1) (by omega)
    rw [h1]
    by_cases hcont : get (i + 1) < lo ∨ hi < get (i + 1)
    · simp only [hcont, ↓reduceIte]
    · simp only [hcont, ↓reduceIte]
      have hall_eq :
          (List.range (need - 2)).all
              (fun k => Nat.land (get' (i + 2 + k)).toNat 0xC0 = 0x80) =
            (List.range (need - 2)).all
              (fun k => Nat.land (get (i + 2 + k)).toNat 0xC0 = 0x80) := by
        apply all_congr_mem_local
        intro k hk
        have hklt : k < need - 2 := List.mem_range.mp hk
        have e := hagree (i + 2 + k) (by omega)
        simp [e]
      have hcont_eq :
          strictContinuationReads get' i need = strictContinuationReads get i need :=
        strictContinuationReads_congr hagree hneed hile
      rw [hall_eq, hcont_eq]

private theorem utf8StepStrictReads_congr {get get' : Nat → UInt8}
    {i stop : Nat} (hagree : ∀ k, k < stop → get' k = get k) :
    utf8StepStrictReads get' i stop = utf8StepStrictReads get i stop := by
  unfold utf8StepStrictReads
  by_cases hge : i ≥ stop
  · simp [hge]
  · have hi : i < stop := by omega
    have hci : get' i = get i := hagree i hi
    rw [hci]
    simp only [hge, ↓reduceIte]
    by_cases hc : get i < 0x80
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rcases strictBounds_cases (get i) with hnone | h2 | h3 | h4
      · rw [hnone]
      · rcases h2 with ⟨lo, hi', hb, hlt⟩
        rw [hb]
        exact strictTailReads_congr hagree (by omega) (lo := lo) (hi := hi')
      · rcases h3 with ⟨lo, hi', hb, hlt⟩
        rw [hb]
        exact strictTailReads_congr hagree (by omega) (lo := lo) (hi := hi')
      · rcases h4 with ⟨lo, hi', hb⟩
        rw [hb]
        exact strictTailReads_congr hagree (by omega) (lo := lo) (hi := hi')

theorem utf8StepStrict_read_contract {p : Ptr} {m : Mem} {i «end» : Nat}
    (hread : ∀ k, k < «end» → p.Readable m k) :
    (∀ k ∈ utf8StepStrictReads (utf8MemByte p m) i «end»,
      k < «end» ∧ p.Readable m k) ∧
    (∀ get' : Nat → UInt8,
      (∀ k, k < «end» → get' k = utf8MemByte p m k) →
      utf8StepStrictReads get' i «end» =
        utf8StepStrictReads (utf8MemByte p m) i «end») := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hklt := utf8StepStrictReads_lt (utf8MemByte p m) i «end» k hk
    exact ⟨hklt, hread k hklt⟩
  · intro get' hget
    exact utf8StepStrictReads_congr hget

private def scanUtf8BodyReadsAux (get : Nat → UInt8) (len : Nat) :
    Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i =>
      if i < len then
        utf8StepStrictReads get i len ++
          match utf8StepStrictDenote get i len with
          | none => []
          | some (_, sl) =>
              scanUtf8BodyReadsAux get len fuel (i + sl)
      else []

/-- Read trace of the body scan, concatenating the strict step reads until
failure or end. -/
def scanUtf8BodyReads (get : Nat → UInt8) (len : Nat) : List Nat :=
  scanUtf8BodyReadsAux get len (len + 1) 0

private theorem scanUtf8BodyReadsAux_lt (get : Nat → UInt8) (len : Nat) :
    ∀ fuel i, ∀ k ∈ scanUtf8BodyReadsAux get len fuel i, k < len := by
  intro fuel
  induction fuel with
  | zero =>
      intro i k hk
      simp [scanUtf8BodyReadsAux] at hk
  | succ fuel ih =>
      intro i k hk
      simp only [scanUtf8BodyReadsAux] at hk
      by_cases hi : i < len
      · simp only [hi, ↓reduceIte] at hk
        cases hstep : utf8StepStrictDenote get i len with
        | none =>
            simp only [hstep] at hk
            simp only [List.append_nil] at hk
            exact utf8StepStrictReads_lt get i len k hk
        | some q =>
            rcases q with ⟨cp, sl⟩
            simp only [hstep] at hk
            rw [List.mem_append] at hk
            rcases hk with hstepReads | hrec
            · exact utf8StepStrictReads_lt get i len k hstepReads
            · exact ih (i + sl) k hrec
      · simp [hi] at hk

private theorem scanUtf8BodyReadsAux_congr {get get' : Nat → UInt8} {len : Nat}
    (hagree : ∀ k, k < len → get' k = get k) :
    ∀ fuel i, scanUtf8BodyReadsAux get' len fuel i =
      scanUtf8BodyReadsAux get len fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
      intro i
      simp only [scanUtf8BodyReadsAux]
      by_cases hi : i < len
      · simp only [hi, ↓reduceIte]
        rw [utf8StepStrictReads_congr hagree]
        rw [utf8StepStrictDenote_congr hagree]
        cases hstep : utf8StepStrictDenote get i len with
        | none => rfl
        | some q =>
            rcases q with ⟨cp, sl⟩
            simp only [hstep]
            rw [ih (i + sl)]
      · simp [hi]

theorem scanUtf8Body_read_contract {p : Ptr} {m : Mem} {len : Nat}
    (hread : ∀ k, k < len → p.Readable m k) :
    (∀ k ∈ scanUtf8BodyReads (utf8MemByte p m) len, k < len ∧ p.Readable m k) ∧
    (∀ get' : Nat → UInt8,
      (∀ k, k < len → get' k = utf8MemByte p m k) →
      scanUtf8BodyReads get' len = scanUtf8BodyReads (utf8MemByte p m) len) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    unfold scanUtf8BodyReads at hk
    have hklt := scanUtf8BodyReadsAux_lt (utf8MemByte p m) len (len + 1) 0 k hk
    exact ⟨hklt, hread k hklt⟩
  · intro get' hget
    unfold scanUtf8BodyReads
    exact scanUtf8BodyReadsAux_congr hget (len + 1) 0

/-! ## Non-vacuity witnesses for `utf8StepStrict` -/

theorem witness_utf8StepStrict_ascii :
    utf8StepStrictDenote (fun _ => 0x41) 0 1 = some (0x41, 1) := by
  decide

theorem witness_utf8StepStrict_valid2 :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xC2 else if k = 1 then 0xA2 else 0
    utf8StepStrictDenote get 0 2 = some (0xA2, 2) := by
  decide

theorem witness_utf8StepStrict_valid3 :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xE0 else if k = 1 then 0xA0 else if k = 2 then 0x80 else 0
    utf8StepStrictDenote get 0 3 = some (0x800, 3) := by
  decide

theorem witness_utf8StepStrict_valid4 :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xF0 else if k = 1 then 0x90
      else if k = 2 then 0x80 else if k = 3 then 0x80 else 0
    utf8StepStrictDenote get 0 4 = some (0x10000, 4) := by
  decide

theorem witness_utf8StepStrict_invalidLead :
    let get : Nat → UInt8 := fun k => if k = 0 then 0xC0 else 0
    utf8StepStrictDenote get 0 2 = none := by
  decide

theorem witness_utf8StepStrict_invalidContinuation :
    let get : Nat → UInt8 := fun k => if k = 0 then 0xC2 else 0x41
    utf8StepStrictDenote get 0 2 = none := by
  decide

theorem witness_utf8StepStrict_overlong :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xE0 else if k = 1 then 0x80
      else if k = 2 then 0x80 else 0
    utf8StepStrictDenote get 0 3 = none := by
  decide

theorem witness_utf8StepStrict_surrogate :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xED else if k = 1 then 0xA0
      else if k = 2 then 0x80 else 0
    utf8StepStrictDenote get 0 3 = none := by
  decide

theorem witness_utf8StepStrict_outOfRange :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xF4 else if k = 1 then 0x90
      else if k = 2 then 0x80 else if k = 3 then 0x80 else 0
    utf8StepStrictDenote get 0 4 = none := by
  decide

theorem witness_utf8StepStrict_crossing :
    utf8StepStrictDenote (fun _ => 0xC2) 0 1 = none := by
  decide

theorem witness_utf8StepStrict_pastEnd :
    utf8StepStrictDenote (fun _ => 0x41) 0 0 = none := by
  decide

/-! ## Non-vacuity witnesses for `scanUtf8Body` -/

theorem witness_scanUtf8Body_empty :
    scanUtf8BodyDenote (fun _ => 0) 0 = (0, 0, true) := by
  decide

theorem witness_scanUtf8Body_mixed :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0x41
      else if k = 1 then 0xC2
      else if k = 2 then 0xA2
      else if k = 3 then 0xF0
      else if k = 4 then 0x90
      else if k = 5 then 0x80
      else if k = 6 then 0x80
      else 0
    scanUtf8BodyDenote get 7 = (3, 0x10000, true) := by
  decide

theorem witness_scanUtf8Body_invalid :
    (let first : Nat → UInt8 := fun k => if k = 0 then 0xC0 else 0
     scanUtf8BodyDenote first 1 = (0, 0, false)) ∧
    (let mid : Nat → UInt8 := fun k =>
       if k = 0 then 0x41 else if k = 1 then 0xC0 else 0
     scanUtf8BodyDenote mid 2 = (0, 0, false)) := by
  decide

theorem witness_scanUtf8Body_congrPastLen :
    let getA : Nat → UInt8 := fun k => if k = 0 then 0x41 else 0
    let getB : Nat → UInt8 := fun k => if k = 0 then 0x41 else 0xFF
    scanUtf8BodyDenote getA 1 = scanUtf8BodyDenote getB 1 ∧
      scanUtf8BodyDenote getA 1 = (1, 0x41, true) := by
  decide

/-! ## Non-vacuity witnesses for read traces -/

theorem witness_utf8StepStrictReads_ascii :
    utf8StepStrictReads (fun _ => 0x41) 0 1 = [0] := by
  decide

theorem witness_utf8StepStrictReads_secondRejection :
    let get : Nat → UInt8 := fun k => if k = 0 then 0xC2 else 0x41
    utf8StepStrictReads get 0 2 = [0, 1] := by
  decide

theorem witness_utf8StepStrictReads_rejection :
    (let get : Nat → UInt8 := fun k =>
       if k = 0 then 0xE0 else if k = 1 then 0xA0
       else if k = 2 then 0xC0 else 0
     utf8StepStrictReads get 0 3 = [0, 1, 2] ∧ 2 ∈ utf8StepStrictReads get 0 3) ∧
    (let get : Nat → UInt8 := fun k =>
       if k = 0 then 0xE0 else if k = 1 then 0x80
       else if k = 2 then 0x80 else 0
     utf8StepStrictReads get 0 3 = [0, 1]) := by
  decide

theorem witness_utf8StepStrictReads_crossing :
    utf8StepStrictReads (fun _ => 0xC2) 0 1 = [0] := by
  decide

theorem witness_utf8StepStrictReads_success4 :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0xF0 else if k = 1 then 0x90
      else if k = 2 then 0x80 else if k = 3 then 0x80 else 0
    utf8StepStrictReads get 0 4 = [0, 1, 2, 3, 0, 1, 2, 3] := by
  decide

theorem witness_scanUtf8BodyReads_empty :
    scanUtf8BodyReads (fun _ => 0) 0 = [] := by
  decide

theorem witness_scanUtf8BodyReads_mixed :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0x41
      else if k = 1 then 0xC2
      else if k = 2 then 0xA2
      else if k = 3 then 0xF0
      else if k = 4 then 0x90
      else if k = 5 then 0x80
      else if k = 6 then 0x80
      else 0
    scanUtf8BodyReads get 7 = [0, 1, 2, 1, 2, 3, 4, 5, 6, 3, 4, 5, 6] := by
  decide

theorem witness_scanUtf8BodyReads_invalid :
    let get : Nat → UInt8 := fun k =>
      if k = 0 then 0x41 else if k = 1 then 0xC0 else 0
    scanUtf8BodyReads get 2 = [0, 1] := by
  decide

theorem witness_scanUtf8BodyReads_congrPastLen :
    let getA : Nat → UInt8 := fun k => if k = 0 then 0x41 else 0
    let getB : Nat → UInt8 := fun k => if k = 0 then 0x41 else 0xFF
    scanUtf8BodyReads getA 1 = scanUtf8BodyReads getB 1 ∧
      scanUtf8BodyReads getA 1 = [0] := by
  decide

/-! ## Axiom census -/

#print axioms utf8StepStrictDenote
#print axioms utf8StepStrict_contract
#print axioms scanUtf8BodyAux
#print axioms scanUtf8BodyDenote
#print axioms ScanTrace
#print axioms ScanFail
#print axioms scanUtf8Body_contract
#print axioms witness_utf8StepStrict_ascii
#print axioms witness_utf8StepStrict_valid2
#print axioms witness_utf8StepStrict_valid3
#print axioms witness_utf8StepStrict_valid4
#print axioms witness_utf8StepStrict_invalidLead
#print axioms witness_utf8StepStrict_invalidContinuation
#print axioms witness_utf8StepStrict_overlong
#print axioms witness_utf8StepStrict_surrogate
#print axioms witness_utf8StepStrict_outOfRange
#print axioms witness_utf8StepStrict_crossing
#print axioms witness_utf8StepStrict_pastEnd
#print axioms witness_scanUtf8Body_empty
#print axioms witness_scanUtf8Body_mixed
#print axioms witness_scanUtf8Body_invalid
#print axioms witness_scanUtf8Body_congrPastLen
#print axioms utf8StepStrictReads
#print axioms utf8StepStrict_read_contract
#print axioms scanUtf8BodyReads
#print axioms scanUtf8Body_read_contract
#print axioms witness_utf8StepStrictReads_ascii
#print axioms witness_utf8StepStrictReads_secondRejection
#print axioms witness_utf8StepStrictReads_rejection
#print axioms witness_utf8StepStrictReads_crossing
#print axioms witness_utf8StepStrictReads_success4
#print axioms witness_scanUtf8BodyReads_empty
#print axioms witness_scanUtf8BodyReads_mixed
#print axioms witness_scanUtf8BodyReads_invalid
#print axioms witness_scanUtf8BodyReads_congrPastLen
