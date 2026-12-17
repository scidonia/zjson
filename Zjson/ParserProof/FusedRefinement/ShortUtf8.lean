/-
# The source `shortUtf8` model

A transcription of the fused parser's in-place UTF-8 check over M1 memory.
The source lead-byte table, truncation check, second-byte range check, and
continuation loop are mirrored; `DocPtr.loadByte?` exposes a failed load as
`none` instead of defaulting.
-/
import Zjson.ParserProof.FusedRefinement.MemorySafety
import Zjson.ParserProof.ModelFused.Bytes

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.ParserProof.ModelFused
open Zjson.Theory.ZigSubset.MemoryModel

structure Utf8Lead where
  need : Nat
  lo : UInt8
  hi : UInt8
deriving Repr, DecidableEq

def utf8Lead? (c : UInt8) : Option Utf8Lead :=
  if 0xC2 ≤ c ∧ c ≤ 0xDF then some ⟨2, 0x80, 0xBF⟩
  else if c = 0xE0 then some ⟨3, 0xA0, 0xBF⟩
  else if 0xE1 ≤ c ∧ c ≤ 0xEC then some ⟨3, 0x80, 0xBF⟩
  else if c = 0xED then some ⟨3, 0x80, 0x9F⟩
  else if 0xEE ≤ c ∧ c ≤ 0xEF then some ⟨3, 0x80, 0xBF⟩
  else if c = 0xF0 then some ⟨4, 0x90, 0xBF⟩
  else if 0xF1 ≤ c ∧ c ≤ 0xF3 then some ⟨4, 0x80, 0xBF⟩
  else if c = 0xF4 then some ⟨4, 0x80, 0x8F⟩
  else none

theorem utf8Lead?_need {c : UInt8} {l : Utf8Lead}
    (h : utf8Lead? c = some l) : 2 ≤ l.need := by
  unfold utf8Lead? at h
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  split at h
  · simp only [Option.some.injEq] at h; subst l; decide
  · simp at h

@[simp] theorem uint8_out_of_range {a lo hi : UInt8} :
    (a < lo ∨ hi < a) ↔ ¬ (lo ≤ a ∧ a ≤ hi) := by
  have hlt : ∀ x y : UInt8, x < y ↔ x.toNat < y.toNat := fun _ _ => UInt8.lt_iff_toNat_lt
  have hle : ∀ x y : UInt8, x ≤ y ↔ x.toNat ≤ y.toNat := fun _ _ => UInt8.le_iff_toNat_le
  constructor
  · rintro (h | h) hcon
    · have h' := (hlt a lo).mp h
      have h1 := (hle lo a).mp hcon.1
      omega
    · have h' := (hlt hi a).mp h
      have h2 := (hle a hi).mp hcon.2
      omega
  · intro h
    by_cases h1 : lo ≤ a
    · have h2 : ¬ a ≤ hi := fun h2 => h ⟨h1, h2⟩
      have h2' : ¬ a.toNat ≤ hi.toNat := by
        intro hh; exact h2 ((hle a hi).mpr hh)
      exact Or.inr ((hlt hi a).mpr (by omega))
    · have h1' : ¬ lo.toNat ≤ a.toNat := by
        intro hh; exact h1 ((hle lo a).mpr hh)
      exact Or.inl ((hlt a lo).mpr (by omega))

def isContByte (b : UInt8) : Bool := decide (0x80 ≤ b ∧ b ≤ 0xBF)

theorem isContByte_eq_true {b : UInt8} :
    isContByte b = true ↔ 0x80 ≤ b ∧ b ≤ 0xBF := by
  unfold isContByte
  simp

def shortUtf8ContPureGo (bs : Bytes) (i need : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
      if k < need then
        match bs[i + k]? with
        | some b => isContByte b && shortUtf8ContPureGo bs i need fuel (k + 1)
        | none => false
      else true

def shortUtf8ContPure (bs : Bytes) (i need : Nat) : Bool :=
  shortUtf8ContPureGo bs i need (need - 2) 2

def shortUtf8UnitPure (bs : Bytes) (i : Nat) : Option Nat :=
  match bs[i]? with
  | none => none
  | some c =>
      if c < 0x80 then some (i + 1)
      else
        match utf8Lead? c with
        | none => none
        | some l =>
            if bs.size < i + l.need then none
            else
              match bs[i + 1]? with
              | none => none
              | some second =>
                  if second < l.lo ∨ l.hi < second then none
                  else if shortUtf8ContPure bs i l.need then some (i + l.need)
                  else none

/-- Continuation-byte check over M1 memory.  `none` records a failed load. -/
def shortUtf8Tail? (d : DocPtr) (m : Mem) (i need : Nat) :
    Nat → Nat → Option Bool
  | 0, _ => some true
  | fuel + 1, k =>
      if k < need then
        match d.loadByte? m (i + k) with
        | none => none
        | some b =>
            if isContByte b then shortUtf8Tail? d m i need fuel (k + 1)
            else some false
      else some true

/-- One `shortUtf8` unit over memory: outer `none` is a load fault, inner `none`
is an invalid UTF-8 sequence, and `some j` is the next position. -/
def shortUtf8Unit? (d : DocPtr) (m : Mem) (i : Nat) : Option (Option Nat) :=
  match d.loadByte? m i with
  | none => none
  | some c =>
      if c < 0x80 then some (some (i + 1))
      else
        match utf8Lead? c with
        | none => some none
        | some l =>
            if d.len < i + l.need then some none
            else
              match d.loadByte? m (i + 1) with
              | none => none
              | some second =>
                  if second < l.lo ∨ l.hi < second then some none
                  else
                    match shortUtf8Tail? d m i l.need (l.need - 2) 2 with
                    | none => none
                    | some ok =>
                        if ok then some (some (i + l.need)) else some none

/-- The whole-document loop, bounded by `fuel` units. -/
def shortUtf8FromFuel? (d : DocPtr) (m : Mem) :
    Nat → Nat → Option Bool
  | 0, i => some (decide (i ≥ d.len))
  | fuel + 1, i =>
      if i ≥ d.len then some true
      else
        match shortUtf8Unit? d m i with
        | some (some j) => shortUtf8FromFuel? d m fuel j
        | some none => some false
        | none => none

def shortUtf8From? (d : DocPtr) (m : Mem) (i : Nat) : Option Bool :=
  shortUtf8FromFuel? d m d.len i

def shortUtf8 (d : DocPtr) (m : Mem) : Option Bool :=
  shortUtf8From? d m 0

theorem shortUtf8ContPure_2 (bs : Bytes) (i : Nat) :
    shortUtf8ContPure bs i 2 = true := by
  unfold shortUtf8ContPure
  simp [shortUtf8ContPureGo]

theorem shortUtf8ContPure_3 (bs : Bytes) (i : Nat) :
    shortUtf8ContPure bs i 3 =
      (match bs[i + 2]? with
       | some b => isContByte b
       | none => false) := by
  cases h : bs[i + 2]? <;> simp [shortUtf8ContPure, shortUtf8ContPureGo, h]

theorem shortUtf8ContPure_4 (bs : Bytes) (i : Nat) :
    shortUtf8ContPure bs i 4 =
      (match bs[i + 2]? with
       | some b2 =>
           isContByte b2 &&
             (match bs[i + 3]? with
              | some b3 => isContByte b3
              | none => false)
       | none => false) := by
  cases h2 : bs[i + 2]? with
  | none => simp [shortUtf8ContPure, shortUtf8ContPureGo, h2]
  | some b2 =>
      cases h3 : bs[i + 3]? with
      | none => simp [shortUtf8ContPure, shortUtf8ContPureGo, h2, h3]
      | some b3 => simp [shortUtf8ContPure, shortUtf8ContPureGo, h2, h3]

/-- The input-buffer load agreement: a readable byte is exactly the byte the
document's `Bytes` image holds. -/
theorem DocPtr.loadByte?_eq_agrees {d : DocPtr} {m : Mem} {bs : Bytes}
    (h : d.Agrees m bs) {i : Nat} (hi : i < d.len) :
    d.loadByte? m i = bs[i]? := h.2 i hi

theorem getElem?_some_of_lt {bs : Bytes} {i : Nat} (hi : i < bs.size) :
    ∃ b : UInt8, bs[i]? = some b :=
  ⟨bs[i], ByteString.getElem?_eq_getElem hi⟩

theorem shortUtf8ContMem_eq {d : DocPtr} {m : Mem} {bs : Bytes}
    (h : d.Agrees m bs) (i need fuel k : Nat)
    (hbound : i + need ≤ bs.size) (hfk : k + fuel = need) :
    shortUtf8Tail? d m i need fuel k =
      some (shortUtf8ContPureGo bs i need fuel k) := by
  induction fuel generalizing k with
  | zero =>
      have hk : ¬ (k < need) := by omega
      simp [shortUtf8Tail?, shortUtf8ContPureGo, hk]
  | succ fuel ih =>
      by_cases hk : k < need
      · have hklt : i + k < bs.size := by omega
        obtain ⟨b, hb⟩ := getElem?_some_of_lt hklt
        have hlen : d.len = bs.size := by
          simpa [ByteString.length_eq_size] using h.1
        have hik : i + k < d.len := by
          rw [hlen]; omega
        unfold shortUtf8Tail? shortUtf8ContPureGo
        rw [if_pos hk, if_pos hk, h.2 (i + k) hik, hb]
        by_cases hc : isContByte b = true
        · simp only [hc, ite_true, Bool.true_and]
          exact ih (k + 1) (by omega)
        · have hc' : isContByte b = false := by cases hcb : isContByte b <;> simp_all
          simp [hc']
      · have hk' : ¬ (k < need) := hk
        unfold shortUtf8Tail? shortUtf8ContPureGo
        rw [if_neg hk, if_neg hk']

theorem shortUtf8ContMem_eq' {d : DocPtr} {m : Mem} {bs : Bytes}
    (h : d.Agrees m bs) (i need : Nat) (hneed : 2 ≤ need)
    (hbound : i + need ≤ bs.size) :
    shortUtf8Tail? d m i need (need - 2) 2 =
      some (shortUtf8ContPure bs i need) := by
  unfold shortUtf8ContPure
  exact shortUtf8ContMem_eq h i need (need - 2) 2 hbound (by omega)

theorem shortUtf8Unit_mem_eq {d : DocPtr} {m : Mem} {bs : Bytes} {i : Nat}
    (h : d.Agrees m bs) (hi : i < bs.size) :
    shortUtf8Unit? d m i = some (shortUtf8UnitPure bs i) := by
  have hlen : d.len = bs.size := h.1
  obtain ⟨c, hc⟩ := getElem?_some_of_lt hi
  have hid : i < d.len := by omega
  unfold shortUtf8Unit? shortUtf8UnitPure
  rw [h.2 i hid, hc]
  dsimp only
  by_cases hlt : c < 0x80
  · simp [hlt]
  · rw [if_neg hlt, if_neg hlt, hlen]
    cases hl : utf8Lead? c with
    | none => simp [hl]
    | some l =>
        simp only [hl]
        by_cases hb : bs.size < i + l.need
        · simp [hb]
        · have hle : i + l.need ≤ bs.size := Nat.le_of_not_lt hb
          have hneed : 2 ≤ l.need := utf8Lead?_need hl
          have hi1 : i + 1 < bs.size := by omega
          obtain ⟨second, hsec⟩ := getElem?_some_of_lt hi1
          have hi1d : i + 1 < d.len := by rw [hlen]; omega
          rw [if_neg hb]
          rw [h.2 (i + 1) hi1d, hsec]
          dsimp only
          by_cases hr : second < l.lo ∨ l.hi < second
          · simp [hr]
          · rw [if_neg hr, if_neg hr]
            have htail := shortUtf8ContMem_eq' h i l.need hneed hle
            rw [htail]
            by_cases hcont : shortUtf8ContPure bs i l.need
            · simp [hcont, if_neg hb]
            · have hcf : shortUtf8ContPure bs i l.need = false := by
                cases h : shortUtf8ContPure bs i l.need <;> simp_all
              simp [hcf, if_neg hb]

/-! ## The lead-table cases -/

theorem utf8Lead?_none_conditions {c : UInt8} (h : utf8Lead? c = none) :
    ¬ (0xC2 ≤ c ∧ c ≤ 0xDF) ∧ ¬ (c = 0xE0) ∧
    ¬ (0xE1 ≤ c ∧ c ≤ 0xEC) ∧ ¬ (c = 0xED) ∧
    ¬ (0xEE ≤ c ∧ c ≤ 0xEF) ∧ ¬ (c = 0xF0) ∧
    ¬ (0xF1 ≤ c ∧ c ≤ 0xF3) ∧ ¬ (c = 0xF4) := by
  have n1 : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF) := by
    intro h1; simp [utf8Lead?, h1] at h
  have n2 : ¬ (c = 0xE0) := by
    intro h2; simp [utf8Lead?, n1, h2] at h
  have n3 : ¬ (0xE1 ≤ c ∧ c ≤ 0xEC) := by
    intro h3; simp [utf8Lead?, n1, n2, h3] at h
  have n4 : ¬ (c = 0xED) := by
    intro h4; simp [utf8Lead?, n1, n2, n3, h4] at h
  have n5 : ¬ (0xEE ≤ c ∧ c ≤ 0xEF) := by
    intro h5; simp [utf8Lead?, n1, n2, n3, n4, h5] at h
  have n6 : ¬ (c = 0xF0) := by
    intro h6; simp [utf8Lead?, n1, n2, n3, n4, n5, h6] at h
  have n7 : ¬ (0xF1 ≤ c ∧ c ≤ 0xF3) := by
    intro h7; simp [utf8Lead?, n1, n2, n3, n4, n5, n6, h7] at h
  have n8 : ¬ (c = 0xF4) := by
    intro h8; simp [utf8Lead?, n1, n2, n3, n4, n5, n6, n7, h8] at h
  exact ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩

theorem utf8Lead?_cases {c : UInt8} {l : Utf8Lead}
    (h : utf8Lead? c = some l) :
    (0xC2 ≤ c ∧ c ≤ 0xDF ∧ l = ⟨2, 0x80, 0xBF⟩) ∨
    (c = 0xE0 ∧ l = ⟨3, 0xA0, 0xBF⟩) ∨
    (0xE1 ≤ c ∧ c ≤ 0xEC ∧ l = ⟨3, 0x80, 0xBF⟩) ∨
    (c = 0xED ∧ l = ⟨3, 0x80, 0x9F⟩) ∨
    (0xEE ≤ c ∧ c ≤ 0xEF ∧ l = ⟨3, 0x80, 0xBF⟩) ∨
    (c = 0xF0 ∧ l = ⟨4, 0x90, 0xBF⟩) ∨
    (0xF1 ≤ c ∧ c ≤ 0xF3 ∧ l = ⟨4, 0x80, 0xBF⟩) ∨
    (c = 0xF4 ∧ l = ⟨4, 0x80, 0x8F⟩) := by
  unfold utf8Lead? at h
  by_cases h1 : 0xC2 ≤ c ∧ c ≤ 0xDF
  · rw [if_pos h1] at h
    injection h with hl
    exact Or.inl ⟨h1.1, h1.2, hl.symm⟩
  · rw [if_neg h1] at h
    by_cases h2 : c = 0xE0
    · rw [if_pos h2] at h
      injection h with hl
      exact Or.inr (Or.inl ⟨h2, hl.symm⟩)
    · rw [if_neg h2] at h
      by_cases h3 : 0xE1 ≤ c ∧ c ≤ 0xEC
      · rw [if_pos h3] at h
        injection h with hl
        exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, hl.symm⟩))
      · rw [if_neg h3] at h
        by_cases h4 : c = 0xED
        · rw [if_pos h4] at h
          injection h with hl
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hl.symm⟩)))
        · rw [if_neg h4] at h
          by_cases h5 : 0xEE ≤ c ∧ c ≤ 0xEF
          · rw [if_pos h5] at h
            injection h with hl
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1, h5.2, hl.symm⟩))))
          · rw [if_neg h5] at h
            by_cases h6 : c = 0xF0
            · rw [if_pos h6] at h
              injection h with hl
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, hl.symm⟩)))))
            · rw [if_neg h6] at h
              by_cases h7 : 0xF1 ≤ c ∧ c ≤ 0xF3
              · rw [if_pos h7] at h
                injection h with hl
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨h7.1, h7.2, hl.symm⟩))))))
              · rw [if_neg h7] at h
                by_cases h8 : c = 0xF4
                · rw [if_pos h8] at h
                  injection h with hl
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨h8, hl.symm⟩))))))
                · rw [if_neg h8] at h
                  simp at h

theorem unitStep_none {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c) (hlt : ¬ c < 0x80)
    (hl : utf8Lead? c = none) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := utf8Lead?_none_conditions hl
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  simp [utf8Step, dite_eq_left hi, hc, if_neg hlt,
    if_neg n1, if_neg n2, if_neg n3, if_neg n4,
    if_neg n5, if_neg n6, if_neg n7, if_neg n8]

theorem unitStep_two {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c)
    (h2 : 0xC2 ≤ c ∧ c ≤ 0xDF) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  have hlt : ¬ c < 0x80 := by
    intro h
    have h' : c.toNat < 128 := by simpa using (UInt8.lt_iff_toNat_lt.mp h)
    have h2' : 194 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h2.1)
    omega
  have hl : utf8Lead? c = some ⟨2, 0x80, 0xBF⟩ := by
    unfold utf8Lead?; rw [if_pos h2]
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  by_cases hlen : bs.size < i + 2
  · have hle : ¬ i + 2 ≤ bs.size := by omega
    cases hb : bs[i + 1]? with
    | none =>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_pos h2, hlen, hle, hb]
    | some b =>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_pos h2, hlen, hle, hb]
  · have hle : i + 2 ≤ bs.size := by omega
    cases hb : bs[i + 1]? with
    | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_pos h2, hb, hle]
    | some b =>
        by_cases hr : 0x80 ≤ b ∧ b ≤ 0xBF
        · have hnot : ¬ (b < 0x80 ∨ 0xBF < b) := by
            rw [uint8_out_of_range]
            intro hh; exact hh hr
          have hcont : shortUtf8ContPure bs i 2 = true := shortUtf8ContPure_2 bs i
          simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_pos h2, hb,
            hr, hnot, hcont, hlen, hle]
        · have hnot : b < 0x80 ∨ 0xBF < b :=
            (uint8_out_of_range (a := b) (lo := 0x80) (hi := 0xBF)).mpr hr
          simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_pos h2, hb,
            hr, hnot, hlen, hle]

theorem unitStep_e0 {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c) (hc0 : c = 0xE0) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  subst hc0
  have hlt : ¬ (0xE0 : UInt8) < 0x80 := by decide
  have h2not : ¬ (0xC2 ≤ (0xE0 : UInt8) ∧ (0xE0 : UInt8) ≤ 0xDF) := by decide
  have hl : utf8Lead? 0xE0 = some ⟨3, 0xA0, 0xBF⟩ := by
    unfold utf8Lead?; simp
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  by_cases hlen : bs.size < i + 3
  · have hle : ¬ i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none =>
        cases hb2 : bs[i + 2]? <;>
          simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
            hlen, hle, hb1, hb2]
    | some b1 =>
        cases hb2 : bs[i + 2]? <;>
          simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
            hlen, hle, hb1, hb2]
  · have hle : i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
        hb1, hle]
    | some b1 =>
        by_cases hr1 : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF
        · cases hb2 : bs[i + 2]? with
          | none =>
              simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                hb1, hr1, hb2, shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              by_cases hr2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · have hcont : shortUtf8ContPure bs i 3 = true := by
                  rw [shortUtf8ContPure_3, hb2]
                  simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  hb1, hr1, hb2, hr2, hcont, hlen, hle]
              · have hnot2 : ¬ (0x80 ≤ b2 ∧ b2 ≤ 0xBF) := hr2
                have hcont : shortUtf8ContPure bs i 3 = false := by
                  rw [shortUtf8ContPure_3, hb2]
                  simp [isContByte, hnot2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  hb1, hr1, hb2, hr2, hnot2, hcont, hlen, hle]
        · have hnot1 : ¬ (0xA0 ≤ b1 ∧ b1 ≤ 0xBF) := hr1
          cases hb2 : bs[i + 2]? with
          | none =>
              simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                hb1, hr1, hnot1, hb2, shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              simp only [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                hb1, hr1, hb2, hlen, hle]
              have hfalse : ¬ (0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧
                  0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ True) := by
                intro h
                exact hnot1 ⟨h.1, h.2.1⟩
              rw [if_neg hfalse]
              simp [shortUtf8ContPure_3, hnot1]

theorem unitStep_e1ec {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c)
    (h0 : 0xE1 ≤ c) (h1 : c ≤ 0xEC) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  have hlt : ¬ c < 0x80 := by
    intro h
    have h' : c.toNat < 128 := by simpa using (UInt8.lt_iff_toNat_lt.mp h)
    have h0' : 225 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    omega
  have h2not : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF) := by
    intro h
    have h0' : 225 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    have hle : c.toNat ≤ 223 := by simpa using (UInt8.le_iff_toNat_le.mp h.2)
    omega
  have hne : c ≠ 0xE0 := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hcur : 0xE1 ≤ c ∧ c ≤ 0xEC := ⟨h0, h1⟩
  have hl : utf8Lead? c = some ⟨3, 0x80, 0xBF⟩ := by
    unfold utf8Lead?; rw [if_neg h2not, if_neg hne, if_pos hcur]
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  by_cases hlen : bs.size < i + 3
  · have hle : ¬ i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => cases hb2 : bs[i + 2]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_pos hcur, hlen, hle, hb1, hb2]
    | some b1 => cases hb2 : bs[i + 2]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_pos hcur, hlen, hle, hb1, hb2]
  · have hle : i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
        if_neg hne, if_pos hcur, hb1, hle]
    | some b1 =>
        by_cases hr1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF
        · cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_pos hcur, hb1, hr1, hb2, shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              by_cases hr2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · have hcont : shortUtf8ContPure bs i 3 = true := by
                  rw [shortUtf8ContPure_3, hb2]; simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_pos hcur, hb1, hr1, hb2, hr2, hcont, hlen, hle]
              · have hcont : shortUtf8ContPure bs i 3 = false := by
                  rw [shortUtf8ContPure_3, hb2]; simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_pos hcur, hb1, hr1, hb2, hr2, hcont, hlen, hle]
        · have hnot1 : ¬ (0x80 ≤ b1 ∧ b1 ≤ 0xBF) := hr1
          cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_pos hcur, hb1, hr1, hnot1, hb2,
              shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              simp only [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                if_neg hne, if_pos hcur, hb1, hr1, hb2, hlen, hle]
              have hfalse : ¬ (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧
                  0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ True) := by
                intro h; exact hnot1 ⟨h.1, h.2.1⟩
              rw [if_neg hfalse]
              simp [shortUtf8ContPure_3, hnot1]

theorem unitStep_ed {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c) (hc0 : c = 0xED) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  subst hc0
  have hlt : ¬ (0xED : UInt8) < 0x80 := by decide
  have h2not : ¬ (0xC2 ≤ (0xED : UInt8) ∧ (0xED : UInt8) ≤ 0xDF) := by decide
  have hne : (0xED : UInt8) ≠ 0xE0 := by decide
  have h3not : ¬ (0xE1 ≤ (0xED : UInt8) ∧ (0xED : UInt8) ≤ 0xEC) := by decide
  have hl : utf8Lead? 0xED = some ⟨3, 0x80, 0x9F⟩ := by
    unfold utf8Lead?; simp
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  by_cases hlen : bs.size < i + 3
  · have hle : ¬ i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => cases hb2 : bs[i + 2]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_neg h3not, hlen, hle, hb1, hb2]
    | some b1 => cases hb2 : bs[i + 2]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_neg h3not, hlen, hle, hb1, hb2]
  · have hle : i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
        if_neg hne, if_neg h3not, hb1, hle]
    | some b1 =>
        by_cases hr1 : 0x80 ≤ b1 ∧ b1 ≤ 0x9F
        · cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_neg h3not, hb1, hr1, hb2, shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              by_cases hr2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · have hcont : shortUtf8ContPure bs i 3 = true := by
                  rw [shortUtf8ContPure_3, hb2]; simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_neg h3not, hb1, hr1, hb2, hr2, hcont, hlen, hle]
              · have hcont : shortUtf8ContPure bs i 3 = false := by
                  rw [shortUtf8ContPure_3, hb2]; simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_neg h3not, hb1, hr1, hb2, hr2, hcont, hlen, hle]
        · have hnot1 : ¬ (0x80 ≤ b1 ∧ b1 ≤ 0x9F) := hr1
          cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_neg h3not, hb1, hr1, hnot1, hb2,
              shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              simp only [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                if_neg hne, if_neg h3not, hb1, hr1, hb2, hlen, hle]
              have hfalse : ¬ (0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧
                  0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ True) := by
                intro h; exact hnot1 ⟨h.1, h.2.1⟩
              rw [if_neg hfalse]
              simp [shortUtf8ContPure_3, hnot1]

theorem unitStep_eeef {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c)
    (h0 : 0xEE ≤ c) (h1 : c ≤ 0xEF) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  have hlt : ¬ c < 0x80 := by
    intro h
    have h' : c.toNat < 128 := by simpa using (UInt8.lt_iff_toNat_lt.mp h)
    have h0' : 238 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    omega
  have h2not : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF) := by
    intro h
    have h0' : 238 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    have hle : c.toNat ≤ 223 := by simpa using (UInt8.le_iff_toNat_le.mp h.2)
    omega
  have hne : c ≠ 0xE0 := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have h3not : ¬ (0xE1 ≤ c ∧ c ≤ 0xEC) := by
    intro h
    have h0' : 238 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    have hle : c.toNat ≤ 236 := by simpa using (UInt8.le_iff_toNat_le.mp h.2)
    omega
  have hneED : c ≠ 0xED := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hcur : 0xEE ≤ c ∧ c ≤ 0xEF := ⟨h0, h1⟩
  have hl : utf8Lead? c = some ⟨3, 0x80, 0xBF⟩ := by
    unfold utf8Lead?; rw [if_neg h2not, if_neg hne, if_neg h3not,
      if_neg hneED, if_pos hcur]
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  by_cases hlen : bs.size < i + 3
  · have hle : ¬ i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => cases hb2 : bs[i + 2]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
          hlen, hle, hb1, hb2]
    | some b1 => cases hb2 : bs[i + 2]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
          hlen, hle, hb1, hb2]
  · have hle : i + 3 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
        if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur, hb1, hle]
    | some b1 =>
        by_cases hr1 : 0x80 ≤ b1 ∧ b1 ≤ 0xBF
        · cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
              hb1, hr1, hb2, shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              by_cases hr2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · have hcont : shortUtf8ContPure bs i 3 = true := by
                  rw [shortUtf8ContPure_3, hb2]; simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
                  hb1, hr1, hb2, hr2, hcont, hlen, hle]
              · have hcont : shortUtf8ContPure bs i 3 = false := by
                  rw [shortUtf8ContPure_3, hb2]; simp [isContByte, hr2]
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
                  hb1, hr1, hb2, hr2, hcont, hlen, hle]
        · have hnot1 : ¬ (0x80 ≤ b1 ∧ b1 ≤ 0xBF) := hr1
          cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
              hb1, hr1, hnot1, hb2, shortUtf8ContPure_3, hlen, hle]
          | some b2 =>
              simp only [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                if_neg hne, if_neg h3not, if_neg hneED, if_pos hcur,
                hb1, hr1, hb2, hlen, hle]
              have hfalse : ¬ (0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧
                  0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ True) := by
                intro h; exact hnot1 ⟨h.1, h.2.1⟩
              rw [if_neg hfalse]
              simp [shortUtf8ContPure_3, hnot1]

theorem unitStep_f0 {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c) (hc0 : c = 0xF0) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  subst hc0
  have hlt : ¬ (0xF0 : UInt8) < 0x80 := by decide
  have h2not : ¬ (0xC2 ≤ (0xF0 : UInt8) ∧ (0xF0 : UInt8) ≤ 0xDF) := by decide
  have hne : (0xF0 : UInt8) ≠ 0xE0 := by decide
  have h3not : ¬ (0xE1 ≤ (0xF0 : UInt8) ∧ (0xF0 : UInt8) ≤ 0xEC) := by decide
  have hneED : (0xF0 : UInt8) ≠ 0xED := by decide
  have h5not : ¬ (0xEE ≤ (0xF0 : UInt8) ∧ (0xF0 : UInt8) ≤ 0xEF) := by decide
  have hcur : (0xF0 : UInt8) = 0xF0 := rfl
  have hl : utf8Lead? 0xF0 = some ⟨4, 0x90, 0xBF⟩ := by
    unfold utf8Lead?; simp
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  by_cases hlen : bs.size < i + 4
  · have hle : ¬ i + 4 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => cases hb2 : bs[i + 2]? <;> cases hb3 : bs[i + 3]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
          hlen, hle, hb1, hb2, hb3]
    | some b1 => cases hb2 : bs[i + 2]? <;> cases hb3 : bs[i + 3]? <;>
        simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
          if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
          hlen, hle, hb1, hb2, hb3]
  · have hle : i + 4 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
        if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
        hb1, hle]
    | some b1 =>
        by_cases hr1 : 0x90 ≤ b1 ∧ b1 ≤ 0xBF
        · cases hb2 : bs[i + 2]? with
          | none => simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
              if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
              hb1, hr1, hb2, shortUtf8ContPure_4, hlen, hle]
          | some b2 =>
              by_cases hr2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · cases hb3 : bs[i + 3]? with
                | none =>
                    simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                      if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not,
                      if_pos hcur, hb1, hr1, hb2, hr2, hb3,
                      shortUtf8ContPure_4, hlen, hle]
                | some b3 =>
                    by_cases hr3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF
                    · have hcont : shortUtf8ContPure bs i 4 = true := by
                        rw [shortUtf8ContPure_4, hb2, hb3]
                        simp [isContByte, hr2, hr3]
                      simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                        if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not,
                        if_pos hcur, hb1, hr1, hb2, hr2, hb3, hr3, hcont, hlen, hle]
                    · have hcont : shortUtf8ContPure bs i 4 = false := by
                        rw [shortUtf8ContPure_4, hb2, hb3]
                        simp [isContByte, hr2, hr3]
                      simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                        if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not,
                        if_pos hcur, hb1, hr1, hb2, hr2, hb3, hr3, hcont, hlen, hle]
              · have hcont : shortUtf8ContPure bs i 4 = false := by
                  cases hb3 : bs[i + 3]? <;>
                    simp [shortUtf8ContPure_4, hb2, hb3, isContByte, hr2]
                cases hb3 : bs[i + 3]? with
                | none =>
                    simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                      if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not,
                      if_pos hcur, hb1, hr1, hb2, hr2, hb3, hcont, hlen, hle]
                | some b3 =>
                    simp only [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                      if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not,
                      if_pos hcur, hb1, hr1, hb2, hb3, hlen, hle,
                      and_true, true_and]
                    have hfalse : ¬ (0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                        0x80 ≤ b3 ∧ b3 ≤ 0xBF) := by
                      intro h; exact hr2 ⟨h.1, h.2.1⟩
                    rw [if_neg hfalse]
                    simp [shortUtf8ContPure_4, hr2, hcont]
        · have hnot1 : ¬ (0x90 ≤ b1 ∧ b1 ≤ 0xBF) := hr1
          cases hb2 : bs[i + 2]? with
          | none =>
              cases hb3 : bs[i + 3]? <;>
                simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                  if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
                  hb1, hr1, hnot1, hb2, hb3, shortUtf8ContPure_4, hlen, hle]
          | some b2 =>
              cases hb3 : bs[i + 3]? with
              | none =>
                  simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                    if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
                    hb1, hr1, hnot1, hb2, hb3, shortUtf8ContPure_4, hlen, hle]
              | some b3 =>
                  simp only [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
                    if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_pos hcur,
                    hb1, hr1, hb2, hb3, hlen, hle, and_true, true_and]
                  have hfalse : ¬ (0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧
                      0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧ b3 ≤ 0xBF) := by
                    intro h; exact hnot1 ⟨h.1, h.2.1⟩
                  rw [if_neg hfalse]
                  simp [shortUtf8ContPure_4, hnot1]

theorem unitStep_four_generic {bs : Bytes} {i : Nat} {c : UInt8} {lo hi : UInt8}
    (hi_le : i < bs.size) (hc : bs[i]? = some c)
    (hlt : ¬ c < 0x80)
    (hl : utf8Lead? c = some ⟨4, lo, hi⟩)
    (hcp : UInt8 → UInt8 → UInt8 → Nat)
    (hstep : utf8Step bs i bs.size =
      (match bs[i + 1]?, bs[i + 2]?, bs[i + 3]? with
       | some b1, some b2, some b3 =>
           if lo ≤ b1 ∧ b1 ≤ hi ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
              0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ bs.size then
             some (hcp b1 b2 b3, 4)
           else none
       | _, _, _ => none)) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  unfold shortUtf8UnitPure
  rw [hc]
  dsimp only
  rw [if_neg hlt, hl]
  dsimp only
  rw [hstep]
  by_cases hlen : bs.size < i + 4
  · have hle : ¬ i + 4 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => cases hb2 : bs[i + 2]? <;> cases hb3 : bs[i + 3]? <;>
        simp [hlen, hle, hb1, hb2, hb3]
    | some b1 => cases hb2 : bs[i + 2]? <;> cases hb3 : bs[i + 3]? <;>
        simp [hlen, hle, hb1, hb2, hb3]
  · have hle : i + 4 ≤ bs.size := by omega
    cases hb1 : bs[i + 1]? with
    | none => simp [hb1, hle]
    | some b1 =>
        by_cases hr1 : lo ≤ b1 ∧ b1 ≤ hi
        · cases hb2 : bs[i + 2]? with
          | none => simp [hb1, hr1, hb2, shortUtf8ContPure_4, hlen, hle]
          | some b2 =>
              by_cases hr2 : 0x80 ≤ b2 ∧ b2 ≤ 0xBF
              · cases hb3 : bs[i + 3]? with
                | none =>
                    simp [hb1, hr1, hb2, hr2, hb3,
                      shortUtf8ContPure_4, hlen, hle]
                | some b3 =>
                    by_cases hr3 : 0x80 ≤ b3 ∧ b3 ≤ 0xBF
                    · have hnot : ¬ (b1 < lo ∨ hi < b1) := by
                        rw [uint8_out_of_range]; intro h; exact h hr1
                      have hcont : shortUtf8ContPure bs i 4 = true := by
                        rw [shortUtf8ContPure_4, hb2, hb3]
                        simp [isContByte, hr2, hr3]
                      simp [hb1, hr1, hnot, hb2, hr2, hb3, hr3, hcont, hlen, hle]
                    · have hcont : shortUtf8ContPure bs i 4 = false := by
                        rw [shortUtf8ContPure_4, hb2, hb3]
                        simp [isContByte, hr2, hr3]
                      simp [hb1, hr1, hb2, hr2, hb3, hr3, hcont, hlen, hle]
              · have hcont : shortUtf8ContPure bs i 4 = false := by
                  cases hb3 : bs[i + 3]? <;>
                    simp [shortUtf8ContPure_4, hb2, hb3, isContByte, hr2]
                cases hb3 : bs[i + 3]? with
                | none => simp [hb1, hr1, hb2, hr2, hb3, hcont, hlen, hle]
                | some b3 =>
                    simp only [hb1, hr1, hb2, hb3, hlen, hle, and_true, true_and]
                    have hfalse : ¬ (0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                        0x80 ≤ b3 ∧ b3 ≤ 0xBF) := by
                      intro h; exact hr2 ⟨h.1, h.2.1⟩
                    rw [if_neg hfalse]
                    simp [shortUtf8ContPure_4, hr2, hcont]
        · have hnot1 : ¬ (lo ≤ b1 ∧ b1 ≤ hi) := hr1
          cases hb2 : bs[i + 2]? with
          | none =>
              cases hb3 : bs[i + 3]? <;>
                simp [hb1, hr1, hnot1, hb2, hb3, shortUtf8ContPure_4, hlen, hle]
          | some b2 =>
              cases hb3 : bs[i + 3]? with
              | none =>
                  simp [hb1, hr1, hnot1, hb2, hb3, shortUtf8ContPure_4, hlen, hle]
              | some b3 =>
                  simp only [hb1, hr1, hb2, hb3, hlen, hle, and_true, true_and]
                  have hfalse : ¬ (lo ≤ b1 ∧ b1 ≤ hi ∧
                      0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧ 0x80 ≤ b3 ∧ b3 ≤ 0xBF) := by
                    intro h; exact hnot1 ⟨h.1, h.2.1⟩
                  rw [if_neg hfalse]
                  simp [shortUtf8ContPure_4, hnot1]

theorem unitStep_f1f3 {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c)
    (h0 : 0xF1 ≤ c) (h1 : c ≤ 0xF3) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  have hlt : ¬ c < 0x80 := by
    intro h
    have h' : c.toNat < 128 := by simpa using (UInt8.lt_iff_toNat_lt.mp h)
    have h0' : 241 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    omega
  have h2not : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF) := by
    intro h
    have h0' : 241 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    have hle : c.toNat ≤ 223 := by simpa using (UInt8.le_iff_toNat_le.mp h.2)
    omega
  have hne : c ≠ 0xE0 := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have h3not : ¬ (0xE1 ≤ c ∧ c ≤ 0xEC) := by
    intro h
    have h0' : 241 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    have hle : c.toNat ≤ 236 := by simpa using (UInt8.le_iff_toNat_le.mp h.2)
    omega
  have hneED : c ≠ 0xED := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have h5not : ¬ (0xEE ≤ c ∧ c ≤ 0xEF) := by
    intro h
    have h0' : 241 ≤ c.toNat := by simpa using (UInt8.le_iff_toNat_le.mp h0)
    have hle : c.toNat ≤ 239 := by simpa using (UInt8.le_iff_toNat_le.mp h.2)
    omega
  have hneF0 : c ≠ 0xF0 := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hcur : 0xF1 ≤ c ∧ c ≤ 0xF3 := ⟨h0, h1⟩
  have hl : utf8Lead? c = some ⟨4, 0x80, 0xBF⟩ := by
    unfold utf8Lead?; rw [if_neg h2not, if_neg hne, if_neg h3not,
      if_neg hneED, if_neg h5not, if_neg hneF0, if_pos hcur]
  refine unitStep_four_generic hi hc hlt hl
    (fun b1 b2 b3 => (c.toNat - 0xF0) * 0x40000 +
      (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
      (b3.toNat - 0x80)) ?_
  simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
    if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_neg hneF0,
    if_pos hcur]
  rfl

theorem unitStep_f4 {bs : Bytes} {i : Nat} {c : UInt8}
    (hi : i < bs.size) (hc : bs[i]? = some c) (hc0 : c = 0xF4) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  subst hc0
  have hlt : ¬ (0xF4 : UInt8) < 0x80 := by decide
  have h2not : ¬ (0xC2 ≤ (0xF4 : UInt8) ∧ (0xF4 : UInt8) ≤ 0xDF) := by decide
  have hne : (0xF4 : UInt8) ≠ 0xE0 := by decide
  have h3not : ¬ (0xE1 ≤ (0xF4 : UInt8) ∧ (0xF4 : UInt8) ≤ 0xEC) := by decide
  have hneED : (0xF4 : UInt8) ≠ 0xED := by decide
  have h5not : ¬ (0xEE ≤ (0xF4 : UInt8) ∧ (0xF4 : UInt8) ≤ 0xEF) := by decide
  have hneF0 : (0xF4 : UInt8) ≠ 0xF0 := by decide
  have h6not : ¬ (0xF1 ≤ (0xF4 : UInt8) ∧ (0xF4 : UInt8) ≤ 0xF3) := by decide
  have hcur : (0xF4 : UInt8) = 0xF4 := rfl
  have hl : utf8Lead? 0xF4 = some ⟨4, 0x80, 0x8F⟩ := by
    unfold utf8Lead?; simp
  refine unitStep_four_generic hi hc hlt hl
    (fun b1 b2 b3 => 0x100000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) ?_
  simp [utf8Step, dite_eq_left hi, hc, if_neg hlt, if_neg h2not,
    if_neg hne, if_neg h3not, if_neg hneED, if_neg h5not, if_neg hneF0,
    if_neg h6not, if_pos hcur]
  rfl

theorem shortUtf8UnitPure_eq_utf8Step {bs : Bytes} {i : Nat} (hi : i < bs.size) :
    shortUtf8UnitPure bs i =
      (match utf8Step bs i bs.size with
       | some (_, k) => some (i + k)
       | none => none) := by
  obtain ⟨c, hc⟩ := getElem?_some_of_lt hi
  by_cases hlt : c < 0x80
  · simp [shortUtf8UnitPure, utf8Step, dite_eq_left hi, hc, hlt]
  · cases hl : utf8Lead? c with
    | none => exact unitStep_none hi hc hlt hl
    | some l =>
        rcases utf8Lead?_cases hl with
          ⟨h2a, h2b, rfl⟩ | ⟨hc0, rfl⟩ | ⟨h0, h1, rfl⟩ |
          ⟨hc0, rfl⟩ | ⟨h0, h1, rfl⟩ | ⟨hc0, rfl⟩ |
          ⟨h0, h1, rfl⟩ | ⟨hc0, rfl⟩
        · exact unitStep_two hi hc ⟨h2a, h2b⟩
        · exact unitStep_e0 hi hc hc0
        · exact unitStep_e1ec hi hc h0 h1
        · exact unitStep_ed hi hc hc0
        · exact unitStep_eeef hi hc h0 h1
        · exact unitStep_f0 hi hc hc0
        · exact unitStep_f1f3 hi hc h0 h1
        · exact unitStep_f4 hi hc hc0

theorem shortUtf8_load_ok {d : DocPtr} {m : Mem} (h : d.InputBuffer m) :
    ∀ i, i < d.len → ∃ n : Nat, d.ptr.load? m i = .ok n := by
  intro i hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hread⟩ := h
  exact Ptr.readable_load (hread i hi)

theorem DocPtr.loadByte?_some {d : DocPtr} {m : Mem} (h : d.InputBuffer m)
    {i : Nat} (hi : i < d.len) :
    ∃ b : UInt8, d.loadByte? m i = some b := by
  obtain ⟨hw, _, _, _, _, _, _, _, _, _, hread⟩ := h
  obtain ⟨n, hload⟩ := Ptr.readable_load (hread i hi)
  obtain ⟨c, hc, hgen, hbnd, hall, hn⟩ := Ptr.load?_ok_shape hload
  have hn' : n = (c.bytes (d.ptr.offset + i * 1)).toNat := by
    simpa [hw, Cell.bytesNat_one] using hn
  have hn256 : n < 256 := by
    rw [hn']
    exact (c.bytes (d.ptr.offset + i * 1)).toNat_lt
  refine ⟨UInt8.ofNat n, ?_⟩
  unfold DocPtr.loadByte?
  rw [if_pos hi, hload]
  simp [hn256]

theorem shortUtf8Tail?_some {d : DocPtr} {m : Mem} (h : d.InputBuffer m)
    (i need : Nat) (hbound : i + need ≤ d.len) :
    ∀ fuel k, ∃ b : Bool, shortUtf8Tail? d m i need fuel k = some b := by
  intro fuel
  induction fuel with
  | zero => intro k; exact ⟨true, rfl⟩
  | succ fuel ih =>
      intro k
      unfold shortUtf8Tail?
      by_cases hk : k < need
      · rw [if_pos hk]
        have hik : i + k < d.len := by omega
        obtain ⟨b, hb⟩ := DocPtr.loadByte?_some h hik
        rw [hb]
        by_cases hc : isContByte b = true
        · obtain ⟨b', hb'⟩ := ih (k + 1)
          exact ⟨b', by simp [hc, hb']⟩
        · have hcf : isContByte b = false := by
            cases hb : isContByte b <;> simp_all
          exact ⟨false, by simp [hcf]⟩
      · rw [if_neg hk]
        exact ⟨true, rfl⟩

theorem shortUtf8Unit?_some {d : DocPtr} {m : Mem} (h : d.InputBuffer m)
    {i : Nat} (hi : i < d.len) :
    ∃ q : Option Nat, shortUtf8Unit? d m i = some q := by
  obtain ⟨c, hc⟩ := DocPtr.loadByte?_some h hi
  unfold shortUtf8Unit?
  rw [hc]
  dsimp only
  by_cases hlt : c < 0x80
  · simp [hlt]
  · rw [if_neg hlt]
    cases hl : utf8Lead? c with
    | none => simp [hl]
    | some l =>
        simp only [hl]
        by_cases hb : d.len < i + l.need
        · simp [hb]
        · have hle : i + l.need ≤ d.len := Nat.le_of_not_lt hb
          have hneed : 2 ≤ l.need := utf8Lead?_need hl
          have hi1 : i + 1 < d.len := by omega
          obtain ⟨second, hsec⟩ := DocPtr.loadByte?_some h hi1
          rw [if_neg hb, hsec]
          dsimp only
          by_cases hr : second < l.lo ∨ l.hi < second
          · simp [hr]
          · rw [if_neg hr]
            obtain ⟨b, hb⟩ := shortUtf8Tail?_some h i l.need hle (l.need - 2) 2
            rw [hb]
            by_cases hok : b = true
            · simp [hok]
            · have hbf : b = false := by cases b <;> simp_all
              simp [hbf]

theorem shortUtf8FromFuel?_some {d : DocPtr} {m : Mem} (h : d.InputBuffer m) :
    ∀ fuel i, ∃ b : Bool, shortUtf8FromFuel? d m fuel i = some b := by
  intro fuel
  induction fuel with
  | zero => intro i; exact ⟨_, rfl⟩
  | succ fuel ih =>
      intro i
      unfold shortUtf8FromFuel?
      by_cases hi : i ≥ d.len
      · simp [hi]
      · have hilt : i < d.len := by omega
        rw [if_neg hi]
        obtain ⟨q, hq⟩ := shortUtf8Unit?_some h hilt
        rw [hq]
        cases q with
        | none => simp
        | some j => exact ih j

theorem shortUtf8_no_fault {d : DocPtr} {m : Mem} (h : d.InputBuffer m) :
    ∃ b : Bool, shortUtf8 d m = some b :=
  shortUtf8FromFuel?_some h d.len 0

theorem shortUtf8FromFuel?_eq {d : DocPtr} {m : Mem} {bs : Bytes}
    (h : d.Agrees m bs) :
    ∀ fuel i, shortUtf8FromFuel? d m fuel i =
      some (strictUtf8From bs i fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i
      simp [shortUtf8FromFuel?, strictUtf8From, h.1]
  | succ fuel ih =>
      intro i
      have hlen : d.len = bs.size := by
        simpa [ByteString.length_eq_size] using h.1
      by_cases hi : i ≥ d.len
      · have hsi : i ≥ bs.size := by omega
        simp [shortUtf8FromFuel?, strictUtf8From, hi,
          ByteString.length_eq_size, hsi]
      · have hlt : i < bs.size := by omega
        have hni : ¬ i ≥ bs.size := by omega
        have hni' : ¬ i ≥ bs.length := by
          simpa [ByteString.length_eq_size] using hni
        have hunit : shortUtf8Unit? d m i =
            some (match utf8Step bs i bs.size with
                  | some (_, k) => some (i + k)
                  | none => none) := by
          rw [shortUtf8Unit_mem_eq h hlt, shortUtf8UnitPure_eq_utf8Step hlt]
        unfold shortUtf8FromFuel? strictUtf8From
        rw [if_neg hi, if_neg hni', hunit]
        cases hs : utf8Step bs i bs.size with
        | none => simp [hs]
        | some p =>
            obtain ⟨cp, k⟩ := p
            simp [hs]
            exact ih (i + k)

theorem shortUtf8_refines_strictUtf8 {d : DocPtr} {m : Mem} {bs : Bytes}
    (hinput : d.InputBuffer m) (hbytes : d.Agrees m bs) :
    shortUtf8 d m = some (strictUtf8 bs) := by
  unfold shortUtf8 shortUtf8From? strictUtf8
  rw [hbytes.1]
  exact shortUtf8FromFuel?_eq hbytes bs.length 0

/-! ## Concrete witnesses -/

theorem w_shortUtf8_empty :
    shortUtf8 (docOfBytes []) (memOfBytes []) = some true := by
  decide +kernel

theorem w_shortUtf8_ok :
    shortUtf8 (docOfBytes [0xC3, 0xA9]) (memOfBytes [0xC3, 0xA9]) = some true := by
  decide +kernel

theorem w_shortUtf8_bad :
    shortUtf8 (docOfBytes [0xFF]) (memOfBytes [0xFF]) = some false := by
  decide +kernel

theorem w_shortUtf8_truncated :
    shortUtf8 (docOfBytes [0xC3]) (memOfBytes [0xC3]) = some false := by
  decide +kernel

theorem w_shortUtf8_max :
    shortUtf8 (docOfBytes [0xF4, 0x8F, 0xBF, 0xBF])
      (memOfBytes [0xF4, 0x8F, 0xBF, 0xBF]) = some true := by
  decide +kernel

theorem w_shortUtf8_overmax :
    shortUtf8 (docOfBytes [0xF4, 0x90, 0xBF, 0xBF])
      (memOfBytes [0xF4, 0x90, 0xBF, 0xBF]) = some false := by
  decide +kernel

theorem w_shortUtf8_ok_strict :
    shortUtf8 (docOfBytes [0xC3, 0xA9]) (memOfBytes [0xC3, 0xA9]) = some true := by
  rw [shortUtf8_refines_strictUtf8
    (docOfBytes_input [0xC3, 0xA9] (by decide))
    (docOfBytes_agrees [0xC3, 0xA9])]
  have h : strictUtf8 (ByteString.literal [0xC3, 0xA9]) = true := by
    decide +kernel
  rw [h]
