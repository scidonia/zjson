/-
# Reference byte-string bridge

The logical document is a `List Nat` of byte codes; the reference parser sees the
same bytes as a `ByteString`. This module identifies the two views: the
`UInt8.ofNat` map is injective on the covered bytes, a `bytesOf` lookup is the
source list's lookup, `docBytes` is a lookup in the document's first `n` bytes,
the reference prefix test is a per-byte statement, and the whitespace skip at the
end of an input stays at the end.
-/
import Zjson.ParserProof.Agreement.Defs
import LeanLLVM.JSON.Bytes

namespace Zjson.ParserProof.Reference

open LeanLLVM.JSON
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.Core

/-! ## The byte-code map -/

/-- `UInt8.ofNat` is injective on two naturals below 256. -/
theorem ofNat_eq_iff {a b : Nat} (ha : a < 256) (hb : b < 256) :
    (UInt8.ofNat a = UInt8.ofNat b) ↔ a = b := by
  rw [← UInt8.toNat_inj]
  have ha' : (UInt8.ofNat a).toNat = a := by
    show (OfNat.ofNat a : UInt8).toNat = a
    rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [UInt8.size] using ha)]
  have hb' : (UInt8.ofNat b).toNat = b := by
    show (OfNat.ofNat b : UInt8).toNat = b
    rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [UInt8.size] using hb)]
  rw [ha', hb']

/-- A lookup in a `UInt8.ofNat`-mapped `Nat` list is the lookup's image, for a
below-256 target and a below-256 source list. -/
theorem map_ofNat_inj {l : List Nat} {j c : Nat} (hc : c < 256)
    (hl : ∀ (k : Nat) (a : Nat), l[k]? = some a → a < 256) :
    (l.map UInt8.ofNat)[j]? = some (UInt8.ofNat c) ↔ l[j]? = some c := by
  rw [List.getElem?_map]
  constructor
  · intro h
    cases hj : l[j]? with
    | none => rw [hj] at h; cases h
    | some a =>
        rw [hj] at h
        have ha : a < 256 := hl j a hj
        have hEq : UInt8.ofNat a = UInt8.ofNat c := Option.some.inj h
        have hac : a = c := (ofNat_eq_iff ha hc).mp hEq
        rw [hac]
  · intro h
    rw [h]
    rfl

/-- A lookup in `l.take n` is exactly a below-`n` lookup in `l`. -/
theorem take_eq_iff {l : List Nat} {n j c : Nat} :
    (l.take n)[j]? = some c ↔ j < n ∧ l[j]? = some c := by
  rw [List.getElem?_take]
  by_cases hj : j < n
  · rw [if_pos hj]
    exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
  · rw [if_neg hj]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 hj⟩

/-! ## The reference view of the document -/

/-- The reference byte string of a mapped list has that list's length. -/
theorem bytesOf_length (l : List Nat) : (bytesOf l).length = l.length := by
  simp [bytesOf]

/-- A `bytesOf` lookup is the source-list lookup of the same index. -/
theorem bytesOf_getElem?_map (l : List Nat) (j : Nat) :
    (bytesOf l)[j]? = (l[j]?).map UInt8.ofNat := by
  unfold bytesOf
  rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList,
    ByteString.data_toList_literal, List.getElem?_map]

/-- A `bytesOf` lookup is the source-list lookup of the same index, for a
below-256 target and a below-256 source list. -/
theorem bytesOf_getElem? {l : List Nat} {j c : Nat} (hc : c < 256)
    (hl : ∀ (k : Nat) (a : Nat), l[k]? = some a → a < 256) :
    (bytesOf l)[j]? = some (UInt8.ofNat c) ↔ l[j]? = some c := by
  rw [bytesOf_getElem?_map, ← List.getElem?_map]
  exact map_ofNat_inj hc hl

/-- A `bytesOf` lookup at a below-length index is the mapped byte list's
position. -/
private theorem litBytes_getElem? (lit : List Nat) (j : Nat) :
    (bytesOf lit)[j]? =
      (if j < lit.length then some (UInt8.ofNat (lit.getD j 0)) else none) := by
  rw [bytesOf_getElem?_map]
  by_cases hj : j < lit.length
  · rw [if_pos hj]
    have hget : lit[j]? = some (lit.getD j 0) := by
      rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj]
      rfl
    rw [hget]
    rfl
  · rw [if_neg hj]
    have hnone : lit[j]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hj)
    rw [hnone]
    rfl

/-- A `docBytes` lookup below `n` is the document byte at that index. -/
theorem docBytes_getElem? {s : PhaseState} {n j c : Nat} (hj : j < n)
    (hlen : n ≤ s.doc.length) (hc : c < 256)
    (hl : ∀ (k : Nat), k < n → s.doc.getD k 0 < 256) :
    (docBytes s n)[j]? = some (UInt8.ofNat c) ↔ s.doc.getD j 0 = c := by
  have hl' : ∀ (k : Nat) (a : Nat), (s.doc.take n)[k]? = some a → a < 256 := by
    intro k a hk
    rw [List.getElem?_take] at hk
    by_cases hkn : k < n
    · rw [if_pos hkn] at hk
      have hgd : s.doc.getD k 0 = a := by
        rw [List.getD_eq_getElem?_getD, hk]
        rfl
      rw [← hgd]
      exact hl k hkn
    · rw [if_neg hkn] at hk
      cases hk
  unfold docBytes
  have h1 := bytesOf_getElem? (l := s.doc.take n) (j := j) (c := c) hc hl'
  have h2 : ((s.doc.take n)[j]? = some c) ↔ (j < n ∧ s.doc[j]? = some c) :=
    take_eq_iff
  have h3 : (j < n ∧ s.doc[j]? = some c) ↔ s.doc.getD j 0 = c := by
    constructor
    · rintro ⟨_, hsome⟩
      rw [List.getD_eq_getElem?_getD, hsome]
      rfl
    · intro hgd
      have hjl : j < s.doc.length := Nat.lt_of_lt_of_le hj hlen
      refine ⟨hj, ?_⟩
      have hgetJ : s.doc[j]? = some (s.doc.getD j 0) := by
        rw [List.getElem?_eq_getElem hjl, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjl]
        rfl
      rw [hgetJ, hgd]
  exact h1.trans (h2.trans h3)

/-! ## The prefix test and the whitespace skip -/

/-- The reference prefix test against a byte list holds exactly when every
listed byte is the reference byte at that offset. -/
theorem hasPrefix_lit_iff {bs : Bytes} {i : Nat} {lit : List Nat} :
    HasPrefixB bs i (bytesOf lit) = true ↔
      ∀ j, j < lit.length → bs[i + j]? = some (UInt8.ofNat (lit.getD j 0)) := by
  rw [hasPrefixB_iff, HasPrefix]
  constructor
  · intro h j hj
    have h' := congrArg (fun x : Bytes => x[j]?) h
    rw [ByteString.getElem?_take, bytesOf_length, if_pos hj,
      ByteString.getElem?_drop, litBytes_getElem?, if_pos hj] at h'
    exact h'
  · intro hall
    apply ByteString.eq_of_data_toList_eq
    rw [ByteString.data_toList_take, ByteString.data_toList_drop, bytesOf_length]
    show List.take lit.length (List.drop i bs.data.toList) = lit.map UInt8.ofNat
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_take]
    by_cases hk : k < lit.length
    · rw [if_pos hk, List.getElem?_drop, List.getElem?_map]
      have hb : bs.data.toList[i + k]? = bs[i + k]? := by
        rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList]
      rw [hb, hall k hk]
      have hgd : lit.getD k 0 = lit[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        rfl
      rw [List.getElem?_eq_getElem hk, hgd]
      rfl
    · rw [if_neg hk, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_gt hk)]
      rfl

/-- The reference's whitespace skip at the input's end stays at the end. -/
theorem skipFrom_length (bs : Bytes) : skipFrom bs bs.length = bs.length := by
  rw [skipFrom_def, ByteString.drop_length, spaceRun_empty]
  simp

/-- A non-whitespace first reference byte is not skipped. -/
theorem skipFrom_zero_of_notWs {bs : Bytes} {c : UInt8} (h : bs[0]? = some c)
    (hw : IsSpaceB c = false) : skipFrom bs 0 = 0 := by
  have hlist : bs.data.toList[0]? = some c := by
    rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList] at h
    exact h
  have hcons : ∃ rest : List UInt8, bs.data.toList = c :: rest := by
    cases hd : bs.data.toList with
    | nil => rw [hd] at hlist; cases hlist
    | cons a t =>
        rw [hd] at hlist
        have hac : a = c := Option.some.inj hlist
        exact ⟨t, by rw [hac]⟩
  obtain ⟨rest, hrest⟩ := hcons
  rw [skipFrom_def, ByteString.drop_zero,
    ByteString.eq_cons_of_data_toList hrest, spaceRun_cons]
  simp [hw]

#print axioms ofNat_eq_iff
#print axioms map_ofNat_inj
#print axioms take_eq_iff
#print axioms bytesOf_length
#print axioms bytesOf_getElem?
#print axioms docBytes_getElem?
#print axioms hasPrefix_lit_iff
#print axioms skipFrom_length
#print axioms skipFrom_zero_of_notWs

end Zjson.ParserProof.Reference
