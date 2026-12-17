/-
# The policy walk completes on a reference acceptance

The produced staging's policy walk accepts whenever the reference parser accepts
the caller's bytes and the dispatch takes the modeled (`anyHi`) arm. The missing
edge is the per-entry body span: on a produced staged state and a reference
acceptance, every stage-1 opening-quote entry whose classifier carry is outside a
string is the opening quote of a strict string literal whose delimiter scan
succeeds, so the reference body-verdict relation holds at that entry.

`rawBodySpan_of_refOk` proves that edge, `policyWalkComplete_of_rawBodySpan`
composes it with the repaired walk's core acceptance, `policyWalkComplete` inhabits
the target, and `producedPremises_polRefines` derives the model acceptance the
public bundle previously carried as a field.
-/
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Public.Execution
import Zjson.ReleaseFast.Public.Repaired
import Zjson.ReleaseFast.Public.Utf8Body
import Zjson.ReleaseFast.Public.TermBranch
import Zjson.ReleaseFast.Public.WalkEntailment
import Zjson.ReleaseFast.Public.WalkComplete
import Zjson.ReleaseFast.Public.Target
import Zjson.ReleaseFast.Body.ScanBranch
import Zjson.ParserProof.BodyOracle.Producer
import Zjson.ParserProof.StringBytes.Composition
import Zjson.ParserProof.ReferenceFull.RootBridge
import Zjson.ParserProof.ReferenceFull.Alignment
import Zjson.ParserProof.ReferenceFull.ScalarBridge
import LeanLLVM.JSON.Public
import LeanLLVM.JSON.Scan

set_option autoImplicit false
set_option maxHeartbeats 4000000

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Public
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Policy

namespace Zjson.ReleaseFast.Public

/-! ## The classifier carry along a strict string

The stage-1 classifier state is the fold `classCarryAt`: `inside` flips at every
unescaped quote and `oddRun` is the parity of the backslash run ending just
before the position. A strict string body is a sequence of complete `StrChar`
units, so its only quote byte is the second byte of a `\"` escape (whose
preceding backslash has already set the run parity) and every unit leaves the
state inside the string with an even run. -/

/-- The carry at a start of a token region: outside a string with an even run. -/
private def CStart (bsv : Bytes) (p : Nat) : Prop :=
  (classCarryAt bsv.data.toList ⟨false, false⟩ p).inside = false ∧
  (classCarryAt bsv.data.toList ⟨false, false⟩ p).oddRun = false

/-! ### One classifier step -/

private theorem classStep_of_ne_quote_ne_backslash {st : ClassState} {b : UInt8}
    (hq : b ≠ 0x22) (hb : b ≠ 0x5C) :
    classStep st b = ⟨st.inside, false⟩ := by
  have hq' : IsQuoteB b = false := by
    unfold IsQuoteB
    exact decide_eq_false_iff_not.mpr hq
  have hb' : IsBackslashB b = false := by
    unfold IsBackslashB
    exact decide_eq_false_iff_not.mpr hb
  simp [classStep, inStringAfter, isUnescapedQuote, hq', hb']

private theorem classStep_backslash (st : ClassState) :
    classStep st 0x5C = ⟨st.inside, !st.oddRun⟩ := by
  have hq' : IsQuoteB (0x5C : UInt8) = false := by decide
  simp [classStep, inStringAfter, isUnescapedQuote, IsBackslashB, hq']

private theorem classStep_backslash_quote {st : ClassState} (hodd : st.oddRun = false) :
    classStep (classStep st 0x5C) 0x22 = ⟨st.inside, false⟩ := by
  rw [classStep_backslash, hodd]
  simp [classStep, inStringAfter, isUnescapedQuote, IsQuoteB, IsBackslashB]

private theorem classStep_backslash_other {st : ClassState} {b : UInt8}
    (hq : b ≠ 0x22) (hb : b ≠ 0x5C) :
    classStep (classStep st 0x5C) b = ⟨st.inside, false⟩ := by
  rw [classStep_backslash]
  exact classStep_of_ne_quote_ne_backslash hq hb

private theorem classCarryAt_plain_lt {l : List UInt8} (st : ClassState)
    (hodd : st.oddRun = false) :
    ∀ n, (∀ p, p < n → l[p]? ≠ some 0x22) → (∀ p, p < n → l[p]? ≠ some 0x5C) →
      (classCarryAt l st n).inside = st.inside ∧
        (classCarryAt l st n).oddRun = false := by
  intro n
  induction n with
  | zero => intro _ _; exact ⟨rfl, hodd⟩
  | succ n ih =>
      intro hnoq hnob
      rw [classCarryAt_succ]
      split
      · rename_i b hb
        have hq : b ≠ 0x22 := fun he => hnoq n (Nat.lt_succ_self n) (by rw [hb, he])
        have hbl : b ≠ 0x5C := fun he => hnob n (Nat.lt_succ_self n) (by rw [hb, he])
        rw [classStep_of_ne_quote_ne_backslash hq hbl]
        exact ⟨(ih (fun p hp => hnoq p (Nat.lt_trans hp (Nat.lt_succ_self n)))
          (fun p hp => hnob p (Nat.lt_trans hp (Nat.lt_succ_self n)))).1, rfl⟩
      · exact ih (fun p hp => hnoq p (Nat.lt_trans hp (Nat.lt_succ_self n)))
          (fun p hp => hnob p (Nat.lt_trans hp (Nat.lt_succ_self n)))

/-- At a prefix boundary the fold is the prefix's own fold. -/
private theorem classCarryAt_prefix {pre midl : List UInt8} (st : ClassState) (n : Nat)
    (hn : n = pre.length) :
    classCarryAt (pre ++ midl) st n = pre.foldl classStep st := by
  subst hn
  unfold classCarryAt
  rw [List.take_left]

private theorem classCarryAt_of_le_length {l : List UInt8} {st : ClassState} {j : Nat}
    (hj : l.length ≤ j) :
    classCarryAt l st j = classCarryAt l st l.length := by
  unfold classCarryAt
  rw [List.take_of_length_le hj, List.take_length]

/-- The list view's length is the byte string's. -/
private theorem dataLength (bsv : Bytes) : bsv.data.toList.length = bsv.length := by
  simp [Array.length_toList, ByteString.length_eq_size]

/-! ### Byte and hex-digit facts -/

private theorem u8_ne_quote_of_ge_80 {b : UInt8} (h : 0x80 ≤ b) : b ≠ 0x22 := by
  intro he; rw [he] at h; exact absurd h (by decide)

private theorem u8_ne_backslash_of_ge_80 {b : UInt8} (h : 0x80 ≤ b) : b ≠ 0x5C := by
  intro he; rw [he] at h; exact absurd h (by decide)

private theorem hexVal_ne_quote {b : UInt8} {v : Nat} (h : HexVal b = some v) :
    b ≠ 0x22 := by
  intro he
  have hnone : HexVal (0x22 : UInt8) = none := by decide
  rw [he, hnone] at h
  cases h

private theorem hexVal_ne_backslash {b : UInt8} {v : Nat} (h : HexVal b = some v) :
    b ≠ 0x5C := by
  intro he
  have hnone : HexVal (0x5C : UInt8) = none := by decide
  rw [he, hnone] at h
  cases h

private theorem hex4_digits {a b c d : UInt8} {v : Nat} (h : Hex4 a b c d = some v) :
    a ≠ 0x22 ∧ b ≠ 0x22 ∧ c ≠ 0x22 ∧ d ≠ 0x22 ∧
      a ≠ 0x5C ∧ b ≠ 0x5C ∧ c ≠ 0x5C ∧ d ≠ 0x5C := by
  unfold Hex4 at h
  cases ha : HexVal a with
  | none => rw [ha] at h; simp at h
  | some x =>
    cases hb : HexVal b with
    | none => rw [ha, hb] at h; simp at h
    | some y =>
      cases hc : HexVal c with
      | none => rw [ha, hb, hc] at h; simp at h
      | some z =>
        cases hd : HexVal d with
        | none => rw [ha, hb, hc, hd] at h; simp at h
        | some w =>
          exact ⟨hexVal_ne_quote ha, hexVal_ne_quote hb, hexVal_ne_quote hc,
            hexVal_ne_quote hd, hexVal_ne_backslash ha, hexVal_ne_backslash hb,
            hexVal_ne_backslash hc, hexVal_ne_backslash hd⟩

private theorem mem_ne_quote_getElem? {pre : List UInt8}
    (h : ∀ x ∈ pre, x ≠ 0x22) :
    ∀ p, p < pre.length → pre[p]? ≠ some 0x22 := by
  intro p hp he
  rw [List.getElem?_eq_getElem hp] at he
  exact h _ (List.getElem_mem hp) (Option.some.inj he)

private theorem dataList_getElem? {bs : Bytes} {j : Nat} :
    bs.data.toList[j]? = bs[j]? := by
  rw [Array.getElem?_toList, ← ByteString.getElem?_eq_data]

private theorem prefix_getElem? {b : Bytes} {pre midl : List UInt8}
    (hdata : b.data.toList = pre ++ midl) {p : Nat} (hp : p < pre.length) :
    b[p]? = pre[p]? := by
  rw [ByteString.getElem?_eq_data, ← Array.getElem?_toList, hdata, List.getElem?_append_left hp]

private theorem getElem?_drop_eq {bs : Bytes} {n j : Nat} :
    (bs.drop n)[j]? = bs[n + j]? :=
  ByteString.getElem?_drop bs n j

private theorem drop_getElem?_eq {b mid : Bytes} {n p : Nat}
    (hn : b.drop n = mid) (hp : n ≤ p) : mid[p - n]? = b[p]? := by
  rw [← hn, getElem?_drop_eq, show n + (p - n) = p by omega]

private theorem classCarryAt_drop_eq {b mid : Bytes} {n : Nat} (hn : b.drop n = mid)
    (st : ClassState) (q : Nat) :
    classCarryAt b.data.toList st (n + q) =
      classCarryAt mid.data.toList (classCarryAt b.data.toList st n) q := by
  rw [classCarryAt_drop, ← ByteString.data_toList_drop, hn]

/-! ### Whole-string lengths and drops -/

private theorem strChar_len_lt {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar .strict b c mid) : mid.length < b.length := by
  cases h with
  | unescaped hch _ _ _ _ => cases hch <;> (simp only [ByteString.length_cons]; omega)
  | short _ => simp only [ByteString.length_cons]; omega
  | escU _ _ _ => simp only [ByteString.length_cons]; omega
  | escPair _ _ _ _ _ _ => simp only [ByteString.length_cons]; omega
  | escLone hm => cases hm

private theorem strChars_rest_lt {b : Bytes} {cs : List Nat} {rest : Bytes}
    (h : StrChars .strict b cs rest) : rest.length < b.length := by
  induction h with
  | nil => simp only [ByteString.length_cons]; omega
  | cons hc _ ih => exact Nat.lt_trans ih (strChar_len_lt hc)

private theorem drop_of_prefix {pre : List UInt8} {mid : Bytes} (b : Bytes)
    (hdata : b.data.toList = pre ++ mid.data.toList)
    (hlen : b.length = pre.length + mid.length) :
    b.drop (b.length - mid.length) = mid := by
  have hidx : b.length - mid.length = pre.length := by omega
  rw [hidx, ByteString.drop, hdata, List.drop_left, ByteString.literal_data_toList]

private theorem strChar_drop {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar .strict b c mid) : b.drop (b.length - mid.length) = mid := by
  cases h with
  | unescaped hch hctrl hq hb hm =>
      cases hch with
      | @one u rest hlt =>
          exact drop_of_prefix (pre := [u]) _ (by rw [ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @two b0 b1 rest h0 h0' h1 h1' =>
          exact drop_of_prefix (pre := [b0, b1]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @three₀ b1 b2 rest h1 h1' h2 h2' =>
          exact drop_of_prefix (pre := [0xE0, b1, b2]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @three₁ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
          exact drop_of_prefix (pre := [b0, b1, b2]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @three₂ b1 b2 rest h1 h1' h2 h2' =>
          exact drop_of_prefix (pre := [0xED, b1, b2]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @three₃ b0 b1 b2 rest h0 h0' h1 h1' h2 h2' =>
          exact drop_of_prefix (pre := [b0, b1, b2]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @four₀ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
          exact drop_of_prefix (pre := [0xF0, b1, b2, b3]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @four₁ b0 b1 b2 b3 rest h0 h0' h1 h1' h2 h2' h3 h3' =>
          exact drop_of_prefix (pre := [b0, b1, b2, b3]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
      | @four₂ b1 b2 b3 rest h1 h1' h2 h2' h3 h3' =>
          exact drop_of_prefix (pre := [0xF4, b1, b2, b3]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
            (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
  | @short e _ rest he =>
      exact drop_of_prefix (pre := [0x5C, e]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
        (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
  | @escU h0 h1 h2 h3 _ rest hx hs hm =>
      exact drop_of_prefix (pre := [0x5C, 0x75, h0, h1, h2, h3]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
        (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
  | @escPair h0 h1 h2 h3 l0 l1 l2 l3 _ _ _ rest hhi hlo hh hl hc hm =>
      exact drop_of_prefix (pre := [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75, l0, l1, l2, l3]) _ (by rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl)
        (by simp only [ByteString.length_cons, List.length_cons, List.length_nil]; omega)
  | escLone hm => cases hm

/-! ### One character's carry -/

private theorem strChar_carry {b : Bytes} {c : Nat} {mid : Bytes}
    (h : StrChar .strict b c mid) (st : ClassState)
    (hins : st.inside = true) (hodd : st.oddRun = false) :
    (classCarryAt b.data.toList st (b.length - mid.length)).inside = true ∧
      (classCarryAt b.data.toList st (b.length - mid.length)).oddRun = false ∧
      (∀ p, p < b.length - mid.length → b[p]? = some 0x22 →
        (classCarryAt b.data.toList st p).inside = true) := by
  cases h with
  | unescaped hch hctrl hq hb hm =>
      cases hch with
      | @one u mid hlt =>
          have hn : ((u +: mid).length - mid.length) = 1 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (u +: mid).data.toList = [u] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons]; rfl
          have huq : u ≠ 0x22 := by intro he; apply hq; rw [he]; decide
          have hub : u ≠ 0x5C := by intro he; apply hb; rw [he]; decide
          have hstate : classCarryAt ((u +: mid).data.toList) st 1 = classStep st u := by
            rw [hdata, classCarryAt_prefix st 1 rfl]; rfl
          rw [hn]
          refine ⟨?_, ?_, ?_⟩
          · rw [hstate, classStep_of_ne_quote_ne_backslash huq hub]; exact hins
          · rw [hstate, classStep_of_ne_quote_ne_backslash huq hub]
          · intro p hp hpq
            have hp0 : p = 0 := by omega
            subst hp0
            simpa [classCarryAt] using hins
      | @two b0 b1 mid h0 h0' h1 h1' =>
          have hn : ((b0 +: b1 +: mid).length - mid.length) = 2 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (b0 +: b1 +: mid).data.toList = [b0, b1] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl
          have hb0 : 0x80 ≤ b0 := Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0xC2) h0
          have hb1 : 0x80 ≤ b1 := h1
          have hPQ : ∀ x ∈ ([b0, b1] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact u8_ne_quote_of_ge_80 hb0
            · exact u8_ne_quote_of_ge_80 hb1
          have hPB : ∀ x ∈ ([b0, b1] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl
            · exact u8_ne_backslash_of_ge_80 hb0
            · exact u8_ne_backslash_of_ge_80 hb1
          have hstate : classCarryAt ((b0 +: b1 +: mid).data.toList) st 2 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 2 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ b0 (by simp)) (hPB b0 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @three₀ b1 b2 mid h1 h1' h2 h2' =>
          have hn : ((0xE0 +: b1 +: b2 +: mid).length - mid.length) = 3 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (0xE0 +: b1 +: b2 +: mid).data.toList =
              [0xE0, b1, b2] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons]; rfl
          have hb1 : 0x80 ≤ b1 := Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0xA0) h1
          have hb2 : 0x80 ≤ b2 := h2
          have hPQ : ∀ x ∈ ([0xE0, b1, b2] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · decide
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
          have hPB : ∀ x ∈ ([0xE0, b1, b2] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · decide
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
          have hstate : classCarryAt ((0xE0 +: b1 +: b2 +: mid).data.toList) st 3 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 3 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ 0xE0 (by simp)) (hPB 0xE0 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @three₁ b0 b1 b2 mid h0 h0' h1 h1' h2 h2' =>
          have hn : ((b0 +: b1 +: b2 +: mid).length - mid.length) = 3 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (b0 +: b1 +: b2 +: mid).data.toList =
              [b0, b1, b2] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons]; rfl
          have hb0 : 0x80 ≤ b0 := Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0xE1) h0
          have hb1 : 0x80 ≤ b1 := h1
          have hb2 : 0x80 ≤ b2 := h2
          have hPQ : ∀ x ∈ ([b0, b1, b2] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · exact u8_ne_quote_of_ge_80 hb0
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
          have hPB : ∀ x ∈ ([b0, b1, b2] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · exact u8_ne_backslash_of_ge_80 hb0
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
          have hstate : classCarryAt ((b0 +: b1 +: b2 +: mid).data.toList) st 3 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 3 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ b0 (by simp)) (hPB b0 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @three₂ b1 b2 mid h1 h1' h2 h2' =>
          have hn : ((0xED +: b1 +: b2 +: mid).length - mid.length) = 3 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (0xED +: b1 +: b2 +: mid).data.toList =
              [0xED, b1, b2] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons]; rfl
          have hb1 : 0x80 ≤ b1 := h1
          have hb2 : 0x80 ≤ b2 := h2
          have hPQ : ∀ x ∈ ([0xED, b1, b2] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · decide
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
          have hPB : ∀ x ∈ ([0xED, b1, b2] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · decide
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
          have hstate : classCarryAt ((0xED +: b1 +: b2 +: mid).data.toList) st 3 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 3 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ 0xED (by simp)) (hPB 0xED (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @three₃ b0 b1 b2 mid h0 h0' h1 h1' h2 h2' =>
          have hn : ((b0 +: b1 +: b2 +: mid).length - mid.length) = 3 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (b0 +: b1 +: b2 +: mid).data.toList =
              [b0, b1, b2] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons]; rfl
          have hb0 : 0x80 ≤ b0 := Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0xEE) h0
          have hb1 : 0x80 ≤ b1 := h1
          have hb2 : 0x80 ≤ b2 := h2
          have hPQ : ∀ x ∈ ([b0, b1, b2] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · exact u8_ne_quote_of_ge_80 hb0
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
          have hPB : ∀ x ∈ ([b0, b1, b2] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
            · exact u8_ne_backslash_of_ge_80 hb0
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
          have hstate : classCarryAt ((b0 +: b1 +: b2 +: mid).data.toList) st 3 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 3 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ b0 (by simp)) (hPB b0 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @four₀ b1 b2 b3 mid h1 h1' h2 h2' h3 h3' =>
          have hn : ((0xF0 +: b1 +: b2 +: b3 +: mid).length - mid.length) = 4 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (0xF0 +: b1 +: b2 +: b3 +: mid).data.toList =
              [0xF0, b1, b2, b3] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl
          have hb1 : 0x80 ≤ b1 := Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0x90) h1
          have hb2 : 0x80 ≤ b2 := h2
          have hb3 : 0x80 ≤ b3 := h3
          have hPQ : ∀ x ∈ ([0xF0, b1, b2, b3] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · decide
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
            · exact u8_ne_quote_of_ge_80 hb3
          have hPB : ∀ x ∈ ([0xF0, b1, b2, b3] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · decide
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
            · exact u8_ne_backslash_of_ge_80 hb3
          have hstate : classCarryAt ((0xF0 +: b1 +: b2 +: b3 +: mid).data.toList) st 4 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 4 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ 0xF0 (by simp)) (hPB 0xF0 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b3 (by simp)) (hPB b3 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @four₁ b0 b1 b2 b3 mid h0 h0' h1 h1' h2 h2' h3 h3' =>
          have hn : ((b0 +: b1 +: b2 +: b3 +: mid).length - mid.length) = 4 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (b0 +: b1 +: b2 +: b3 +: mid).data.toList =
              [b0, b1, b2, b3] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl
          have hb0 : 0x80 ≤ b0 := Nat.le_trans (by decide : (0x80 : UInt8) ≤ 0xF1) h0
          have hb1 : 0x80 ≤ b1 := h1
          have hb2 : 0x80 ≤ b2 := h2
          have hb3 : 0x80 ≤ b3 := h3
          have hPQ : ∀ x ∈ ([b0, b1, b2, b3] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · exact u8_ne_quote_of_ge_80 hb0
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
            · exact u8_ne_quote_of_ge_80 hb3
          have hPB : ∀ x ∈ ([b0, b1, b2, b3] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · exact u8_ne_backslash_of_ge_80 hb0
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
            · exact u8_ne_backslash_of_ge_80 hb3
          have hstate : classCarryAt ((b0 +: b1 +: b2 +: b3 +: mid).data.toList) st 4 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 4 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ b0 (by simp)) (hPB b0 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b3 (by simp)) (hPB b3 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
      | @four₂ b1 b2 b3 mid h1 h1' h2 h2' h3 h3' =>
          have hn : ((0xF4 +: b1 +: b2 +: b3 +: mid).length - mid.length) = 4 := by
            simp only [ByteString.length_cons]; omega
          have hdata : (0xF4 +: b1 +: b2 +: b3 +: mid).data.toList =
              [0xF4, b1, b2, b3] ++ mid.data.toList := by
            rw [ByteString.data_toList_cons, ByteString.data_toList_cons,
              ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl
          have hb1 : 0x80 ≤ b1 := h1
          have hb2 : 0x80 ≤ b2 := h2
          have hb3 : 0x80 ≤ b3 := h3
          have hPQ : ∀ x ∈ ([0xF4, b1, b2, b3] : List UInt8), x ≠ 0x22 := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · decide
            · exact u8_ne_quote_of_ge_80 hb1
            · exact u8_ne_quote_of_ge_80 hb2
            · exact u8_ne_quote_of_ge_80 hb3
          have hPB : ∀ x ∈ ([0xF4, b1, b2, b3] : List UInt8), x ≠ 0x5C := by
            intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
            · decide
            · exact u8_ne_backslash_of_ge_80 hb1
            · exact u8_ne_backslash_of_ge_80 hb2
            · exact u8_ne_backslash_of_ge_80 hb3
          have hstate : classCarryAt ((0xF4 +: b1 +: b2 +: b3 +: mid).data.toList) st 4 =
              ⟨st.inside, false⟩ := by
            rw [hdata, classCarryAt_prefix st 4 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_of_ne_quote_ne_backslash (hPQ 0xF4 (by simp)) (hPB 0xF4 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b1 (by simp)) (hPB b1 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b2 (by simp)) (hPB b2 (by simp)),
              classStep_of_ne_quote_ne_backslash (hPQ b3 (by simp)) (hPB b3 (by simp))]
          rw [hn]
          exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
            absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
              (mem_ne_quote_getElem? hPQ p hp)⟩
  | @short e _ mid he =>
      have hn : ((0x5C +: e +: mid).length - mid.length) = 2 := by
        simp only [ByteString.length_cons]; omega
      have hdata : (0x5C +: e +: mid).data.toList = [0x5C, e] ++ mid.data.toList := by
        rw [ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl
      have hstate : classCarryAt ((0x5C +: e +: mid).data.toList) st 2 =
          ⟨st.inside, false⟩ := by
        by_cases he22 : e = 0x22
        · subst he22
          rw [hdata, classCarryAt_prefix st 2 rfl]
          simp only [List.foldl_cons, List.foldl_nil]
          exact classStep_backslash_quote hodd
        · by_cases he5c : e = 0x5C
          · subst he5c
            rw [hdata, classCarryAt_prefix st 2 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            simp [classStep, inStringAfter, isUnescapedQuote, IsQuoteB, IsBackslashB, hins, hodd]
          · rw [hdata, classCarryAt_prefix st 2 rfl]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [classStep_backslash_other he22 he5c]
      have hstate1 : classCarryAt ((0x5C +: e +: mid).data.toList) st 1 = classStep st 0x5C := by
        have hdata1 : (0x5C +: e +: mid).data.toList = [0x5C] ++ (e :: mid.data.toList) := by
          rw [ByteString.data_toList_cons, ByteString.data_toList_cons]; rfl
        rw [hdata1, classCarryAt_prefix st 1 rfl]; rfl
      rw [hn]
      refine ⟨by rw [hstate]; exact hins, by rw [hstate], ?_⟩
      intro p hp hpq
      have hp01 : p = 0 ∨ p = 1 := by omega
      rcases hp01 with rfl | rfl
      · simpa [classCarryAt] using hins
      · rw [hstate1, classStep_backslash]; simpa using hins
  | @escU h0 h1 h2 h3 _ mid hx hs hm =>
      have hn : ((0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid).length - mid.length) = 6 := by
        simp only [ByteString.length_cons]; omega
      have hdata : (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid).data.toList =
          [0x5C, 0x75, h0, h1, h2, h3] ++ mid.data.toList := by
        rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons,
          ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]
        rfl
      obtain ⟨h0q, h1q, h2q, h3q, h0b, h1b, h2b, h3b⟩ := hex4_digits hx
      have hPQ : ∀ x ∈ ([0x5C, 0x75, h0, h1, h2, h3] : List UInt8), x ≠ 0x22 := by
        intro x hx'; simp at hx'
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact h0q
        · exact h1q
        · exact h2q
        · exact h3q
      have hstate : classCarryAt ((0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: mid).data.toList) st 6 =
          ⟨st.inside, false⟩ := by
        rw [hdata, classCarryAt_prefix st 6 rfl]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [classStep_backslash, hodd]
        rw [classStep_of_ne_quote_ne_backslash (b := (0x75 : UInt8)) (by decide) (by decide),
          classStep_of_ne_quote_ne_backslash h0q h0b,
          classStep_of_ne_quote_ne_backslash h1q h1b,
          classStep_of_ne_quote_ne_backslash h2q h2b,
          classStep_of_ne_quote_ne_backslash h3q h3b]
      rw [hn]
      exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
        absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
          (mem_ne_quote_getElem? hPQ p hp)⟩
  | @escPair h0 h1 h2 h3 l0 l1 l2 l3 _ _ _ mid hhi hlo hh hl hc hm =>
      have hn : ((0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: 0x5C +: 0x75 +:
          l0 +: l1 +: l2 +: l3 +: mid).length - mid.length) = 12 := by
        simp only [ByteString.length_cons]; omega
      have hdata : (0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: 0x5C +: 0x75 +:
          l0 +: l1 +: l2 +: l3 +: mid).data.toList =
          [0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75, l0, l1, l2, l3] ++ mid.data.toList := by
        rw [ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons,
          ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons,
          ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons,
          ByteString.data_toList_cons, ByteString.data_toList_cons, ByteString.data_toList_cons]
        rfl
      obtain ⟨h0q, h1q, h2q, h3q, h0b, h1b, h2b, h3b⟩ := hex4_digits hhi
      obtain ⟨l0q, l1q, l2q, l3q, l0b, l1b, l2b, l3b⟩ := hex4_digits hlo
      have hPQ : ∀ x ∈ ([0x5C, 0x75, h0, h1, h2, h3, 0x5C, 0x75, l0, l1, l2, l3] :
          List UInt8), x ≠ 0x22 := by
        intro x hx'; simp at hx'
        rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact h0q
        · exact h1q
        · exact h2q
        · exact h3q
        · decide
        · decide
        · exact l0q
        · exact l1q
        · exact l2q
        · exact l3q
      have hstate : classCarryAt ((0x5C +: 0x75 +: h0 +: h1 +: h2 +: h3 +: 0x5C +: 0x75 +:
          l0 +: l1 +: l2 +: l3 +: mid).data.toList) st 12 = ⟨st.inside, false⟩ := by
        rw [hdata, classCarryAt_prefix st 12 rfl]
        simp only [List.foldl_cons, List.foldl_nil]
        simp [classStep, inStringAfter, isUnescapedQuote, IsQuoteB, IsBackslashB,
          hins, hodd, h0q, h0b, h1q, h1b, h2q, h2b, h3q, h3b,
          l0q, l0b, l1q, l1b, l2q, l2b, l3q, l3b]
      rw [hn]
      exact ⟨by rw [hstate]; exact hins, by rw [hstate], fun p hp hpq =>
        absurd (by rw [← prefix_getElem? hdata hp]; exact hpq)
          (mem_ne_quote_getElem? hPQ p hp)⟩
  | escLone hm hx hs => cases hm

/-! ### The string body -/

private theorem strChars_nil_carry {b : Bytes} {rest : Bytes} (hb : b = 0x22 +: rest)
    (st : ClassState) (hins : st.inside = true) (hodd : st.oddRun = false)
    {q : Nat} (hq : q ≤ b.length) (hdrop : b.drop q = rest) :
    (classCarryAt b.data.toList st q).inside = false ∧
      (classCarryAt b.data.toList st q).oddRun = false ∧
      (∀ p, p < q → b[p]? = some 0x22 →
        (classCarryAt b.data.toList st p).inside = true) := by
  subst hb
  have hq1 : q = 1 := by
    have hlen := congrArg ByteString.length hdrop
    rw [ByteString.length_drop, ByteString.length_cons] at hlen
    simp only [ByteString.length_cons] at hq
    omega
  subst hq1
  have hstate : classCarryAt ((0x22 +: rest).data.toList) st 1 = ⟨false, false⟩ := by
    rw [ByteString.data_toList_cons, classCarryAt_succ]
    simp only [List.getElem?_cons_zero]
    rw [show classCarryAt ((0x22 : UInt8) :: rest.data.toList) st 0 = st from by
      simp [classCarryAt]]
    simp [classStep, inStringAfter, isUnescapedQuote, IsQuoteB, IsBackslashB, hins, hodd]
  refine ⟨?_, ?_, ?_⟩
  · rw [hstate]
  · rw [hstate]
  · intro p hp hpq
    have hp0 : p = 0 := by omega
    subst hp0
    simpa [classCarryAt] using hins

private theorem strChars_carry {b : Bytes} {cs : List Nat} {after : Bytes}
    (h : StrChars .strict b cs after) :
    ∀ (st : ClassState), st.inside = true → st.oddRun = false →
      ∀ q, q ≤ b.length → b.drop q = after →
        (classCarryAt b.data.toList st q).inside = false ∧
          (classCarryAt b.data.toList st q).oddRun = false ∧
          (∀ p, p < q → b[p]? = some 0x22 →
            (classCarryAt b.data.toList st p).inside = true) := by
  induction h with
  | @nil rest0 =>
      intro st hins hodd q hq hdrop
      exact strChars_nil_carry rfl st hins hodd hq hdrop
  | @cons b0 c0 mid0 rest0 cs0 hchar htail ih =>
      intro st hins hodd q hq hdrop
      have hrestlt : b0.length - q < mid0.length := by
        have h := strChars_rest_lt htail
        rw [← hdrop, ByteString.length_drop] at h
        exact h
      have hqge : b0.length - mid0.length ≤ q := by
        apply Classical.byContradiction
        intro hlt
        have hlen := congrArg ByteString.length hdrop
        rw [ByteString.length_drop] at hlen
        omega
      have hdropn : b0.drop (b0.length - mid0.length) = mid0 := strChar_drop hchar
      have hmid_drop' : mid0.drop (q - (b0.length - mid0.length)) = b0.drop q := by
        calc mid0.drop (q - (b0.length - mid0.length))
            = (b0.drop (b0.length - mid0.length)).drop
                (q - (b0.length - mid0.length)) := by rw [hdropn]
          _ = b0.drop ((b0.length - mid0.length) +
                (q - (b0.length - mid0.length))) :=
                ByteString.drop_drop b0 (i := q - (b0.length - mid0.length))
          _ = b0.drop q := by
                rw [show (b0.length - mid0.length) +
                  (q - (b0.length - mid0.length)) = q by omega]
      have hmid_drop := hmid_drop'.trans hdrop
      have hchar' := strChar_carry hchar st hins hodd
      have hih := ih (classCarryAt b0.data.toList st (b0.length - mid0.length))
        hchar'.1 hchar'.2.1 (q - (b0.length - mid0.length)) (by omega) hmid_drop
      have hcomp : classCarryAt b0.data.toList st q =
          classCarryAt mid0.data.toList
            (classCarryAt b0.data.toList st (b0.length - mid0.length))
            (q - (b0.length - mid0.length)) := by
        have h := classCarryAt_drop_eq hdropn st (q - (b0.length - mid0.length))
        rw [show (b0.length - mid0.length) +
          (q - (b0.length - mid0.length)) = q by omega] at h
        exact h
      refine ⟨?_, ?_, ?_⟩
      · rw [hcomp]; exact hih.1
      · rw [hcomp]; exact hih.2.1
      · intro p hp hpq
        by_cases hpn : p < b0.length - mid0.length
        · exact hchar'.2.2 p hpn hpq
        · have hple : b0.length - mid0.length ≤ p := Nat.le_of_not_lt hpn
          have hp' : p - (b0.length - mid0.length) < q - (b0.length - mid0.length) := by omega
          have hmidq : mid0[p - (b0.length - mid0.length)]? = some 0x22 := by
            rw [drop_getElem?_eq hdropn hple]; exact hpq
          have hres := hih.2.2 (p - (b0.length - mid0.length)) hp' hmidq
          rw [show p = b0.length - mid0.length + (p - (b0.length - mid0.length)) by omega,
            classCarryAt_drop_eq hdropn st (p - (b0.length - mid0.length))]
          exact hres

/-! ### The string literal's alignment -/

private theorem stringAt_align {bsv : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt .strict bsv i j cs) (hq : bsv[i]? = some 0x22)
    (hout : CStart bsv i) :
    CStart bsv j ∧
      (∀ p, i < p → p < j → bsv[p]? = some 0x22 →
        (classCarryAt bsv.data.toList ⟨false, false⟩ p).inside = true) := by
  obtain ⟨-, rest, hchars, hdrop⟩ := h
  obtain ⟨hin, hodd⟩ := hout
  have hlist : bsv.data.toList[i]? = some (0x22 : UInt8) := by
    rw [Array.getElem?_toList, ← ByteString.getElem?_eq_data]; exact hq
  have hstep : classCarryAt bsv.data.toList ⟨false, false⟩ (i + 1) = ⟨true, false⟩ := by
    rw [classCarryAt_succ, hlist]
    simp [classStep, inStringAfter, isUnescapedQuote, IsQuoteB, IsBackslashB, hin, hodd]
  have hrestlt : rest.length < (bsv.drop (i + 1)).length := strChars_rest_lt hchars
  have hdrop_j' : bsv.drop (bsv.length - rest.length) = rest := by
    by_cases hj : j ≤ bsv.length
    · have hlen := congrArg ByteString.length hdrop
      rw [ByteString.length_drop] at hlen
      have hje : bsv.length - rest.length = j := by omega
      rw [hje]; exact hdrop
    · have hjge : bsv.length < j := Nat.lt_of_not_le hj
      have hlen := congrArg ByteString.length hdrop
      rw [ByteString.length_drop, Nat.sub_eq_zero_of_le (Nat.le_of_lt hjge)] at hlen
      have hrest0 : rest = ByteString.empty := by
        rcases ByteString.eq_empty_or_cons rest with he | ⟨b, r, hb⟩
        · exact he
        · rw [hb, ByteString.length_cons] at hlen; omega
      rw [hrest0, ByteString.length_empty, Nat.sub_zero, ByteString.drop_length]
  have hi1_le : i + 1 ≤ bsv.length - rest.length := by
    have h := hrestlt
    rw [ByteString.length_drop] at h
    omega
  have hq'_le : (bsv.length - rest.length) - (i + 1) ≤ (bsv.drop (i + 1)).length := by
    rw [ByteString.length_drop]; omega
  have hdrop'' : (bsv.drop (i + 1)).drop ((bsv.length - rest.length) - (i + 1)) = rest := by
    rw [ByteString.drop_drop,
      show i + 1 + ((bsv.length - rest.length) - (i + 1)) = bsv.length - rest.length by omega]
    exact hdrop_j'
  have hres := strChars_carry hchars ⟨true, false⟩ rfl rfl
    ((bsv.length - rest.length) - (i + 1)) hq'_le hdrop''
  have hcomp : ∀ q, classCarryAt bsv.data.toList ⟨false, false⟩ ((i + 1) + q) =
      classCarryAt (bsv.drop (i + 1)).data.toList ⟨true, false⟩ q := by
    intro q
    rw [classCarryAt_drop, hstep, ← ByteString.data_toList_drop]
  have hC' : CStart bsv (bsv.length - rest.length) := by
    refine ⟨?_, ?_⟩
    · rw [show bsv.length - rest.length =
          (i + 1) + ((bsv.length - rest.length) - (i + 1)) by omega, hcomp]
      exact hres.1
    · rw [show bsv.length - rest.length =
          (i + 1) + ((bsv.length - rest.length) - (i + 1)) by omega, hcomp]
      exact hres.2.1
  refine ⟨?_, ?_⟩
  · by_cases hj : j ≤ bsv.length
    · have hlen := congrArg ByteString.length hdrop
      rw [ByteString.length_drop] at hlen
      have hje : bsv.length - rest.length = j := by omega
      rw [← hje]; exact hC'
    · have hjge : bsv.length ≤ j := Nat.le_of_not_le hj
      have hje : bsv.length - rest.length = bsv.length := by
        have hlen := congrArg ByteString.length hdrop
        rw [ByteString.length_drop, Nat.sub_eq_zero_of_le hjge] at hlen
        omega
      have hjlen : classCarryAt bsv.data.toList (⟨false, false⟩ : ClassState) j =
          classCarryAt bsv.data.toList (⟨false, false⟩ : ClassState) (bsv.data.toList).length :=
        classCarryAt_of_le_length (by rw [dataLength]; exact hjge)
      have hclen : classCarryAt bsv.data.toList (⟨false, false⟩ : ClassState)
            (bsv.length - rest.length) =
          classCarryAt bsv.data.toList (⟨false, false⟩ : ClassState) (bsv.data.toList).length :=
        classCarryAt_of_le_length (by rw [dataLength]; omega)
      refine ⟨?_, ?_⟩
      · rw [hjlen, ← hclen]; exact hC'.1
      · rw [hjlen, ← hclen]; exact hC'.2
  · intro p hpi hpj hpq
    by_cases hpj' : p < bsv.length - rest.length
    · have hp'' : p - (i + 1) < (bsv.length - rest.length) - (i + 1) := by omega
      have hbyte : (bsv.drop (i + 1))[p - (i + 1)]? = some 0x22 := by
        rw [getElem?_drop_eq, show i + 1 + (p - (i + 1)) = p by omega]
        exact hpq
      rw [show p = (i + 1) + (p - (i + 1)) by omega, hcomp]
      exact hres.2.2 (p - (i + 1)) hp'' hbyte
    · have hpge : bsv.length - rest.length ≤ p := Nat.le_of_not_lt hpj'
      by_cases hjle : j ≤ bsv.length
      · have hlen := congrArg ByteString.length hdrop
        rw [ByteString.length_drop] at hlen
        have hje : bsv.length - rest.length = j := by omega
        omega
      · have hjge : bsv.length < j := Nat.lt_of_not_le hjle
        have hlen := congrArg ByteString.length hdrop
        rw [ByteString.length_drop, Nat.sub_eq_zero_of_le (Nat.le_of_lt hjge)] at hlen
        have hpv : p < bsv.length := (ByteString.getElem?_eq_some_iff.mp hpq).1
        omega

/-! ### Region helpers -/

private theorem hasPrefix_literal_getElem? {bs : Bytes} {i : Nat} {lit : List UInt8}
    (h : HasPrefix bs i (literal lit)) {k : Nat} (hk : k < lit.length) :
    bs[i + k]? = lit[k]? := by
  have h' := congrArg (fun x : Bytes => x[k]?) h
  rw [ByteString.getElem?_take, ite_eq_left (by simpa using hk),
    ByteString.getElem?_literal] at h'
  rw [getElem?_drop_eq] at h'
  exact h'

private theorem hasPrefix_plain_range {bsv : Bytes} {i : Nat} {lit : List UInt8}
    (h : HasPrefix bsv i (literal lit))
    (hq : ∀ x ∈ lit, x ≠ 0x22) (hb : ∀ x ∈ lit, x ≠ 0x5C) :
    (∀ p, i ≤ p → p < i + lit.length → bsv[p]? ≠ some 0x22) ∧
      (∀ p, i ≤ p → p < i + lit.length → bsv[p]? ≠ some 0x5C) := by
  constructor
  · intro p hip hplt he
    obtain ⟨k, rfl⟩ : ∃ k, p = i + k := ⟨p - i, by omega⟩
    have hk : k < lit.length := by omega
    rw [hasPrefix_literal_getElem? h hk, List.getElem?_eq_getElem hk] at he
    exact hq _ (List.getElem_mem hk) (Option.some.inj he)
  · intro p hip hplt he
    obtain ⟨k, rfl⟩ : ∃ k, p = i + k := ⟨p - i, by omega⟩
    have hk : k < lit.length := by omega
    rw [hasPrefix_literal_getElem? h hk, List.getElem?_eq_getElem hk] at he
    exact hb _ (List.getElem_mem hk) (Option.some.inj he)

private theorem spaceAt_no_quote {bsv : Bytes} {a b : Nat} (h : SpaceAt bsv a b) :
    ∀ p, a ≤ p → p < b → bsv[p]? ≠ some 0x22 := by
  intro p ha hb he
  exact absurd (h.2 p 0x22 ha hb he) (by decide)

private theorem spaceAt_no_backslash {bsv : Bytes} {a b : Nat} (h : SpaceAt bsv a b) :
    ∀ p, a ≤ p → p < b → bsv[p]? ≠ some 0x5C := by
  intro p ha hb he
  exact absurd (h.2 p 0x5C ha hb he) (by decide)

private theorem cstart_of_plain_range {bsv : Bytes} {a b : Nat} (hab : a ≤ b)
    (hnoq : ∀ p, a ≤ p → p < b → bsv[p]? ≠ some 0x22)
    (hnob : ∀ p, a ≤ p → p < b → bsv[p]? ≠ some 0x5C)
    (ha : CStart bsv a) : CStart bsv b := by
  obtain ⟨hins, hodd⟩ := ha
  have hmain := classCarryAt_plain_lt
    (l := bsv.data.toList.drop a) (st := classCarryAt bsv.data.toList ⟨false, false⟩ a)
    hodd (b - a)
    (fun p _ he => by
      rw [List.getElem?_drop] at he
      rw [dataList_getElem?] at he
      exact hnoq (a + p) (by omega) (by omega) he)
    (fun p _ he => by
      rw [List.getElem?_drop] at he
      rw [dataList_getElem?] at he
      exact hnob (a + p) (by omega) (by omega) he)
  have hcomp : classCarryAt bsv.data.toList ⟨false, false⟩ b =
      classCarryAt (bsv.data.toList.drop a)
        (classCarryAt bsv.data.toList ⟨false, false⟩ a) (b - a) := by
    have h := classCarryAt_drop bsv.data.toList ⟨false, false⟩ a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  refine ⟨?_, ?_⟩
  · rw [hcomp, hmain.1, hins]
  · rw [hcomp, hmain.2]

private theorem cstart_succ_of_plain {bsv : Bytes} {p : Nat} {b : UInt8}
    (hb : bsv[p]? = some b) (hq : b ≠ 0x22) (hbl : b ≠ 0x5C) (h : CStart bsv p) :
    CStart bsv (p + 1) := by
  obtain ⟨hins, hodd⟩ := h
  have hlist : bsv.data.toList[p]? = some b := by
    rw [dataList_getElem?]; exact hb
  have hstep : classCarryAt bsv.data.toList ⟨false, false⟩ (p + 1) =
      classStep (classCarryAt bsv.data.toList ⟨false, false⟩ p) b := by
    rw [classCarryAt_succ, hlist]
  refine ⟨?_, ?_⟩
  · rw [hstep, classStep_of_ne_quote_ne_backslash hq hbl, hins]
  · rw [hstep, classStep_of_ne_quote_ne_backslash hq hbl]

private theorem numberAt_plain {bsv : Bytes} {i j : Nat} (h : NumberAt bsv i j) :
    (∀ p, i ≤ p → p < j → bsv[p]? ≠ some 0x22) ∧
      (∀ p, i ≤ p → p < j → bsv[p]? ≠ some 0x5C) := by
  obtain ⟨hij, hnum⟩ := h
  have hall := rfcNumber_allConstituent hnum
  constructor
  · intro p hip hpj he
    have hpv : p < bsv.length := (ByteString.getElem?_eq_some_iff.mp he).1
    have hp_lt : p - i < ((bsv.drop i).take (j - i)).length := by
      rw [ByteString.length_take, ByteString.length_drop]
      by_cases hji : j - i ≤ bsv.length - i
      · rw [Nat.min_eq_left hji]; omega
      · rw [Nat.min_eq_right (Nat.le_of_not_le hji)]; omega
    have hbyte : ((bsv.drop i).take (j - i))[p - i]? = some 0x22 := by
      rw [ByteString.getElem?_take, ite_eq_left (by omega), ByteString.getElem?_drop,
        show i + (p - i) = p by omega]
      exact he
    have helem : ((bsv.drop i).take (j - i))[p - i] = 0x22 := by
      have hsome := ByteString.getElem?_eq_getElem hp_lt
      rw [hsome] at hbyte
      exact Option.some.inj hbyte
    have hmem := ByteString.getElem_mem hp_lt
    rw [helem] at hmem
    exact absurd (hall _ hmem) (by decide)
  · intro p hip hpj he
    have hpv : p < bsv.length := (ByteString.getElem?_eq_some_iff.mp he).1
    have hp_lt : p - i < ((bsv.drop i).take (j - i)).length := by
      rw [ByteString.length_take, ByteString.length_drop]
      by_cases hji : j - i ≤ bsv.length - i
      · rw [Nat.min_eq_left hji]; omega
      · rw [Nat.min_eq_right (Nat.le_of_not_le hji)]; omega
    have hbyte : ((bsv.drop i).take (j - i))[p - i]? = some 0x5C := by
      rw [ByteString.getElem?_take, ite_eq_left (by omega), ByteString.getElem?_drop,
        show i + (p - i) = p by omega]
      exact he
    have helem : ((bsv.drop i).take (j - i))[p - i] = 0x5C := by
      have hsome := ByteString.getElem?_eq_getElem hp_lt
      rw [hsome] at hbyte
      exact Option.some.inj hbyte
    have hmem := ByteString.getElem_mem hp_lt
    rw [helem] at hmem
    exact absurd (hall _ hmem) (by decide)

private theorem quote_ne_left {bsv : Bytes} {p : Nat} {b : UInt8}
    (hb : bsv[p]? = some b) (hne : b ≠ 0x22) : bsv[p]? ≠ some 0x22 := by
  rw [hb]; exact fun h => hne (Option.some.inj h)

/-- A strict string literal ends at or after its opening quote. -/
private theorem stringAt_start_le {bsv : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt .strict bsv i j cs) : i ≤ j := by
  obtain ⟨hq, rest, hchars, hdrop⟩ := h
  apply Classical.byContradiction
  intro hlt
  have hji : j < i := Nat.lt_of_not_le hlt
  have hilen : i < bsv.size := (ByteString.getElem?_eq_some_iff.mp hq).1
  have hrest : rest.length < (bsv.drop (i + 1)).length := strChars_rest_lt hchars
  rw [ByteString.length_drop] at hrest
  have hlen := congrArg ByteString.length hdrop
  rw [ByteString.length_drop] at hlen
  simp only [ByteString.length_eq_size] at *
  omega

/-! ### The value locator

The six relations of the grammar are mutually recursive: a value's array body
holds an element list whose values are again values.  A single strong recursion
over a fuel that bounds each case's span replaces the mutual block.  The wrapper
`AlignCase` carries the relation proof together with the case's start, stop and
offset, and the conclusion records that the case's start is at most its stop, so
a later phase can place its own cursor inside the span.

The locator property is the second conjunct: every entry quote inside the span
that is outside a string is the opening quote of a strict string literal that
ends no later than the span does. -/

private inductive AlignCase (bsv : Bytes) : Type where
  | value (i : Nat) (v : JSON.Value) (j : Nat) (h : ValueAt .strict bsv i v j)
  | arrBody (i : Nat) (vs : List JSON.Value) (k : Nat) (h : ArrBody .strict bsv i vs k)
  | elems (i : Nat) (vs : List JSON.Value) (k : Nat) (h : Elems .strict bsv i vs k)
  | member (i : Nat) (mem : List Nat × JSON.Value) (j : Nat) (h : Member .strict bsv i mem j)
  | members (i : Nat) (ms : List (List Nat × JSON.Value)) (k : Nat)
      (h : Members .strict bsv i ms k)
  | objBody (i : Nat) (ms : List (List Nat × JSON.Value)) (k : Nat)
      (h : ObjBody .strict bsv i ms k)

private def AlignCase.start {bsv : Bytes} : AlignCase bsv → Nat
  | .value i _ _ _ => i
  | .arrBody i _ _ _ => i
  | .elems i _ _ _ => i
  | .member i _ _ _ => i
  | .members i _ _ _ => i
  | .objBody i _ _ _ => i

private def AlignCase.stop {bsv : Bytes} : AlignCase bsv → Nat
  | .value _ _ j _ => j
  | .arrBody _ _ k _ => k
  | .elems _ _ k _ => k
  | .member _ _ j _ => j
  | .members _ _ k _ => k
  | .objBody _ _ k _ => k

private def AlignCase.wt {bsv : Bytes} : AlignCase bsv → Nat
  | .value .. => 0
  | .arrBody .. => 2
  | .elems .. => 1
  | .member .. => 1
  | .members .. => 2
  | .objBody .. => 3

private theorem align_all (bsv : Bytes) :
    ∀ (fuel : Nat) (c : AlignCase bsv),
      (bsv.size - c.start) * 8 + c.wt < fuel → CStart bsv c.start →
        c.start ≤ c.stop ∧ CStart bsv c.stop ∧
          (∀ p, c.start ≤ p → p < c.stop → bsv[p]? = some 0x22 → CStart bsv p →
            ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ c.stop) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      intro c
      cases c with
      | value i v j h =>
          change (bsv.size - i) * 8 + 0 < fuel → CStart bsv i →
            i ≤ j ∧ CStart bsv j ∧
              (∀ p, i ≤ p → p < j → bsv[p]? = some 0x22 → CStart bsv p →
                ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ j)
          intro hfuel hi
          cases h with
          | null hp =>
              have hplain := hasPrefix_plain_range (lit := [0x6E, 0x75, 0x6C, 0x6C]) hp
                (by decide) (by decide)
              refine ⟨by omega,
                cstart_of_plain_range (by omega) hplain.1 hplain.2 hi, ?_⟩
              intro p hip hpj hpq _
              exact absurd hpq (hplain.1 p hip (by simpa using hpj))
          | true hp =>
              have hplain := hasPrefix_plain_range (lit := [0x74, 0x72, 0x75, 0x65]) hp
                (by decide) (by decide)
              refine ⟨by omega,
                cstart_of_plain_range (by omega) hplain.1 hplain.2 hi, ?_⟩
              intro p hip hpj hpq _
              exact absurd hpq (hplain.1 p hip (by simpa using hpj))
          | false hp =>
              have hplain := hasPrefix_plain_range (lit := [0x66, 0x61, 0x6C, 0x73, 0x65]) hp
                (by decide) (by decide)
              refine ⟨by omega,
                cstart_of_plain_range (by omega) hplain.1 hplain.2 hi, ?_⟩
              intro p hip hpj hpq _
              exact absurd hpq (hplain.1 p hip (by simpa using hpj))
          | number hn =>
              have hplain := numberAt_plain hn
              refine ⟨hn.1, cstart_of_plain_range hn.1 hplain.1 hplain.2 hi, ?_⟩
              intro p hip hpj hpq _
              exact absurd hpq (hplain.1 p hip hpj)
          | @string i j cs hs =>
              have hstr := stringAt_align hs hs.1 hi
              refine ⟨stringAt_start_le hs, hstr.1, ?_⟩
              intro p hip hpj hpq hcp
              by_cases hpi : p = i
              · subst hpi
                obtain ⟨rest, hchars, hdrop⟩ := hs.2
                have hjpos : 0 < j := by
                  apply Classical.byContradiction
                  intro h
                  have hj0 : j = 0 := Nat.eq_zero_of_not_pos h
                  have hrest0 : rest = bsv := by
                    rw [← hdrop, hj0, ByteString.drop_zero]
                  have hlt := strChars_rest_lt hchars
                  rw [ByteString.length_drop] at hlt
                  rw [hrest0] at hlt
                  omega
                refine ⟨cs, j - 1, ?_, by omega⟩
                rw [show j - 1 + 1 = j by omega]
                exact hs
              · have hip' : i < p := Nat.lt_of_le_of_ne hip (Ne.symm hpi)
                have hins := hstr.2 p hip' hpj hpq
                rw [hcp.1] at hins
                cases hins
          | @array _ k vs hl hb hr =>
              have hstep : CStart bsv (i + 1) :=
                cstart_succ_of_plain hl (by decide) (by decide) hi
              have hsp : SpaceAt bsv (i + 1) (skipFrom bsv (i + 1)) :=
                skipFrom_space bsv (i + 1)
              have hspc : CStart bsv (skipFrom bsv (i + 1)) :=
                cstart_of_plain_range (skipFrom_ge bsv (i + 1)) (spaceAt_no_quote hsp)
                  (spaceAt_no_backslash hsp) hstep
              have hilen : i < bsv.size := (ByteString.getElem?_eq_some_iff.mp hl).1
              have hge : i + 1 ≤ skipFrom bsv (i + 1) := skipFrom_ge bsv (i + 1)
              have hle : skipFrom bsv (i + 1) ≤ bsv.size := by
                have h' : i + 1 ≤ bsv.length := by
                  rw [ByteString.length_eq_size]; omega
                exact skipFrom_le_length bsv (i + 1) h'
              let m' := (bsv.size - skipFrom bsv (i + 1)) * 8 + 2
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - skipFrom bsv (i + 1)) * 8 + 2 < m' + 1 := by
                dsimp [m']; omega
              have hbody := ih (m' + 1) (by omega)
                (.arrBody (skipFrom bsv (i + 1)) vs k hb) hmeas hspc
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hbody
              have hbody_le : skipFrom bsv (i + 1) ≤ k := hbody.1
              have hjc : CStart bsv (k + 1) :=
                cstart_succ_of_plain hr (by decide) (by decide) hbody.2.1
              refine ⟨by omega, hjc, ?_⟩
              intro p hip hpj hpq hcp
              by_cases hpi : p = i
              · subst hpi; exact absurd hpq (quote_ne_left hl (by decide))
              · by_cases hpk : p = k
                · subst hpk; exact absurd hpq (quote_ne_left hr (by decide))
                · have hpltk : p < k := by omega
                  by_cases hpb : p < skipFrom bsv (i + 1)
                  · exact absurd hpq (spaceAt_no_quote hsp p (by omega) hpb)
                  · have hpge : skipFrom bsv (i + 1) ≤ p := Nat.le_of_not_lt hpb
                    obtain ⟨cso, closeo, hstro, hleo⟩ := hbody.2.2 p hpge hpltk hpq hcp
                    exact ⟨cso, closeo, hstro, Nat.le_trans hleo (Nat.le_succ k)⟩
          | @object _ k ms hl hb hr =>
              have hstep : CStart bsv (i + 1) :=
                cstart_succ_of_plain hl (by decide) (by decide) hi
              have hsp : SpaceAt bsv (i + 1) (skipFrom bsv (i + 1)) :=
                skipFrom_space bsv (i + 1)
              have hspc : CStart bsv (skipFrom bsv (i + 1)) :=
                cstart_of_plain_range (skipFrom_ge bsv (i + 1)) (spaceAt_no_quote hsp)
                  (spaceAt_no_backslash hsp) hstep
              have hilen : i < bsv.size := (ByteString.getElem?_eq_some_iff.mp hl).1
              have hge : i + 1 ≤ skipFrom bsv (i + 1) := skipFrom_ge bsv (i + 1)
              have hle : skipFrom bsv (i + 1) ≤ bsv.size := by
                have h' : i + 1 ≤ bsv.length := by
                  rw [ByteString.length_eq_size]; omega
                exact skipFrom_le_length bsv (i + 1) h'
              let m' := (bsv.size - skipFrom bsv (i + 1)) * 8 + 3
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - skipFrom bsv (i + 1)) * 8 + 3 < m' + 1 := by
                dsimp [m']; omega
              have hbody := ih (m' + 1) (by omega)
                (.objBody (skipFrom bsv (i + 1)) ms k hb) hmeas hspc
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hbody
              have hbody_le : skipFrom bsv (i + 1) ≤ k := hbody.1
              have hjc : CStart bsv (k + 1) :=
                cstart_succ_of_plain hr (by decide) (by decide) hbody.2.1
              refine ⟨by omega, hjc, ?_⟩
              intro p hip hpj hpq hcp
              by_cases hpi : p = i
              · subst hpi; exact absurd hpq (quote_ne_left hl (by decide))
              · by_cases hpk : p = k
                · subst hpk; exact absurd hpq (quote_ne_left hr (by decide))
                · have hpltk : p < k := by omega
                  by_cases hpb : p < skipFrom bsv (i + 1)
                  · exact absurd hpq (spaceAt_no_quote hsp p (by omega) hpb)
                  · have hpge : skipFrom bsv (i + 1) ≤ p := Nat.le_of_not_lt hpb
                    obtain ⟨cso, closeo, hstro, hleo⟩ := hbody.2.2 p hpge hpltk hpq hcp
                    exact ⟨cso, closeo, hstro, Nat.le_trans hleo (Nat.le_succ k)⟩
      | arrBody i vs k h =>
          change (bsv.size - i) * 8 + 2 < fuel → CStart bsv i →
            i ≤ k ∧ CStart bsv k ∧
              (∀ p, i ≤ p → p < k → bsv[p]? = some 0x22 → CStart bsv p →
                ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ k)
          intro hfuel hi
          cases h with
          | empty hc =>
              refine ⟨Nat.le_refl i, hi, ?_⟩
              intro p hip hpj
              exact absurd hpj (by omega)
          | @elems i k vs he hc =>
              let m' := (bsv.size - i) * 8 + 1
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - i) * 8 + 1 < m' + 1 := by dsimp [m']; omega
              have hea := ih (m' + 1) hlt (.elems i vs k he) hmeas hi
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hea
              have hea_le : i ≤ k := hea.1
              refine ⟨by omega, hea.2.1, ?_⟩
              intro p hip hpj hpq hcp
              exact hea.2.2 p hip hpj hpq hcp
      | elems i vs k h =>
          change (bsv.size - i) * 8 + 1 < fuel → CStart bsv i →
            i ≤ k ∧ CStart bsv k ∧
              (∀ p, i ≤ p → p < k → bsv[p]? = some 0x22 → CStart bsv p →
                ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ k)
          intro hfuel hi
          cases h with
          | @last _ j _ v hv hw =>
              let m' := (bsv.size - i) * 8 + 0
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - i) * 8 + 0 < m' + 1 := by dsimp [m']; omega
              have hva := ih (m' + 1) hlt (.value i v j hv) hmeas hi
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hva
              have hva_le : i ≤ j := hva.1
              have hjle : j ≤ k := hw.1
              refine ⟨by omega,
                cstart_of_plain_range hw.1 (spaceAt_no_quote hw) (spaceAt_no_backslash hw)
                  hva.2.1, ?_⟩
              intro p hip hpj hpq hcp
              by_cases hpv : p < j
              · obtain ⟨cso, closeo, hstro, hleo⟩ := hva.2.2 p hip hpv hpq hcp
                exact ⟨cso, closeo, hstro, Nat.le_trans hleo hw.1⟩
              · exact absurd hpq (spaceAt_no_quote hw p (by omega) hpj)
          | @cons _ j1 j2 j3 _ v vs hv hw1 hc hw2 hr =>
              let m1 := (bsv.size - i) * 8 + 0
              have hlt1 : m1 + 1 < fuel := by dsimp [m1]; omega
              have hmeas1 : (bsv.size - i) * 8 + 0 < m1 + 1 := by dsimp [m1]; omega
              have hva := ih (m1 + 1) hlt1 (.value i v j1 hv) hmeas1 hi
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hva
              have hva_le : i ≤ j1 := hva.1
              have hsp1 := cstart_of_plain_range hw1.1 (spaceAt_no_quote hw1)
                (spaceAt_no_backslash hw1) hva.2.1
              have hcomma : CStart bsv (j2 + 1) :=
                cstart_succ_of_plain hc (by decide) (by decide) hsp1
              have hsp2 := cstart_of_plain_range hw2.1 (spaceAt_no_quote hw2)
                (spaceAt_no_backslash hw2) hcomma
              have hj1j2 : j1 ≤ j2 := hw1.1
              have hj2j3 : j2 + 1 ≤ j3 := hw2.1
              have hj2len : j2 < bsv.size := (ByteString.getElem?_eq_some_iff.mp hc).1
              let m2 := (bsv.size - j3) * 8 + 1
              have hpos : i < j3 := by omega
              have hlt2 : m2 + 1 < fuel := by dsimp [m2]; omega
              have hmeas2 : (bsv.size - j3) * 8 + 1 < m2 + 1 := by dsimp [m2]; omega
              have htail := ih (m2 + 1) hlt2 (.elems j3 vs k hr) hmeas2 hsp2
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at htail
              have htail_le : j3 ≤ k := htail.1
              refine ⟨by omega, htail.2.1, ?_⟩
              intro p hip hpj hpq hcp
              by_cases h1 : p < j1
              · obtain ⟨cso, closeo, hstro, hleo⟩ := hva.2.2 p hip h1 hpq hcp
                have hj : j1 ≤ k := by omega
                exact ⟨cso, closeo, hstro, Nat.le_trans hleo hj⟩
              · by_cases h2 : p < j2
                · exact absurd hpq (spaceAt_no_quote hw1 p (by omega) h2)
                · by_cases h3 : p = j2
                  · subst h3; exact absurd hpq (quote_ne_left hc (by decide))
                  · have h4 : j2 + 1 ≤ p := by omega
                    by_cases h5 : p < j3
                    · exact absurd hpq (spaceAt_no_quote hw2 p h4 h5)
                    · exact htail.2.2 p (by omega) hpj hpq hcp
      | member i mem j h =>
          change (bsv.size - i) * 8 + 1 < fuel → CStart bsv i →
            i ≤ j ∧ CStart bsv j ∧
              (∀ p, i ≤ p → p < j → bsv[p]? = some 0x22 → CStart bsv p →
                ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ j)
          intro hfuel hi
          cases h with
          | @mk _ j1 j2 j3 _ cs v hk hw1 hc hw2 hv =>
              have hstr := stringAt_align hk hk.1 hi
              have hstrle : i ≤ j1 := stringAt_start_le hk
              have hsp1 := cstart_of_plain_range hw1.1 (spaceAt_no_quote hw1)
                (spaceAt_no_backslash hw1) hstr.1
              have hcolon : CStart bsv (j2 + 1) :=
                cstart_succ_of_plain hc (by decide) (by decide) hsp1
              have hsp2 := cstart_of_plain_range hw2.1 (spaceAt_no_quote hw2)
                (spaceAt_no_backslash hw2) hcolon
              have hj1j2 : j1 ≤ j2 := hw1.1
              have hj2j3 : j2 + 1 ≤ j3 := hw2.1
              have hj2len : j2 < bsv.size := (ByteString.getElem?_eq_some_iff.mp hc).1
              let m' := (bsv.size - j3) * 8 + 0
              have hpos : i < j3 := by omega
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - j3) * 8 + 0 < m' + 1 := by dsimp [m']; omega
              have hval := ih (m' + 1) hlt (.value j3 v j hv) hmeas hsp2
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hval
              have hval_le : j3 ≤ j := hval.1
              refine ⟨by omega, hval.2.1, ?_⟩
              intro p hip hpj hpq hcp
              by_cases h1 : p < j1
              · by_cases hpi : p = i
                · subst hpi
                  obtain ⟨rest, hchars, hdrop⟩ := hk.2
                  have hjpos : 0 < j1 := by
                    apply Classical.byContradiction
                    intro h
                    have hj0 : j1 = 0 := Nat.eq_zero_of_not_pos h
                    have hrest0 : rest = bsv := by
                      rw [← hdrop, hj0, ByteString.drop_zero]
                    have hltc := strChars_rest_lt hchars
                    rw [ByteString.length_drop] at hltc
                    rw [hrest0] at hltc
                    omega
                  refine ⟨cs, j1 - 1, ?_, by omega⟩
                  rw [show j1 - 1 + 1 = j1 by omega]
                  exact hk
                · have hip' : i < p := Nat.lt_of_le_of_ne hip (Ne.symm hpi)
                  have hins := hstr.2 p hip' h1 hpq
                  rw [hcp.1] at hins
                  cases hins
              · by_cases h2 : p < j2
                · exact absurd hpq (spaceAt_no_quote hw1 p (by omega) h2)
                · by_cases h3 : p = j2
                  · subst h3; exact absurd hpq (quote_ne_left hc (by decide))
                  · have h4 : j2 + 1 ≤ p := by omega
                    by_cases h5 : p < j3
                    · exact absurd hpq (spaceAt_no_quote hw2 p h4 h5)
                    · exact hval.2.2 p (by omega) hpj hpq hcp
      | members i ms k h =>
          change (bsv.size - i) * 8 + 2 < fuel → CStart bsv i →
            i ≤ k ∧ CStart bsv k ∧
              (∀ p, i ≤ p → p < k → bsv[p]? = some 0x22 → CStart bsv p →
                ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ k)
          intro hfuel hi
          cases h with
          | @last _ j _ mem hmem hw =>
              let m' := (bsv.size - i) * 8 + 1
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - i) * 8 + 1 < m' + 1 := by dsimp [m']; omega
              have hma := ih (m' + 1) hlt (.member i mem j hmem) hmeas hi
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hma
              have hma_le : i ≤ j := hma.1
              have hjle : j ≤ k := hw.1
              refine ⟨by omega,
                cstart_of_plain_range hw.1 (spaceAt_no_quote hw) (spaceAt_no_backslash hw)
                  hma.2.1, ?_⟩
              intro p hip hpj hpq hcp
              by_cases hpm : p < j
              · obtain ⟨cso, closeo, hstro, hleo⟩ := hma.2.2 p hip hpm hpq hcp
                exact ⟨cso, closeo, hstro, Nat.le_trans hleo hw.1⟩
              · exact absurd hpq (spaceAt_no_quote hw p (by omega) hpj)
          | @cons _ j1 j2 j3 _ mem ms hmem hw1 hc hw2 hr =>
              let m1 := (bsv.size - i) * 8 + 1
              have hlt1 : m1 + 1 < fuel := by dsimp [m1]; omega
              have hmeas1 : (bsv.size - i) * 8 + 1 < m1 + 1 := by dsimp [m1]; omega
              have hma := ih (m1 + 1) hlt1 (.member i mem j1 hmem) hmeas1 hi
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hma
              have hma_le : i ≤ j1 := hma.1
              have hsp1 := cstart_of_plain_range hw1.1 (spaceAt_no_quote hw1)
                (spaceAt_no_backslash hw1) hma.2.1
              have hcomma : CStart bsv (j2 + 1) :=
                cstart_succ_of_plain hc (by decide) (by decide) hsp1
              have hsp2 := cstart_of_plain_range hw2.1 (spaceAt_no_quote hw2)
                (spaceAt_no_backslash hw2) hcomma
              have hj1j2 : j1 ≤ j2 := hw1.1
              have hj2j3 : j2 + 1 ≤ j3 := hw2.1
              have hj2len : j2 < bsv.size := (ByteString.getElem?_eq_some_iff.mp hc).1
              let m2 := (bsv.size - j3) * 8 + 2
              have hpos : i < j3 := by omega
              have hlt2 : m2 + 1 < fuel := by dsimp [m2]; omega
              have hmeas2 : (bsv.size - j3) * 8 + 2 < m2 + 1 := by dsimp [m2]; omega
              have htail := ih (m2 + 1) hlt2 (.members j3 ms k hr) hmeas2 hsp2
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at htail
              have htail_le : j3 ≤ k := htail.1
              refine ⟨by omega, htail.2.1, ?_⟩
              intro p hip hpj hpq hcp
              by_cases h1 : p < j1
              · obtain ⟨cso, closeo, hstro, hleo⟩ := hma.2.2 p hip h1 hpq hcp
                have hj : j1 ≤ k := by omega
                exact ⟨cso, closeo, hstro, Nat.le_trans hleo hj⟩
              · by_cases h2 : p < j2
                · exact absurd hpq (spaceAt_no_quote hw1 p (by omega) h2)
                · by_cases h3 : p = j2
                  · subst h3; exact absurd hpq (quote_ne_left hc (by decide))
                  · have h4 : j2 + 1 ≤ p := by omega
                    by_cases h5 : p < j3
                    · exact absurd hpq (spaceAt_no_quote hw2 p h4 h5)
                    · exact htail.2.2 p (by omega) hpj hpq hcp
      | objBody i ms k h =>
          change (bsv.size - i) * 8 + 3 < fuel → CStart bsv i →
            i ≤ k ∧ CStart bsv k ∧
              (∀ p, i ≤ p → p < k → bsv[p]? = some 0x22 → CStart bsv p →
                ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ k)
          intro hfuel hi
          cases h with
          | empty hc =>
              refine ⟨Nat.le_refl i, hi, ?_⟩
              intro p hip hpj
              exact absurd hpj (by omega)
          | members hm hc =>
              let m' := (bsv.size - i) * 8 + 2
              have hlt : m' + 1 < fuel := by dsimp [m']; omega
              have hmeas : (bsv.size - i) * 8 + 2 < m' + 1 := by dsimp [m']; omega
              have hma := ih (m' + 1) hlt (.members i ms k hm) hmeas hi
              dsimp only [AlignCase.start, AlignCase.stop, AlignCase.wt] at hma
              have hma_le : i ≤ k := hma.1
              refine ⟨by omega, hma.2.1, ?_⟩
              intro p hip hpj hpq hcp
              exact hma.2.2 p hip hpj hpq hcp
/-- The value locator, at one more unit of fuel than the value's own span measure. -/
private theorem valueAt_align {bsv : Bytes} {i : Nat} {v : JSON.Value} {j : Nat}
    (h : ValueAt .strict bsv i v j) (hstart : CStart bsv i) :
    CStart bsv j ∧
      (∀ p, i ≤ p → p < j → bsv[p]? = some 0x22 → CStart bsv p →
        ∃ cs close, StringAt .strict bsv p (close + 1) cs ∧ close + 1 ≤ j) := by
  have hmeas : (bsv.size - i) * 8 + 0 < (bsv.size - i) * 8 + 1 := by omega
  have hres := align_all bsv ((bsv.size - i) * 8 + 1) (.value i v j h) hmeas hstart
  exact ⟨hres.2.1, hres.2.2⟩

/-- The skip of a leading whitespace run starts outside a string with an even
backslash parity: whitespace bytes are neither quotes nor backslashes. -/
private theorem cstart_skipFrom (bsv : Bytes) : CStart bsv (skipFrom bsv 0) := by
  have hsp := skipFrom_space bsv 0
  have hnoq : ∀ p, p < skipFrom bsv 0 → bsv.data.toList[p]? ≠ some 0x22 := by
    intro p hp he
    have hb : bsv[p]? = some 0x22 := by
      rw [← dataList_getElem?]; exact he
    have hs := hsp.2 p 0x22 (Nat.zero_le p) hp hb
    exact absurd hs (by decide)
  have hnob : ∀ p, p < skipFrom bsv 0 → bsv.data.toList[p]? ≠ some 0x5C := by
    intro p hp he
    have hb : bsv[p]? = some 0x5C := by
      rw [← dataList_getElem?]; exact he
    have hs := hsp.2 p 0x5C (Nat.zero_le p) hp hb
    exact absurd hs (by decide)
  have hmain := classCarryAt_plain_lt (l := bsv.data.toList) ⟨false, false⟩ rfl
    (skipFrom bsv 0) hnoq hnob
  exact ⟨hmain.1, hmain.2⟩


/-! ## Locating the guarded string bodies -/

/-- Every guarded opening entry is the opening quote of a strict string literal
in the accepted document. -/
theorem stringAt_of_guarded_refOk {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (href : ∃ rt : Tape, parseBytes Limits.default bs = .ok rt)
    {k : Nat} (hg : StagedGuarded st k) :
    ∃ j cs, StringAt .strict bs (StagedBodyQuote st k) j cs := by
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]; exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := by
    have hrun' := hrun
    cases hrun' with
    | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
        exact adapterPre_adapterOf (by
          simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)
  have hwf : StagedWellFormed st := stagedWellFormed_of_staged hpre hrun
  have hdoclen : st.doc.length = st.n := hwf.1
  have hdocBytes : Agreement.docBytes (stagedState st) st.n = bs := by
    have h := docBytes_staged_eq hrun
    simpa [bytesOf_adapterOf] using h
  have hdocView : StringBody.docView st.doc st.n = bs := by
    rw [show StringBody.docView st.doc st.n =
      Agreement.docBytes (stagedState st) st.n from rfl]
    exact hdocBytes
  obtain ⟨rt, hrt⟩ := href
  obtain ⟨-, v, hvalid, -⟩ := (parseBytes_sound Limits.default bs).1 rt hrt
  have hstrict : TextAt .strict bs v := (valid_iff_strict bs v).mp hvalid
  obtain ⟨i, j, hskip0, hv, hskipj⟩ := hstrict
  obtain ⟨hklen, hinside, hdocq⟩ := hg
  have hreal : StagedBodyQuote st k < st.n := by
    apply Classical.byContradiction
    intro h
    have hge : st.n ≤ StagedBodyQuote st k := Nat.le_of_not_lt h
    have hzero : st.doc.getD (StagedBodyQuote st k) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hzero] at hdocq
    exact absurd hdocq (by decide)
  have hbsq : bs[StagedBodyQuote st k]? = some 0x22 := by
    have hbq : (StringBody.docView st.doc st.n)[StagedBodyQuote st k]? =
        some (0x22 : UInt8) := by
      have hlook := Zjson.ParserProof.Reference.docBytes_getElem? (s := stagedState st) (n := st.n)
        (j := StagedBodyQuote st k) (c := 0x22) hreal
        (by rw [show (stagedState st).doc = st.doc from rfl, hdoclen]; exact Nat.le_refl _)
        (by decide) hwf.2.2
      exact hlook.mpr hdocq
    rw [← hdocView]
    exact hbq
  have hoddA : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).oddRun = false := by
    have hunesc := guarded_unescaped hwf ⟨hklen, hinside, hdocq⟩
    unfold isUnescapedQuote at hunesc
    rw [Bool.and_eq_true_iff] at hunesc
    have h2 : (!(alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).oddRun) = true :=
      hunesc.2
    cases hx : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).oddRun with
    | false => rfl
    | true =>
        rw [hx] at h2
        simp at h2
  have hCStartDoc :
      (classCarryAt (docU8 st.doc st.n) ⟨false, false⟩ (StagedBodyQuote st k)).inside = false ∧
        (classCarryAt (docU8 st.doc st.n) ⟨false, false⟩ (StagedBodyQuote st k)).oddRun = false := by
    have hlenU : (docU8 st.doc st.n).length = st.n :=
      docU8_length_eq st.doc st.n (by rw [hdoclen]; exact Nat.le_refl _)
    have h1 : alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k) =
        classCarryAt (docU8 st.doc st.n) ⟨false, false⟩ (StagedBodyQuote st k) :=
      alignCarry_eq_alignList _ (by rw [hlenU]; omega)
    exact ⟨by rw [← h1]; exact hinside, by rw [← h1]; exact hoddA⟩
  have hlist : docU8 st.doc st.n = bs.data.toList := by
    rw [← hdocView]
    rfl
  have hCStart : CStart bs (StagedBodyQuote st k) := by
    have h1 : (classCarryAt bs.data.toList ⟨false, false⟩ (StagedBodyQuote st k)).inside =
        false := by
      rw [← hlist]; exact hCStartDoc.1
    have h2 : (classCarryAt bs.data.toList ⟨false, false⟩ (StagedBodyQuote st k)).oddRun =
        false := by
      rw [← hlist]; exact hCStartDoc.2
    exact ⟨h1, h2⟩
  have hqlen : StagedBodyQuote st k < bs.size := by
    have hsize : (StringBody.docView st.doc st.n).size = st.n :=
      Zjson.ParserProof.StringBody.docView_size (l := st.doc) (n := st.n) (by rw [hdoclen]; exact Nat.le_refl _)
    have hlen' : bs.size = st.n := by
      rw [← hdocView]
      exact hsize
    omega
  have hi_le_q : i ≤ StagedBodyQuote st k := by
    apply Classical.byContradiction
    intro h
    have hqlt : StagedBodyQuote st k < skipFrom bs 0 := by
      rw [hskip0]; exact Nat.lt_of_not_le h
    have hsp := skipFrom_space bs 0
    have hs := hsp.2 (StagedBodyQuote st k) 0x22 (Nat.zero_le _) hqlt hbsq
    exact absurd hs (by decide)
  have hq_lt_j : StagedBodyQuote st k < j := by
    apply Classical.byContradiction
    intro h
    have hjle : j ≤ StagedBodyQuote st k := Nat.le_of_not_lt h
    have hsp := skipFrom_space bs j
    have hs := hsp.2 (StagedBodyQuote st k) 0x22 hjle
      (by rw [hskipj]; exact hqlen) hbsq
    exact absurd hs (by decide)
  have hCStartRoot : CStart bs i := by
    rw [← hskip0]
    exact cstart_skipFrom bs
  obtain ⟨-, hloc⟩ := valueAt_align hv hCStartRoot
  obtain ⟨cs, close, hstr, -⟩ :=
    hloc (StagedBodyQuote st k) hi_le_q hq_lt_j hbsq hCStart
  exact ⟨close + 1, cs, hstr⟩

/-- The staged document's reference scan does not refuse the body of a strict
string literal. -/
theorem scanCharsEnd_staged_not_error_of_stringAt {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) {q j : Nat} {cs : List Nat}
    (hs : StringAt .strict bs q j cs) :
    ∀ e : ScanError, scanCharsEnd (docView st.doc st.n) (q + 1) 0 ≠ .error e := by
  intro e he
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]; exact (producedExecution bs).stageRun
  have hdocBytes : Agreement.docBytes (stagedState st) st.n = bs := by
    have h := docBytes_staged_eq hrun
    simpa [bytesOf_adapterOf] using h
  have hdocView : docView st.doc st.n = bs := by
    rw [show docView st.doc st.n = Agreement.docBytes (stagedState st) st.n from rfl]
    exact hdocBytes
  have hs' : StringAt .strict (docView st.doc st.n) q j cs := by
    simpa [hdocView] using hs
  obtain ⟨-, rest, hchars, hdrop⟩ := hs'
  have hscan : scanCharsFrom 0 ((docView st.doc st.n).drop (q + 1)) = .ok (cs, rest) :=
    scanCharsFrom_complete _ cs rest hchars 0
  have herr : scanCharsFrom 0 ((docView st.doc st.n).drop (q + 1)) = .error e :=
    scanCharsEnd_error.mp he
  rw [hscan] at herr
  cases herr

/-- On a produced staged state and a reference acceptance, every guarded opening
entry has the admitted raw body span at the stage-1 quote and close: the
delimiter scan finds the stage-1 close and the raw body scan accepts. -/
theorem rawBodySpan_of_refOk {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (href : ∃ rt : Tape, parseBytes Limits.default bs = .ok rt) :
    ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      Zjson.ParserProof.BodyOracle.RawBodySpan st.doc st.n
        (StagedBodyQuote st k) (StagedBodyClose st k) := by
  intro k hk hcarry hquote
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]; exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := by
    have hrun' := hrun
    cases hrun' with
    | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
        exact adapterPre_adapterOf (by
          simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)
  obtain ⟨j, cs, hs⟩ := stringAt_of_guarded_refOk hst href ⟨hk, hcarry, hquote⟩
  have hnoerr := scanCharsEnd_staged_not_error_of_stringAt hst hs
  have hdocBytes : Agreement.docBytes (stagedState st) st.n = bs := by
    have h := docBytes_staged_eq hrun
    simpa [bytesOf_adapterOf] using h
  have hdocView : StringBody.docView st.doc st.n = bs := by
    rw [show StringBody.docView st.doc st.n = Agreement.docBytes (stagedState st) st.n from rfl]
    exact hdocBytes
  rcases stagedBodySpanBranch hpre hrun k hk hcarry hquote with hraw | ⟨hclose, -⟩
  · refine ⟨hraw, ?_⟩
    apply (rawVerdict_accept_iff_scanCharsEnd hraw).mpr
    have hs' : StringAt .strict (StringBody.docView st.doc st.n) (StagedBodyQuote st k) j cs := by
      simpa [hdocView] using hs
    obtain ⟨-, rest, hchars, hdrop⟩ := hs'
    have hscan : scanCharsFrom 0
        ((StringBody.docView st.doc st.n).drop (StagedBodyQuote st k + 1)) = .ok (cs, rest) :=
      scanCharsFrom_complete _ cs rest hchars 0
    obtain ⟨stop, hsc, hdrop_stop⟩ := scanCharsEnd_ok_of_scanCharsFrom hscan
    have hrest_eq : rest = (StringBody.docView st.doc st.n).drop (StagedBodyClose st k + 1) :=
      rawVerdict_scanCharsFrom_span_stop hraw cs rest hscan
    have hdlen : (StringBody.docView st.doc st.n).length = st.n := by
      simpa [ByteString.length_eq_size] using
        StringBody.docView_size (l := st.doc) (n := st.n) hraw.2.2.2.1
    have h1le : stop.val ≤ (StringBody.docView st.doc st.n).length := by
      simpa [ByteString.length_eq_size] using stop.property
    have h2le : StagedBodyClose st k + 1 ≤ (StringBody.docView st.doc st.n).length := by
      have hcl : StagedBodyClose st k < st.n := hraw.2.2.1
      omega
    have hstop : stop.val = StagedBodyClose st k + 1 := by
      have h1 := hdrop_stop
      rw [hrest_eq] at h1
      have hlen := congrArg ByteString.length h1
      rw [ByteString.length_drop, ByteString.length_drop, hdlen] at hlen
      omega
    exact ⟨cs, stop, hsc, hstop⟩
  · obtain ⟨e, he⟩ := scanError_of_unterminated hpre hrun hk hcarry hquote hclose
    exact absurd he (hnoerr e)

/-- Given the per-entry raw body span, the produced staging's policy walk accepts. -/
theorem policyWalkComplete_of_rawBodySpan {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st)
    (_hany : st.anyHi = true)
    (hraw : ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      Zjson.ParserProof.BodyOracle.RawBodySpan st.doc st.n
        (StagedBodyQuote st k) (StagedBodyClose st k))
    (href : ∃ rt : Tape, parseBytes Limits.default bs = .ok rt) :
    (pinnedWalk st).res = .ok := by
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]; exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := by
    have hrun' := hrun
    cases hrun' with
    | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
        exact adapterPre_adapterOf (by
          simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)
  let i : EntryInput := { cfg := cfgCovered, base := stagedBase st }
  have hscored : ScoredPre (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) :=
    staged_scoredPre (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hcov : CoveredPre i (stagedState st) := scoredPre_covered hscored
  have hbody : Zjson.ParserProof.ReferenceFull.BodyOracle i (stagedState st) := by
    apply Zjson.ParserProof.BodyOracle.bodyOracle_of_rawBodySpan
    intro k hk hcarry hquote
    simpa [i, stagedBase, stagedState, StagedBodyQuote, StagedBodyClose] using hraw k hk hcarry hquote
  obtain ⟨rt, hrt⟩ := href
  have hdoc : Agreement.docBytes (stagedState st) i.base.n = bs := by
    have h := docBytes_staged_eq hrun
    simpa [i, stagedBase, bytesOf_adapterOf] using h
  have hwalkI : (walkFull i (stagedState st)).res = .ok := by
    apply walk_ok_of_parseBytes_ok hcov hbody
    rw [hdoc]
    exact hrt
  have hwalk : (stagedWalk st).res = .ok := by
    have heq : walkFull i (stagedState st) =
        walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st) (stagedState st) :=
      walkFull_cfg_irrel (stagedBase st) cfgCovered (armConfig (dispatchArm st.nxp st.anyHi)) (stagedState st)
    unfold stagedWalk
    rw [← heq]
    exact hwalkI
  have hnr : ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      ¬ StagedBodyStepRefuses st k := by
    intro k hk hcarry hquote hrefuse
    have hrb := hraw k hk hcarry hquote
    have hnc : (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar = false := by
      have hrv : rawVerdict st.doc (StagedBodyQuote st k) (StagedBodyClose st k) = none := hrb.2
      unfold rawVerdict at hrv
      unfold policyScan
      exact (twBodyScan_clean_of_rawVerdictFrom_none hrv).1
    rcases hrefuse with ⟨-, atv, sur, surIdx, hscan, -⟩
    rw [hscan] at hnc
    cases hnc
  have hacc : ModelAccepts st := ⟨hwalk, hnr⟩
  have hwf : StagedWellFormed st := stagedWellFormed_of_staged hpre hrun
  have hbranch : StagedBodySpanBranch st := stagedBodySpanBranch hpre hrun
  exact ModelAccepts_pinned_ok hwf hbranch hacc

/-- The policy walk completes: for produced staged states on the modeled arm, a
reference acceptance makes the pinned walk accept. -/
def PolicyWalkComplete : Prop :=
  ∀ (bs : ByteArray) (st : Staged),
    (producedExecution bs).staging = .staged st →
    st.anyHi = true → refOk bs → (pinnedWalk st).res = .ok

theorem policyWalkComplete : PolicyWalkComplete := by
  intro bs st hst hany href
  exact policyWalkComplete_of_rawBodySpan hst hany (rawBodySpan_of_refOk hst href) href

/-- The model accepts every produced staged payload whose arm is the modeled one
and whose input the reference parser accepts. -/
theorem producedPremises_polRefines {bs : ByteArray} {st : Staged}
    (hst : (producedExecution bs).staging = .staged st) (hany : st.anyHi = true)
    (href : ∃ rt : Tape, parseBytes Limits.default bs = .ok rt) : ModelAccepts st := by
  have hrun : StageRun (adapterOf bs) (.staged st) := by
    rw [← hst]; exact (producedExecution bs).stageRun
  have hpre : AdapterPre (adapterOf bs) := by
    have hrun' := hrun
    cases hrun' with
    | staged st' h1 h2 h3 h4 h5 h6 h7 hn hdoc hwin hep hxp hascii hany hcap hdepth =>
        exact adapterPre_adapterOf (by
          simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h1.1)
  have hwf : StagedWellFormed st := stagedWellFormed_of_staged hpre hrun
  have hpref : StagedPrefilterSound st :=
    producedExecution_prefilterSound bs (producedExecution_utf8 bs) st hst
  have hwalk : (pinnedWalk st).res = .ok :=
    policyWalkComplete_of_rawBodySpan hst hany (rawBodySpan_of_refOk hst href) href
  exact pinnedWalk_modelAccepts hwf hpref hwalk

#print axioms Zjson.ReleaseFast.Public.stringAt_of_guarded_refOk
#print axioms Zjson.ReleaseFast.Public.scanCharsEnd_staged_not_error_of_stringAt
#print axioms Zjson.ReleaseFast.Public.rawBodySpan_of_refOk
#print axioms Zjson.ReleaseFast.Public.policyWalkComplete_of_rawBodySpan
#print axioms Zjson.ReleaseFast.Public.PolicyWalkComplete
#print axioms Zjson.ReleaseFast.Public.policyWalkComplete
#print axioms Zjson.ReleaseFast.Public.producedPremises_polRefines

end Zjson.ReleaseFast.Public
