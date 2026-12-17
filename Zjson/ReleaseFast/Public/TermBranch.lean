/-
# The derived body branch and the reference scan's refusal

The public premise bundle carries no global no-unterminated-read premise. This
module derives the scan refusal from the staged entry array: at an opening quote
whose successor entry is the logical end, the reference scanner refuses the
string body. The derived branch keeps the landed `StagedBodySpanBranch` and adds
that refusal on its unterminated arm, so the body oracle and the reference/model
agreement lemmas no longer consume a global termination premise.
-/
import Zjson.ReleaseFast.Public.Entry
import Zjson.ReleaseFast.Public.WalkFacts
import Zjson.ReleaseFast.Body.ScanBranch
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Body.Oracle
import Zjson.ReleaseFast.Body.Basic
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ParserProof.StringBody.ScanBridge
import Zjson.ParserProof.StringBody.Domains
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.ReferenceFull.BodyBridge
import Zjson.ParserProof.Stage1.Lanes
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Stage1.Filter
import Zjson.ParserProof.Stage1.Successors
import Zjson.ParserProof.Stage1.QuoteOpen
import Zjson.ParserProof.ModelFull.Strings
import LeanLLVM.JSON.Scan

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open Classical
open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Policy

/-! ## Vocabulary -/

/-- The reference scan's refusal at one read opening whose successor is the
logical end. -/
def StagedBodyScanAt (st : Staged) (k : Nat) : Prop :=
  ∃ e : ScanError,
    scanCharsEnd (StringBody.docView st.doc st.n)
      (StagedBodyQuote st k + 1) 0 = .error e

/-- The derived branch, strengthened on its unterminated arm with the reference
scan's refusal.  Its first conjunct is the landed `StagedBodySpanBranch`. -/
def StagedBodySpanScan (st : Staged) : Prop :=
  StagedBodySpanBranch st ∧
    ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      StagedBodyClose st k = st.n →
      StagedBodyScanAt st k

/-! ## Shared arithmetic and list helpers -/

/-- A lookup in a take/drop view below its length is the document lookup at the
same absolute position. -/
private theorem getD_take_drop {doc : List Nat} {a b j : Nat}
    (hj : j < ((doc.drop a).take b).length) :
    ((doc.drop a).take b).getD j 0 = doc.getD (a + j) 0 := by
  have hkb : j < b := by
    have := hj
    rw [List.length_take] at this
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hkb,
    List.getElem?_drop, List.getD_eq_getElem?_getD]

/-- A lookup two positions into a list is the tail's lookup. -/
private theorem getD_cons_cons_add_two (a b : Nat) (l : List Nat) (t : Nat) :
    (a :: b :: l).getD (t + 2) 0 = l.getD t 0 := by
  rw [show t + 2 = (t + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

/-- A lookup past an appended prefix is the tail's lookup at the shifted index. -/
private theorem getD_append_add (w t : List Nat) (k : Nat) :
    (w ++ t).getD (w.length + k) 0 = t.getD k 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [List.cons_append, List.length_cons]
      rw [show w.length + 1 + k = (w.length + k) + 1 by omega, List.getD_cons_succ]
      exact ih

/-- The byte bound transfers from an appended word to its tail. -/
private theorem hbytes_tail {w t : List Nat}
    (h : ∀ j, j < (w ++ t).length → (w ++ t).getD j 0 < 256) :
    ∀ j, j < t.length → t.getD j 0 < 256 := by
  intro j hj
  have hall := h (w.length + j) (by rw [List.length_append]; omega)
  rwa [getD_append_add] at hall

/-- The scan stops at a delimiter head. -/
private theorem spanFrom_quote_tail (tail : List Nat) (base : Nat) :
    spanFrom (0x22 :: tail) base = some base := by
  cases tail <;> simp [spanFrom]

/-- A lone escape byte has no following byte to skip. -/
private theorem spanFrom_escape_nil (base : Nat) : spanFrom [0x5C] base = none := by
  rw [spanFrom.eq_2]
  simp

/-- An escape byte skips the following byte. -/
private theorem spanFrom_esc_skip (e : Nat) (t : List Nat) (base : Nat) :
    spanFrom (0x5C :: e :: t) base = spanFrom t (base + 2) := by
  rw [spanFrom.eq_3]
  simp

/-- Any other byte advances one. -/
private theorem spanFrom_ordinary (b : Nat) (t : List Nat) (base : Nat)
    (h1 : b ≠ 0x22) (h2 : b ≠ 0x5C) :
    spanFrom (b :: t) base = spanFrom t (base + 1) := by
  cases t with
  | nil => rw [spanFrom.eq_2]; simp [h1, h2]
  | cons a t1 => rw [spanFrom.eq_3]; simp [h1, h2]

/-- A two-byte ordinary prefix advances two. -/
private theorem append_skip2 {a b : Nat} (ha : a ≠ 0x22) (ha' : a ≠ 0x5C)
    (hb : b ≠ 0x22) (hb' : b ≠ 0x5C) (t : List Nat) (base : Nat) :
    spanFrom (a :: b :: t) base = spanFrom t (base + 2) := by
  rw [spanFrom_ordinary a (b :: t) base ha ha']
  rw [spanFrom_ordinary b t (base + 1) hb hb']

/-- A three-byte ordinary prefix advances three. -/
private theorem append_skip3 {a b c : Nat} (ha : a ≠ 0x22) (ha' : a ≠ 0x5C)
    (hb : b ≠ 0x22) (hb' : b ≠ 0x5C) (hc : c ≠ 0x22) (hc' : c ≠ 0x5C)
    (t : List Nat) (base : Nat) :
    spanFrom (a :: b :: c :: t) base = spanFrom t (base + 3) := by
  rw [spanFrom_ordinary a (b :: c :: t) base ha ha']
  rw [spanFrom_ordinary b (c :: t) (base + 1) hb hb']
  rw [spanFrom_ordinary c t ((base + 1) + 1) hc hc']

/-- A four-byte ordinary prefix advances four. -/
private theorem append_skip4 {a b c d : Nat} (ha : a ≠ 0x22) (ha' : a ≠ 0x5C)
    (hb : b ≠ 0x22) (hb' : b ≠ 0x5C) (hc : c ≠ 0x22) (hc' : c ≠ 0x5C)
    (hd : d ≠ 0x22) (hd' : d ≠ 0x5C) (t : List Nat) (base : Nat) :
    spanFrom (a :: b :: c :: d :: t) base = spanFrom t (base + 4) := by
  rw [spanFrom_ordinary a (b :: c :: d :: t) base ha ha']
  rw [spanFrom_ordinary b (c :: d :: t) (base + 1) hb hb']
  rw [spanFrom_ordinary c (d :: t) ((base + 1) + 1) hc hc']
  rw [spanFrom_ordinary d t (((base + 1) + 1) + 1) hd hd']

/-- Bytes at or above `0x80` are neither the delimiter nor the backslash. -/
private theorem noQuoteBackslash_of_ge {w : List Nat}
    (h : ∀ j, j < w.length → 0x80 ≤ w.getD j 0) :
    ∀ j, j < w.length → w.getD j 0 ≠ 0x22 ∧ w.getD j 0 ≠ 0x5C := by
  intro j hj
  have hge := h j hj
  exact ⟨by omega, by omega⟩

/-- The two-byte prefix's bytes are all at or above `0x80`. -/
private theorem prefix_ge2 {a b : Nat} (ha : 0x80 ≤ a) (hb : 0x80 ≤ b) :
    ∀ j, j < ([a, b] : List Nat).length → 0x80 ≤ ([a, b] : List Nat).getD j 0 := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; simpa [List.getD_cons_zero] using ha
  · by_cases h1 : j = 1
    · subst h1
      simpa [List.getD_cons_succ, List.getD_cons_zero] using hb
    · exfalso
      simp only [List.length_cons, List.length_nil] at hj
      omega

/-- The three-byte prefix's bytes are all at or above `0x80`. -/
private theorem prefix_ge3 {a b c : Nat} (ha : 0x80 ≤ a) (hb : 0x80 ≤ b)
    (hc : 0x80 ≤ c) :
    ∀ j, j < ([a, b, c] : List Nat).length → 0x80 ≤ ([a, b, c] : List Nat).getD j 0 := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; simpa [List.getD_cons_zero] using ha
  · by_cases h1 : j = 1
    · subst h1
      simpa [List.getD_cons_succ, List.getD_cons_zero] using hb
    · by_cases h2 : j = 2
      · subst h2
        simpa [List.getD_cons_succ, List.getD_cons_zero] using hc
      · exfalso
        simp only [List.length_cons, List.length_nil] at hj
        omega

/-- The four-byte prefix's bytes are all at or above `0x80`. -/
private theorem prefix_ge4 {a b c d : Nat} (ha : 0x80 ≤ a) (hb : 0x80 ≤ b)
    (hc : 0x80 ≤ c) (hd : 0x80 ≤ d) :
    ∀ j, j < ([a, b, c, d] : List Nat).length →
      0x80 ≤ ([a, b, c, d] : List Nat).getD j 0 := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; simpa [List.getD_cons_zero] using ha
  · by_cases h1 : j = 1
    · subst h1
      simpa [List.getD_cons_succ, List.getD_cons_zero] using hb
    · by_cases h2 : j = 2
      · subst h2
        simpa [List.getD_cons_succ, List.getD_cons_zero] using hc
      · by_cases h3 : j = 3
        · subst h3
          simpa [List.getD_cons_succ, List.getD_cons_zero] using hd
        · exfalso
          simp only [List.length_cons, List.length_nil] at hj
          omega

/-- The hex digit byte `0x22` has no `HexVal`. -/
private theorem hexVal_22_none : HexVal (0x22 : UInt8) = none := by decide

/-- The hex digit byte `0x5C` has no `HexVal`. -/
private theorem hexVal_5C_none : HexVal (0x5C : UInt8) = none := by decide

/-- A coverd natural's byte image is not the delimiter or the backslash when the
image itself is not. -/
private theorem nat_ne_quote_of_ofNat_ne {x : Nat} {u : UInt8}
    (hu : u ≠ 0x22) (hx : UInt8.ofNat x = u) : x ≠ 0x22 := by
  intro h
  apply hu
  rw [← hx, h]
  decide

/-- A coverd natural's byte image is not the backslash when the image itself is
not. -/
private theorem nat_ne_backslash_of_ofNat_ne {x : Nat} {u : UInt8}
    (hu : u ≠ 0x5C) (hx : UInt8.ofNat x = u) : x ≠ 0x5C := by
  intro h
  apply hu
  rw [← hx, h]
  decide

/-- A byte lower bound transfers to a covered natural whose image is that byte. -/
private theorem byte_ge_lead {n : Nat} {c u : UInt8} (hn : n < 256)
    (h : UInt8.ofNat n = u) (hu : c ≤ u) : c.toNat ≤ n := by
  have h1 := UInt8.le_iff_toNat_le.mp hu
  rw [← h, StringBody.ofNat_toNat hn] at h1
  exact h1

/-- A four-digit hex word's bytes are neither the delimiter nor the backslash. -/
private theorem hex4_ne {a b c d : UInt8} {n : Nat}
    (h : Hex4 a b c d = some n) :
    (a ≠ 0x22 ∧ a ≠ 0x5C) ∧ (b ≠ 0x22 ∧ b ≠ 0x5C) ∧
      (c ≠ 0x22 ∧ c ≠ 0x5C) ∧ (d ≠ 0x22 ∧ d ≠ 0x5C) := by
  unfold Hex4 at h
  split at h
  · rename_i x y z w hx hy hz hw
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro he; rw [he, hexVal_22_none] at hx; cases hx
    · intro he; rw [he, hexVal_5C_none] at hx; cases hx
    · intro he; rw [he, hexVal_22_none] at hy; cases hy
    · intro he; rw [he, hexVal_5C_none] at hy; cases hy
    · intro he; rw [he, hexVal_22_none] at hz; cases hz
    · intro he; rw [he, hexVal_5C_none] at hz; cases hz
    · intro he; rw [he, hexVal_22_none] at hw; cases hw
    · intro he; rw [he, hexVal_5C_none] at hw; cases hw
  · simp at h

/-- A byte view whose head is a cons splits the source list there. -/
private theorem bytesOf_eq_cons {body : List Nat} {b : UInt8} {t : Bytes}
    (h : bytesOf body = b +: t) :
    ∃ (b0 : Nat) (body' : List Nat),
      body = b0 :: body' ∧ UInt8.ofNat b0 = b ∧ bytesOf body' = t := by
  cases body with
  | nil =>
      rw [StringBody.bytesOf_nil] at h
      exact absurd h.symm (ByteString.cons_ne_empty b t)
  | cons b0 body' =>
      rw [bytesOf_cons, ByteString.cons_inj] at h
      exact ⟨b0, body', rfl, h.1, h.2⟩

/-! ## The delimiter scan leaves an even run -/

theorem spanFrom_oddRun_false {bs : List UInt8} {l : List Nat} {base c : Nat}
    (hbase : (alignCarry bs base).oddRun = false)
    (hbound : base + l.length ≤ bs.length)
    (halign : ∀ j, j < l.length →
      l.getD j 0 = (alignByte bs (base + j)).toNat)
    (hspan : spanFrom l base = some c) :
    (alignCarry bs c).oddRun = false := by
  have key : ∀ n, ∀ (l : List Nat), l.length = n →
      ∀ (base c : Nat),
        (alignCarry bs base).oddRun = false →
        base + l.length ≤ bs.length →
        (∀ j, j < l.length →
          l.getD j 0 = (alignByte bs (base + j)).toNat) →
        spanFrom l base = some c → (alignCarry bs c).oddRun = false := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro l hlen base c hbase hbound halign hspan
        cases l with
        | nil =>
            rw [spanFrom.eq_1] at hspan
            cases hspan
        | cons b rest =>
            by_cases hb22 : b = 0x22
            · rw [hb22, spanFrom_quote_tail] at hspan
              have hc : c = base := (Option.some.inj hspan).symm
              rw [hc]
              exact hbase
            · by_cases hb5C : b = 0x5C
              · subst hb5C
                cases rest with
                | nil =>
                    rw [spanFrom_escape_nil] at hspan
                    cases hspan
                | cons e rest1 =>
                    rw [spanFrom_esc_skip e rest1 base] at hspan
                    have hb1 : base + 1 < bs.length := by
                      simp only [List.length_cons] at hbound
                      omega
                    have hval : (alignByte bs base).toNat = 0x5C := by
                      have h := halign 0 (by simp)
                      rw [List.getD_cons_zero] at h
                      exact h.symm
                    have hbeq : alignByte bs base = 0x5C := by
                      rw [← UInt8.toNat_inj, hval]
                      exact (show (0x5C : UInt8).toNat = 0x5C from by decide).symm
                    have hbs5C : IsBackslashB (alignByte bs base) = true := by
                      rw [IsBackslashB, decide_eq_true_iff]
                      exact hbeq
                    have hodd2 : (alignCarry bs (base + 2)).oddRun = false :=
                      oddRun_add_two_false_of_backslash (bs := bs) (r := base)
                        hb1 hbase hbs5C
                    have hlen' : base + 2 + rest1.length ≤ bs.length := by
                      simp only [List.length_cons] at hbound
                      omega
                    have halign' : ∀ j, j < rest1.length →
                        rest1.getD j 0 = (alignByte bs (base + 2 + j)).toNat := by
                      intro j hj
                      have h := halign (j + 2) (by simp only [List.length_cons]; omega)
                      rw [getD_cons_cons_add_two] at h
                      rw [h]
                      rw [show base + (j + 2) = base + 2 + j by omega]
                    have hlt : rest1.length < n := by
                      simp only [List.length_cons] at hlen
                      omega
                    exact ih rest1.length hlt rest1 rfl (base + 2) c
                      hodd2 hlen' halign' hspan
              · rw [spanFrom_ordinary b rest base hb22 hb5C] at hspan
                have hb1 : base < bs.length := by
                  simp only [List.length_cons] at hbound
                  omega
                have hval : (alignByte bs base).toNat = b := by
                  have h := halign 0 (by simp)
                  rw [List.getD_cons_zero] at h
                  exact h.symm
                have hbneq : alignByte bs base ≠ 0x5C := by
                  intro hbeq
                  apply hb5C
                  have ht : (alignByte bs base).toNat = (0x5C : UInt8).toNat := by
                    rw [hbeq]
                  rw [← hval, ht]
                  decide
                have hbsnb : IsBackslashB (alignByte bs base) = false := by
                  rw [IsBackslashB, decide_eq_false_iff_not]
                  exact hbneq
                have hodd1 : (alignCarry bs (base + 1)).oddRun = false :=
                  oddRun_succ_false_of_not_backslash (bs := bs) (r := base) hb1 hbsnb
                have hlen' : base + 1 + rest.length ≤ bs.length := by
                  simp only [List.length_cons] at hbound
                  omega
                have halign' : ∀ j, j < rest.length →
                    rest.getD j 0 = (alignByte bs (base + 1 + j)).toNat := by
                  intro j hj
                  have h := halign (j + 1) (by simp only [List.length_cons]; omega)
                  rw [List.getD_cons_succ] at h
                  rw [h]
                  rw [show base + (j + 1) = base + 1 + j by omega]
                have hlt : rest.length < n := by
                  simp only [List.length_cons] at hlen
                  omega
                exact ih rest.length hlt rest rfl (base + 1) c
                  hodd1 hlen' halign' hspan
  exact key l.length l rfl base c hbase hbound halign hspan

/-! ## A quote byte clears the run parity -/

theorem oddRun_succ_false_of_quote {bs : List UInt8} {r : Nat}
    (hr : r < bs.length) (hq : IsQuoteB (alignByte bs r) = true) :
    (alignCarry bs (r + 1)).oddRun = false := by
  rw [alignCarry_succ bs hr]
  simp [Refinement.JsonScanSpec.classStep, isBackslashB_false_of_quote hq]

/-! ## A delimiter-scan result is an entry -/

theorem docEntry_of_spanAt {doc : List Nat} {n quote c : Nat}
    (hn : n ≤ doc.length)
    (hbytes : ∀ j, j < n → doc.getD j 0 < 256)
    (hquote : doc.getD quote 0 = 0x22)
    (hspan : spanAt doc n quote = some c) :
    docEntry (docU8 doc n) c = true := by
  obtain ⟨hqc, hcn, hcbyte⟩ := spanAt_spec hspan
  have hq256 : doc.getD quote 0 < 256 := hbytes quote (by omega)
  have hc256 : doc.getD c 0 < 256 := hbytes c (by omega)
  have hqB : IsQuoteB (alignByte (docU8 doc n) quote) = true :=
    (isQuoteB_alignByte_of_doc hn (by omega) hq256).mpr hquote
  have hstart : (alignCarry (docU8 doc n) (quote + 1)).oddRun = false :=
    oddRun_succ_false_of_quote (bs := docU8 doc n) (r := quote)
      (by rw [docU8_length_eq doc n hn]; omega) hqB
  have hmin : ((doc.drop (quote + 1)).take (n - (quote + 1))).length ≤
      n - (quote + 1) := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  have hbound : (quote + 1) +
        ((doc.drop (quote + 1)).take (n - (quote + 1))).length ≤
      (docU8 doc n).length := by
    rw [docU8_length_eq doc n hn]
    omega
  have halign : ∀ j, j < ((doc.drop (quote + 1)).take (n - (quote + 1))).length →
      ((doc.drop (quote + 1)).take (n - (quote + 1))).getD j 0 =
        (alignByte (docU8 doc n) (quote + 1 + j)).toNat := by
    intro j hj
    have hlt : quote + 1 + j < n := by omega
    rw [getD_take_drop hj]
    rw [alignByte_docU8 hn hlt, StringBody.ofNat_toNat (hbytes (quote + 1 + j) hlt)]
  have hspan' : spanFrom ((doc.drop (quote + 1)).take (n - (quote + 1)))
      (quote + 1) = some c := by
    simpa [spanAt] using hspan
  have hodd : (alignCarry (docU8 doc n) c).oddRun = false :=
    spanFrom_oddRun_false (bs := docU8 doc n)
      (l := (doc.drop (quote + 1)).take (n - (quote + 1)))
      (base := quote + 1) (c := c) hstart hbound halign hspan'
  have hcB : IsQuoteB (alignByte (docU8 doc n) c) = true :=
    (isQuoteB_alignByte_of_doc hn (by omega) hc256).mpr hcbyte
  simp [docEntry, Refinement.JsonScanSpec.isUnescapedQuote, hcB, hodd]

/-! ## Scanner success gives a delimiter position -/

/-- **The induction.**  A strict character reading of a body's bytes consumes a
prefix that the delimiter scan walks to its length, after which the reading's
recursive premise applies; the delimiter the reading stops at is therefore a
body position the scan reaches. -/
private theorem strChars_spanFrom_aux :
    ∀ {b : Bytes} {cs : List Nat} {rest : Bytes}, StrChars .strict b cs rest →
      ∀ (body : List Nat) (base : Nat),
        (∀ j, j < body.length → body.getD j 0 < 256) →
        bytesOf body = b →
        ∃ k, k < body.length ∧ body.getD k 0 = 0x22 ∧
          spanFrom body base = some (base + k) := by
  intro b cs rest h
  induction h with
  | nil =>
      intro body base hbytes hb
      cases body with
      | nil =>
          rw [StringBody.bytesOf_nil] at hb
          exact absurd hb.symm (ByteString.cons_ne_empty 0x22 _)
      | cons b0 t =>
          rw [bytesOf_cons, ByteString.cons_inj] at hb
          have hb0mem : b0 < 256 := hbytes 0 (by simp)
          have hb0val : b0 = 0x22 := by
            have h := hb.1
            have h' : b0 = (0x22 : UInt8).toNat :=
              (StringBody.ofNat_eq_toNat hb0mem).mp h
            rw [h']
            decide
          refine ⟨0, by simp only [List.length_cons]; omega, ?_, ?_⟩
          · rw [hb0val, List.getD_cons_zero]
          · rw [hb0val, spanFrom_quote_tail]
            rfl
  | cons hc hr ih =>
      intro body base hbytes hb
      cases hc with
      | unescaped hch hctrl hq hb5C hm =>
          cases hch with
          | one hlt =>
              obtain ⟨b0, body', rfl, hb0, hbt⟩ := bytesOf_eq_cons hb
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb0q : b0 ≠ 0x22 := by
                intro h22
                apply hq
                rw [← hb0, h22]
                exact StringBody.ofNat_toNat (by decide : 0x22 < 256)
              have hb0b : b0 ≠ 0x5C := by
                intro h5C
                apply hb5C
                rw [← hb0, h5C]
                exact StringBody.ofNat_toNat (by decide : 0x5C < 256)
              have hstep : spanFrom (b0 :: body') base = spanFrom body' (base + 1) :=
                spanFrom_ordinary b0 body' base hb0q hb0b
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 1) (by
                intro j hj
                have h := hbytes (j + 1) (by simp only [List.length_cons]; omega)
                simpa [List.getD_cons_succ] using h) hbt
              refine ⟨([b0] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: body') = ([b0] ++ body') from rfl, getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | two hu0 hu0' hu1 hu1' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body', rfl, hb1, hbt⟩ := bytesOf_eq_cons hbt1
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb0ge : 0x80 ≤ b0 := by
                have hle : 0xC2 ≤ b0 := by simpa using byte_ge_lead hb0mem hb0 hu0
                omega
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x80 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge2 hb0ge hb1ge)
              have hstep : spanFrom (b0 :: b1 :: body') base = spanFrom body' (base + 2) :=
                append_skip2 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 2) (by
                intro j hj
                have h := hbytes (j + 2) (by simp only [List.length_cons]; omega)
                simpa [getD_cons_cons_add_two] using h) hbt
              refine ⟨([b0, b1] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: body') = ([b0, b1] ++ body') from rfl, getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | three₀ hu1 hu1' hu2 hu2' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body', rfl, hb2, hbt⟩ := bytesOf_eq_cons hbt2
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb0val : b0 = 0xE0 := by
                have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
                rw [h]
                decide
              have hb0ge : 0x80 ≤ b0 := by rw [hb0val]; decide
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0xA0 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge3 hb0ge hb1ge hb2ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: body') base =
                  spanFrom body' (base + 3) :=
                append_skip3 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 3)
                (hbytes_tail (w := [b0, b1, b2]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: body') = ([b0, b1, b2] ++ body') from rfl,
                  getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | three₁ hu0 hu0' hu1 hu1' hu2 hu2' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body', rfl, hb2, hbt⟩ := bytesOf_eq_cons hbt2
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb0ge : 0x80 ≤ b0 := by
                have hle : 0xE1 ≤ b0 := by simpa using byte_ge_lead hb0mem hb0 hu0
                omega
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x80 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge3 hb0ge hb1ge hb2ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: body') base =
                  spanFrom body' (base + 3) :=
                append_skip3 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 3)
                (hbytes_tail (w := [b0, b1, b2]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: body') = ([b0, b1, b2] ++ body') from rfl,
                  getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | three₂ hu1 hu1' hu2 hu2' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body', rfl, hb2, hbt⟩ := bytesOf_eq_cons hbt2
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb0val : b0 = 0xED := by
                have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
                rw [h]
                decide
              have hb0ge : 0x80 ≤ b0 := by rw [hb0val]; decide
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x80 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge3 hb0ge hb1ge hb2ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: body') base =
                  spanFrom body' (base + 3) :=
                append_skip3 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 3)
                (hbytes_tail (w := [b0, b1, b2]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: body') = ([b0, b1, b2] ++ body') from rfl,
                  getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | three₃ hu0 hu0' hu1 hu1' hu2 hu2' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body', rfl, hb2, hbt⟩ := bytesOf_eq_cons hbt2
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb0ge : 0x80 ≤ b0 := by
                have hle : 0xEE ≤ b0 := by simpa using byte_ge_lead hb0mem hb0 hu0
                omega
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x80 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge3 hb0ge hb1ge hb2ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: body') base =
                  spanFrom body' (base + 3) :=
                append_skip3 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 3)
                (hbytes_tail (w := [b0, b1, b2]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: body') = ([b0, b1, b2] ++ body') from rfl,
                  getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | four₀ hu1 hu1' hu2 hu2' hu3 hu3' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body3, rfl, hb2, hbt3⟩ := bytesOf_eq_cons hbt2
              obtain ⟨b3, body', rfl, hb3, hbt⟩ := bytesOf_eq_cons hbt3
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb3mem : b3 < 256 := hbytes 3 (by simp)
              have hb0val : b0 = 0xF0 := by
                have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
                rw [h]
                decide
              have hb0ge : 0x80 ≤ b0 := by rw [hb0val]; decide
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x90 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hb3ge : 0x80 ≤ b3 := by
                have hle : 0x80 ≤ b3 := by simpa using byte_ge_lead hb3mem hb3 hu3
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge4 hb0ge hb1ge hb2ge hb3ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: b3 :: body') base =
                  spanFrom body' (base + 4) :=
                append_skip4 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2
                  (hprops 3 (by simp)).1 (hprops 3 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 4)
                (hbytes_tail (w := [b0, b1, b2, b3]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2, b3] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: b3 :: body') = ([b0, b1, b2, b3] ++ body')
                    from rfl, getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | four₁ hu0 hu0' hu1 hu1' hu2 hu2' hu3 hu3' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body3, rfl, hb2, hbt3⟩ := bytesOf_eq_cons hbt2
              obtain ⟨b3, body', rfl, hb3, hbt⟩ := bytesOf_eq_cons hbt3
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb3mem : b3 < 256 := hbytes 3 (by simp)
              have hb0ge : 0x80 ≤ b0 := by
                have hle : 0xF1 ≤ b0 := by simpa using byte_ge_lead hb0mem hb0 hu0
                omega
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x80 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hb3ge : 0x80 ≤ b3 := by
                have hle : 0x80 ≤ b3 := by simpa using byte_ge_lead hb3mem hb3 hu3
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge4 hb0ge hb1ge hb2ge hb3ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: b3 :: body') base =
                  spanFrom body' (base + 4) :=
                append_skip4 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2
                  (hprops 3 (by simp)).1 (hprops 3 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 4)
                (hbytes_tail (w := [b0, b1, b2, b3]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2, b3] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: b3 :: body') = ([b0, b1, b2, b3] ++ body')
                    from rfl, getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
          | four₂ hu1 hu1' hu2 hu2' hu3 hu3' =>
              obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
              obtain ⟨b1, body2, rfl, hb1, hbt2⟩ := bytesOf_eq_cons hbt1
              obtain ⟨b2, body3, rfl, hb2, hbt3⟩ := bytesOf_eq_cons hbt2
              obtain ⟨b3, body', rfl, hb3, hbt⟩ := bytesOf_eq_cons hbt3
              have hb0mem : b0 < 256 := hbytes 0 (by simp)
              have hb1mem : b1 < 256 := hbytes 1 (by simp)
              have hb2mem : b2 < 256 := hbytes 2 (by simp)
              have hb3mem : b3 < 256 := hbytes 3 (by simp)
              have hb0val : b0 = 0xF4 := by
                have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
                rw [h]
                decide
              have hb0ge : 0x80 ≤ b0 := by rw [hb0val]; decide
              have hb1ge : 0x80 ≤ b1 := by
                have hle : 0x80 ≤ b1 := by simpa using byte_ge_lead hb1mem hb1 hu1
                omega
              have hb2ge : 0x80 ≤ b2 := by
                have hle : 0x80 ≤ b2 := by simpa using byte_ge_lead hb2mem hb2 hu2
                omega
              have hb3ge : 0x80 ≤ b3 := by
                have hle : 0x80 ≤ b3 := by simpa using byte_ge_lead hb3mem hb3 hu3
                omega
              have hprops := noQuoteBackslash_of_ge (prefix_ge4 hb0ge hb1ge hb2ge hb3ge)
              have hstep : spanFrom (b0 :: b1 :: b2 :: b3 :: body') base =
                  spanFrom body' (base + 4) :=
                append_skip4 (hprops 0 (by simp)).1 (hprops 0 (by simp)).2
                  (hprops 1 (by simp)).1 (hprops 1 (by simp)).2
                  (hprops 2 (by simp)).1 (hprops 2 (by simp)).2
                  (hprops 3 (by simp)).1 (hprops 3 (by simp)).2 body' base
              obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 4)
                (hbytes_tail (w := [b0, b1, b2, b3]) (t := body') hbytes) hbt
              refine ⟨([b0, b1, b2, b3] : List Nat).length + k, by
                simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
              · rw [show (b0 :: b1 :: b2 :: b3 :: body') = ([b0, b1, b2, b3] ++ body')
                    from rfl, getD_append_add]
                exact hkq
              · rw [hstep, hkspan]
                congr 1
                simp only [List.length_cons, List.length_nil]
                omega
      | short he =>
          obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
          obtain ⟨e0, body', rfl, he0, hbt⟩ := bytesOf_eq_cons hbt1
          have hb0mem : b0 < 256 := hbytes 0 (by simp)
          have hb0val : b0 = 0x5C := by
            have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
            rw [h]
            decide
          have hstep : spanFrom (b0 :: e0 :: body') base = spanFrom body' (base + 2) := by
            rw [hb0val]
            exact spanFrom_esc_skip e0 body' base
          obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 2) (by
            intro j hj
            have h := hbytes (j + 2) (by simp only [List.length_cons]; omega)
            simpa [getD_cons_cons_add_two] using h) hbt
          refine ⟨([b0, e0] : List Nat).length + k, by
            simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
          · rw [show (b0 :: e0 :: body') = ([b0, e0] ++ body') from rfl, getD_append_add]
            exact hkq
          · rw [hstep, hkspan]
            congr 1
            simp only [List.length_cons, List.length_nil]
            omega
      | escU hx hs hm =>
          obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
          obtain ⟨e0, body2, rfl, he0, hbt2⟩ := bytesOf_eq_cons hbt1
          obtain ⟨c0, body3, rfl, hc0, hbt3⟩ := bytesOf_eq_cons hbt2
          obtain ⟨c1, body4, rfl, hc1, hbt4⟩ := bytesOf_eq_cons hbt3
          obtain ⟨c2, body5, rfl, hc2, hbt5⟩ := bytesOf_eq_cons hbt4
          obtain ⟨c3, body', rfl, hc3, hbt⟩ := bytesOf_eq_cons hbt5
          have hb0mem : b0 < 256 := hbytes 0 (by simp)
          have hb0val : b0 = 0x5C := by
            have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
            rw [h]
            decide
          have hne := hex4_ne hx
          have hc0q : c0 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hne.1.1 hc0
          have hc0b : c0 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hne.1.2 hc0
          have hc1q : c1 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hne.2.1.1 hc1
          have hc1b : c1 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hne.2.1.2 hc1
          have hc2q : c2 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hne.2.2.1.1 hc2
          have hc2b : c2 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hne.2.2.1.2 hc2
          have hc3q : c3 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hne.2.2.2.1 hc3
          have hc3b : c3 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hne.2.2.2.2 hc3
          have hstep1 : spanFrom (b0 :: e0 :: c0 :: c1 :: c2 :: c3 :: body') base =
              spanFrom (c0 :: c1 :: c2 :: c3 :: body') (base + 2) := by
            rw [hb0val]
            exact spanFrom_esc_skip e0 (c0 :: c1 :: c2 :: c3 :: body') base
          have hstep2 : spanFrom (c0 :: c1 :: c2 :: c3 :: body') (base + 2) =
              spanFrom body' (base + 6) := by
            have h := append_skip4 hc0q hc0b hc1q hc1b hc2q hc2b hc3q hc3b body' (base + 2)
            rw [h]
          obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 6)
            (hbytes_tail (w := [b0, e0, c0, c1, c2, c3]) (t := body') hbytes) hbt
          refine ⟨([b0, e0, c0, c1, c2, c3] : List Nat).length + k, by
            simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
          · rw [show (b0 :: e0 :: c0 :: c1 :: c2 :: c3 :: body') =
                ([b0, e0, c0, c1, c2, c3] ++ body') from rfl, getD_append_add]
            exact hkq
          · rw [hstep1, hstep2, hkspan]
            congr 1
            simp only [List.length_cons, List.length_nil]
            omega
      | escPair hhi hlo hh hl hcl hm =>
          obtain ⟨b0, body1, rfl, hb0, hbt1⟩ := bytesOf_eq_cons hb
          obtain ⟨e0, body2, rfl, he0, hbt2⟩ := bytesOf_eq_cons hbt1
          obtain ⟨f0, body3, rfl, hf0, hbt3⟩ := bytesOf_eq_cons hbt2
          obtain ⟨f1, body4, rfl, hf1, hbt4⟩ := bytesOf_eq_cons hbt3
          obtain ⟨f2, body5, rfl, hf2, hbt5⟩ := bytesOf_eq_cons hbt4
          obtain ⟨f3, body6, rfl, hf3, hbt6⟩ := bytesOf_eq_cons hbt5
          obtain ⟨g0, body7, rfl, hg0, hbt7⟩ := bytesOf_eq_cons hbt6
          obtain ⟨g1, body8, rfl, hg1, hbt8⟩ := bytesOf_eq_cons hbt7
          obtain ⟨m0, body9, rfl, hm0, hbt9⟩ := bytesOf_eq_cons hbt8
          obtain ⟨m1, body10, rfl, hm1, hbt10⟩ := bytesOf_eq_cons hbt9
          obtain ⟨m2, body11, rfl, hm2, hbt11⟩ := bytesOf_eq_cons hbt10
          obtain ⟨m3, body', rfl, hm3, hbt⟩ := bytesOf_eq_cons hbt11
          have hb0mem : b0 < 256 := hbytes 0 (by simp)
          have hg0mem : g0 < 256 := hbytes 6 (by simp)
          have hb0val : b0 = 0x5C := by
            have h := (StringBody.ofNat_eq_toNat hb0mem).mp hb0
            rw [h]
            decide
          have hg0val : g0 = 0x5C := by
            have h := (StringBody.ofNat_eq_toNat hg0mem).mp hg0
            rw [h]
            decide
          have hnef := hex4_ne hhi
          have hnem := hex4_ne hlo
          have hf0q : f0 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnef.1.1 hf0
          have hf0b : f0 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnef.1.2 hf0
          have hf1q : f1 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnef.2.1.1 hf1
          have hf1b : f1 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnef.2.1.2 hf1
          have hf2q : f2 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnef.2.2.1.1 hf2
          have hf2b : f2 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnef.2.2.1.2 hf2
          have hf3q : f3 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnef.2.2.2.1 hf3
          have hf3b : f3 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnef.2.2.2.2 hf3
          have hm0q : m0 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnem.1.1 hm0
          have hm0b : m0 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnem.1.2 hm0
          have hm1q : m1 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnem.2.1.1 hm1
          have hm1b : m1 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnem.2.1.2 hm1
          have hm2q : m2 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnem.2.2.1.1 hm2
          have hm2b : m2 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnem.2.2.1.2 hm2
          have hm3q : m3 ≠ 0x22 := nat_ne_quote_of_ofNat_ne hnem.2.2.2.1 hm3
          have hm3b : m3 ≠ 0x5C := nat_ne_backslash_of_ofNat_ne hnem.2.2.2.2 hm3
          have hstep1 : spanFrom (b0 :: e0 :: f0 :: f1 :: f2 :: f3 ::
              g0 :: g1 :: m0 :: m1 :: m2 :: m3 :: body') base =
              spanFrom (f0 :: f1 :: f2 :: f3 :: g0 :: g1 :: m0 :: m1 :: m2 :: m3 ::
                body') (base + 2) := by
            rw [hb0val]
            exact spanFrom_esc_skip e0 (f0 :: f1 :: f2 :: f3 :: g0 :: g1 :: m0 ::
              m1 :: m2 :: m3 :: body') base
          have hstep2 : spanFrom (f0 :: f1 :: f2 :: f3 :: g0 :: g1 :: m0 :: m1 :: m2 ::
              m3 :: body') (base + 2) =
              spanFrom (g0 :: g1 :: m0 :: m1 :: m2 :: m3 :: body') (base + 6) := by
            have h := append_skip4 hf0q hf0b hf1q hf1b hf2q hf2b hf3q hf3b
              (g0 :: g1 :: m0 :: m1 :: m2 :: m3 :: body') (base + 2)
            rw [h]
          have hstep3 : spanFrom (g0 :: g1 :: m0 :: m1 :: m2 :: m3 :: body') (base + 6) =
              spanFrom (m0 :: m1 :: m2 :: m3 :: body') (base + 8) := by
            rw [hg0val]
            exact spanFrom_esc_skip g1 (m0 :: m1 :: m2 :: m3 :: body') (base + 6)
          have hstep4 : spanFrom (m0 :: m1 :: m2 :: m3 :: body') (base + 8) =
              spanFrom body' (base + 12) := by
            have h := append_skip4 hm0q hm0b hm1q hm1b hm2q hm2b hm3q hm3b
              body' (base + 8)
            rw [h]
          obtain ⟨k, hklt, hkq, hkspan⟩ := ih body' (base + 12)
            (hbytes_tail (w := [b0, e0, f0, f1, f2, f3, g0, g1, m0, m1, m2, m3])
              (t := body') hbytes) hbt
          refine ⟨([b0, e0, f0, f1, f2, f3, g0, g1, m0, m1, m2, m3] : List Nat).length + k, by
            simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
          · rw [show (b0 :: e0 :: f0 :: f1 :: f2 :: f3 :: g0 :: g1 :: m0 :: m1 :: m2 ::
                m3 :: body') =
                ([b0, e0, f0, f1, f2, f3, g0, g1, m0, m1, m2, m3] ++ body') from rfl,
              getD_append_add]
            exact hkq
          · rw [hstep1, hstep2, hstep3, hstep4, hkspan]
            congr 1
            simp only [List.length_cons, List.length_nil]
            omega
      | escLone hm hx hs =>
          cases hm

theorem spanFrom_of_strChars {body : List Nat} {cs : List Nat}
    {rest : Bytes} {base : Nat}
    (hbytes : ∀ j, j < body.length → body.getD j 0 < 256)
    (h : StrChars .strict (bytesOf body) cs rest) :
    ∃ k, k < body.length ∧ body.getD k 0 = 0x22 ∧
      spanFrom body base = some (base + k) :=
  strChars_spanFrom_aux h body base hbytes rfl

/-! ## No delimiter position means scanner error -/

theorem scanCharsEnd_error_of_spanAt_none {doc : List Nat} {n quote : Nat}
    (hn : n ≤ doc.length)
    (hbytes : ∀ j, j < n → doc.getD j 0 < 256)
    (hspan : spanAt doc n quote = none) :
    ∃ e : ScanError,
      scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .error e := by
  have hspan' : spanFrom ((doc.drop (quote + 1)).take (n - (quote + 1)))
      (quote + 1) = none := by
    simpa [spanAt] using hspan
  have hbytesl : ∀ j, j < ((doc.drop (quote + 1)).take (n - (quote + 1))).length →
      ((doc.drop (quote + 1)).take (n - (quote + 1))).getD j 0 < 256 := by
    intro j hj
    have hmin : ((doc.drop (quote + 1)).take (n - (quote + 1))).length ≤
        n - (quote + 1) := by
      rw [List.length_take]
      exact Nat.min_le_left _ _
    have hlt : quote + 1 + j < n := by omega
    rw [getD_take_drop hj]
    exact hbytes (quote + 1 + j) hlt
  have hdrop : (StringBody.docView doc n).drop (quote + 1) =
      bytesOf ((doc.drop (quote + 1)).take (n - (quote + 1))) := by
    unfold StringBody.docView
    rw [bytesOf_drop, List.drop_take]
  obtain ⟨e, he⟩ : ∃ e, scanCharsFrom 0
      (bytesOf ((doc.drop (quote + 1)).take (n - (quote + 1)))) = .error e := by
    cases h : scanCharsFrom 0
        (bytesOf ((doc.drop (quote + 1)).take (n - (quote + 1)))) with
    | error e => exact ⟨e, rfl⟩
    | ok p =>
        obtain ⟨cs, rest⟩ := p
        have hstr : StrChars .strict
            (bytesOf ((doc.drop (quote + 1)).take (n - (quote + 1)))) cs rest :=
          scanCharsFrom_sound h
        obtain ⟨k, -, -, hkspan⟩ :=
          spanFrom_of_strChars (base := quote + 1) hbytesl hstr
        rw [hspan'] at hkspan
        exact absurd hkspan (by simp)
  refine ⟨e, ?_⟩
  rw [scanCharsEnd_error, hdrop]
  exact he

/-! ## Staged cursor helpers -/

/-- The staged opening position is the stage-1 position list's entry. -/
private theorem stagedQuote_eq_stage1 {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) (k : Nat) :
    StagedBodyQuote st k = (stage1Positions (docU8 st.doc st.n)).getD k st.n := by
  obtain ⟨hdoc, hep, -, -⟩ := stagedBodyFields hpre hrun
  unfold StagedBodyQuote
  rw [modelEpAt_eq_stage1_epAt st k]
  rw [show Stage1.epAt st.ep st.n k = Stage1.epAt (entryArray st.doc st.n) st.n k
    from by rw [hep]]
  rw [entryArray_epAt_eq_stage1 st.doc st.n k hdoc]

/-- The staged closing position is the stage-1 position list's successor. -/
private theorem stagedClose_eq_stage1 {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) (k : Nat) :
    StagedBodyClose st k = (stage1Positions (docU8 st.doc st.n)).getD (k + 1) st.n := by
  obtain ⟨hdoc, hep, -, -⟩ := stagedBodyFields hpre hrun
  unfold StagedBodyClose
  rw [modelEpAt_eq_stage1_epAt st (k + 1)]
  rw [show Stage1.epAt st.ep st.n (k + 1) =
      Stage1.epAt (entryArray st.doc st.n) st.n (k + 1) from by rw [hep]]
  rw [entryArray_epAt_eq_stage1 st.doc st.n (k + 1) hdoc]

/-- A quote byte inside the logical document is a position below the end. -/
private theorem stagedQuote_lt_n {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    {k : Nat} (hk : k < st.ep.length)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22) :
    StagedBodyQuote st k < st.n := by
  obtain ⟨hdoc, -, -, -⟩ := stagedBodyFields hpre hrun
  by_cases hlt : StagedBodyQuote st k < st.n
  · exact hlt
  · have hge : st.n ≤ StagedBodyQuote st k := Nat.le_of_not_lt hlt
    have hq : st.doc.getD (StagedBodyQuote st k) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hq] at hquote
    exact absurd hquote (by decide)

/-- The quote's cursor is a real element of the stage-1 position list. -/
private theorem stagedQuote_index_lt {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    {k : Nat} (hk : k < st.ep.length)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22) :
    k < (stage1Positions (docU8 st.doc st.n)).length := by
  by_cases hkL : k < (stage1Positions (docU8 st.doc st.n)).length
  · exact hkL
  · have hge : (stage1Positions (docU8 st.doc st.n)).length ≤ k :=
      Nat.le_of_not_lt hkL
    have hp := stagedQuote_eq_stage1 hpre hrun k
    have hp_n : StagedBodyQuote st k = st.n := by
      rw [hp, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl
    have hlt := stagedQuote_lt_n hpre hrun hk hquote
    rw [hp_n] at hlt
    omega

/-! ## Successor at an unterminated read is the logical end -/

theorem firstEntryFrom_eq_of_stagedClose {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    {k : Nat} (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22)
    (hclose : StagedBodyClose st k = st.n) :
    firstEntryFrom (docU8 st.doc st.n) (StagedBodyQuote st k + 1) = st.n := by
  have hkL := stagedQuote_index_lt hpre hrun hk hquote
  have hbslen : (docU8 st.doc st.n).length = st.n := by
    obtain ⟨hdoc, -, -, -⟩ := stagedBodyFields hpre hrun
    exact docU8_length_eq st.doc st.n (by omega)
  have hp_elem : StagedBodyQuote st k =
      (stage1Positions (docU8 st.doc st.n))[k]'hkL := by
    rw [stagedQuote_eq_stage1 hpre hrun k, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkL]
    simp
  have hq := stagedClose_eq_stage1 hpre hrun k
  have hnext : (stage1Positions (docU8 st.doc st.n)).getD (k + 1) st.n =
      nextEntryAfter (docU8 st.doc st.n) (StagedBodyQuote st k) := by
    have h := stage1Positions_succ_eq_nextEntryAfter (docU8 st.doc st.n) k hkL
    rw [hbslen] at h
    exact h.trans (congrArg (nextEntryAfter (docU8 st.doc st.n)) hp_elem).symm
  show nextEntryAfter (docU8 st.doc st.n) (StagedBodyQuote st k) = st.n
  exact hnext.symm.trans (hq.symm.trans hclose)

/-! ## No entry after the opening quote means no delimiter position -/

theorem spanAt_none_of_stagedClose {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    {k : Nat} (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22)
    (hclose : StagedBodyClose st k = st.n) :
    spanAt st.doc st.n (StagedBodyQuote st k) = none := by
  obtain ⟨hdoc, -, -, hbytes⟩ := stagedBodyFields hpre hrun
  cases hsp : spanAt st.doc st.n (StagedBodyQuote st k) with
  | none => rfl
  | some c =>
      exfalso
      obtain ⟨hp_lt_c, hc_lt_n, hcbyte⟩ := spanAt_spec hsp
      have hfirst :=
        firstEntryFrom_eq_of_stagedClose hpre hrun hk hcarry hquote hclose
      have hbslen : (docU8 st.doc st.n).length = st.n := docU8_length_eq st.doc st.n (by omega)
      have hentry : docEntry (docU8 st.doc st.n) c = true :=
        docEntry_of_spanAt (by omega) hbytes hquote hsp
      have hnon : docEntry (docU8 st.doc st.n) c = false :=
        firstEntryFrom_none_before (docU8 st.doc st.n) (StagedBodyQuote st k + 1)
          (by rw [hbslen]; omega) (by omega) (by rw [hfirst]; exact hc_lt_n)
      rw [hnon] at hentry
      exact absurd hentry (by simp)

/-! ## The core bridge (unterminated arm ⇒ scan refusal) -/

theorem scanError_of_unterminated {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    {k : Nat} (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22)
    (hclose : StagedBodyClose st k = st.n) :
    StagedBodyScanAt st k := by
  obtain ⟨hdoc, -, -, hbytes⟩ := stagedBodyFields hpre hrun
  have hnone := spanAt_none_of_stagedClose hpre hrun hk hcarry hquote hclose
  exact scanCharsEnd_error_of_spanAt_none (by omega) hbytes hnone

/-! ## The strengthened branch and its derivation -/

/-- **The general theorem that replaces `term`.**  The branch and its
unterminated-arm scan refusal hold at every staged state of an adapter run; no
termination-of-reads premise is consumed. -/
theorem stagedBodySpanScan {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    StagedBodySpanScan st := by
  refine ⟨stagedBodySpanBranch hpre hrun, ?_⟩
  intro k hk hcarry hquote hclose
  exact scanError_of_unterminated hpre hrun hk hcarry hquote hclose

/-! ## Per-entry clean-or-refusal split, without a global clean premise -/

theorem stagedBody_step_split_at {st : Staged} {k : Nat}
    (hspan : RawSpanOk st.doc st.n
      (StagedBodyQuote st k) (StagedBodyClose st k))
    (hutf : utf8Ok (bodyList st.doc
      (StagedBodyQuote st k) (StagedBodyClose st k)) = true) :
    StagedBodyStepAgrees st k ∨ StagedBodyStepRefuses st k := by
  have hpos : StagedBodyClose st k < st.n := hspan.2.2.1
  cases hb : ModelFull.bodyVerdict st.doc (StagedBodyQuote st k) (StagedBodyClose st k) with
  | none =>
      by_cases hflag :
          (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar = true
      · have hnc :
            (twBodyScan (bodyList st.doc (StagedBodyQuote st k)
              (StagedBodyClose st k))).nonchar = true := hflag
        refine Or.inr ⟨hb, ?_⟩
        generalize hscanEq :
          policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k) = sc
        cases sc with
        | mk nf sf ncv sv =>
            have hnf : nf = true := by
              have h := hflag
              rw [hscanEq] at h
              exact h
            subst hnf
            refine ⟨ncv, sf, sv, rfl, ?_, ?_, ?_, ?_⟩
            · exact policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st)
                hspan hb hscanEq
            · rw [policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st)
                hspan hb hscanEq]
              simp [abortOut]
            · rw [policyBodyFull_of_noncharacter (base := stagedBase st) (s := stagedState st)
                hspan hb hscanEq]
              simp [abortOut]
            · exact policy_noncharacter_refuses hspan hnc
      · have hnc :
            (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar = false := by
          cases h : (policyScan st.doc (StagedBodyQuote st k) (StagedBodyClose st k)).nonchar
          · rfl
          · exact absurd h hflag
        exact Or.inl ⟨policyBodyFull_of_clean (base := stagedBase st) (s := stagedState st)
          hspan hb hnc, bodyVerdictAt_of_rawSpanOk_safe hspan hutf hnc⟩
  | some x =>
      obtain ⟨reason, off⟩ := x
      refine Or.inl ⟨?_, ?_⟩
      · rw [policyBodyFull_of_invalid (base := stagedBase st) (s := stagedState st) hspan hb,
          stringCore_of_invalidBody (base := stagedBase st) (s := stagedState st)
            (p := StagedBodyQuote st k) hpos hb]
      · exact bodyVerdictAt_of_rawSpanOk_reject hspan hb

/-! ## Per-entry body verdict from the branch -/

theorem bodyVerdictAt_of_spanScan {st : Staged} (hb : StagedBodySpanScan st)
    (hutf : StagedBodyUtf8 st) (hpref : StagedPrefilterSound st)
    (hnoref : ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      ¬ StagedBodyStepRefuses st k)
    {k : Nat} (hk : k < st.ep.length)
    (hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false)
    (hquote : st.doc.getD (StagedBodyQuote st k) 0 = 0x22) :
    ReferenceFull.BodyVerdictAt st.doc st.n
      (StagedBodyQuote st k) (StagedBodyClose st k) := by
  rcases hb.1 k hk hcarry hquote with hraw | ⟨hclose, -⟩
  · by_cases hany : st.anyHi = true
    · rcases stagedBody_step_split_at hraw (hutf k hk hcarry hquote) with hag | href
      · exact hag.2
      · exact absurd href (hnoref k hk hcarry hquote)
    · have hfalse : st.anyHi = false := by
        cases h : st.anyHi with
        | false => rfl
        | true => exact absurd h hany
      exact bodyVerdictAt_of_rawSpanOk_safe hraw (hutf k hk hcarry hquote)
        ((stagedBodyNoNoncharacter_of_skip hpref hfalse) k hk hcarry hquote)
  · unfold ReferenceFull.BodyVerdictAt
    rw [if_neg (show ¬ (StagedBodyClose st k < st.n) by rw [hclose]; omega)]
    simpa [StagedBodyScanAt, StringBody.docView, ReferenceFull.docView] using
      hb.2 k hk hcarry hquote hclose

/-! ## Oracle on the skipping arm -/

/-- The same oracle on the skipping arm, where the no-refusal hypothesis is not
needed because the no-noncharacter fact comes from the prefilter. -/
theorem bodyOracle_of_spanScan_skip {st : Staged}
    (hb : StagedBodySpanScan st)
    (hutf : StagedBodyUtf8 st)
    (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = false) :
    ReferenceFull.BodyOracle ⟨ReferenceFull.cfgCovered, stagedBase st⟩
      (stagedState st) := by
  intro k hk hcarry hquote
  refine bodyVerdictAt_of_spanScan hb hutf hpref ?_ hk hcarry hquote
  intro k' hk' hcarry' hquote' hrefuse
  have hfalse : (policyScan st.doc (StagedBodyQuote st k')
      (StagedBodyClose st k')).nonchar = false := by
    simpa [policyScan, StagedBodyQuote, StagedBodyClose] using
      (stagedBodyNoNoncharacter_of_skip hpref hany) k' hk' hcarry' hquote'
  have htrue : (policyScan st.doc (StagedBodyQuote st k')
      (StagedBodyClose st k')).nonchar = true := by
    unfold StagedBodyStepRefuses at hrefuse
    obtain ⟨-, ncharAt, sur, surIdx, hscan, -, -, -, -⟩ := hrefuse
    rw [hscan]
  rw [hfalse] at htrue
  cases htrue

/-! ## Oracle under the branch -/

/-- **The body oracle under the derived branch.**  Every string-opening entry
the staged walk reads carries a body whose verdict agrees with the reference:
the terminated arm by span evidence, the unterminated arm by the scan refusal.
`hnoref` is the model's no-refusal conjunct on the scanning arm. -/
theorem bodyOracle_of_spanScan {st : Staged}
    (hb : StagedBodySpanScan st)
    (hutf : StagedBodyUtf8 st)
    (hpref : StagedPrefilterSound st)
    (hnoref : ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      ¬ StagedBodyStepRefuses st k) :
    ReferenceFull.BodyOracle ⟨ReferenceFull.cfgCovered, stagedBase st⟩
      (stagedState st) := by
  intro k hk hcarry hquote
  exact bodyVerdictAt_of_spanScan hb hutf hpref hnoref hk hcarry hquote

/-! ## Model acceptance implies reference acceptance -/

/-- **Model acceptance implies reference acceptance, without `term`.**  The old
`modelAccepts_refOk` took `StagedBodyClean`; this one takes only the derived
branch's ingredients (`utf8`, `prefilter`) and discharges the oracle internally.
The conclusion is byte-identical to `Public.Entry.modelAccepts_refOk`. -/
theorem modelAccepts_refOk_branch {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hutf : StagedBodyUtf8 st) (hpref : StagedPrefilterSound st)
    (hacc : ModelAccepts st) :
    ∃ rt : Tape,
      parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
  obtain ⟨hok, hnoref⟩ := hacc
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩ (stagedState st) :=
    bodyOracle_of_spanScan (stagedBodySpanScan hpre hrun) hutf hpref hnoref
  have hsc := staged_scoredPre (a := a) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hwalk : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st)).res = .ok := by
    simpa [stagedWalk] using hok
  have hres := (scored_accepts_iff hsc hbody).mp hwalk
  simpa [stagedEntryInput, stagedBase] using hres

/-! ## Skip equivalence without `term` -/

/-- **The skipping-arm equivalence, without `term`.**  The old
`modelAccepts_iff_refOk_skip` took `StagedBodyClean`; this one takes the derived
branch's ingredients.  The conclusion is byte-identical to the old lemma. -/
theorem modelAccepts_iff_refOk_skip_branch {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hutf : StagedBodyUtf8 st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = false) :
    ModelAccepts st ↔
      ∃ rt : Tape,
        parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
  constructor
  · intro hacc
    exact modelAccepts_refOk_branch hpre hrun hutf hpref hacc
  · intro href
    have hno := stagedBodyNoNoncharacter_of_skip hpref hany
    have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩ (stagedState st) :=
      bodyOracle_of_spanScan_skip (stagedBodySpanScan hpre hrun) hutf hpref hany
    have hsc := staged_scoredPre (a := a) (st := st)
      (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
    refine ⟨?_, ?_⟩
    · have href' : ∃ rt : Tape, parseBytes Limits.default
          (docBytes (stagedState st)
            (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n) = .ok rt := by
        simpa [stagedEntryInput, stagedBase] using href
      have hwalk := (scored_accepts_iff hsc hbody).mpr href'
      simpa [stagedWalk] using hwalk
    · intro k hk hcarry hquote hrefuse
      have hfalse : (policyScan st.doc (StagedBodyQuote st k)
          (StagedBodyClose st k)).nonchar = false := by
        simpa [policyScan, StagedBodyQuote, StagedBodyClose] using hno k hk hcarry hquote
      have htrue : (policyScan st.doc (StagedBodyQuote st k)
          (StagedBodyClose st k)).nonchar = true := by
        unfold StagedBodyStepRefuses at hrefuse
        obtain ⟨-, ncharAt, sur, surIdx, hscan, -, -, -, -⟩ := hrefuse
        rw [hscan]
      rw [hfalse] at htrue
      cases htrue

/-! ## Conservativity -/

/-- If no read is unterminated, the strengthened branch gives the landed
`StagedBodySpan`.  This shows the new branch is a conservative extension of the
old one and that only the global premise was dropped, not the span fact. -/
theorem stagedBodySpan_of_spanScan {st : Staged}
    (hb : StagedBodySpanScan st)
    (hnone : ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      StagedBodyClose st k ≠ st.n) :
    StagedBodySpan st := by
  refine ⟨?_⟩
  intro k hk hcarry hquote
  rcases hb.1 k hk hcarry hquote with h | ⟨hclose, -⟩
  · exact h
  · exact absurd hclose (hnone k hk hcarry hquote)

/-! ## Lone-quote scan refusal (regression witness) -/

theorem singleQuote_scanError {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hn : st.n = 1) (hdoc : st.doc = [0x22]) :
    ∃ e : ScanError,
      scanCharsEnd (StringBody.docView st.doc st.n)
        (StagedBodyQuote st 0 + 1) 0 = .error e := by
  obtain ⟨-, hep, heplen, -⟩ := stagedBodyFields hpre hrun
  have hk : 0 < st.ep.length := by rw [heplen, hn]; decide
  obtain ⟨hq0, hclose, -⟩ := singleQuote_branch_unterminated hpre hrun hn hdoc
  have hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st 0)).inside = false := by
    rw [hq0, hdoc, hn]
    simp [alignCarry, Refinement.JsonScanSpec.classCarryAt]
  have hquote : st.doc.getD (StagedBodyQuote st 0) 0 = 0x22 := by
    rw [hq0, hdoc]
    simp
  exact scanError_of_unterminated hpre hrun hk hcarry hquote hclose

/-! ## Branch witness at a terminated fixture -/

theorem stagedBodySpanScan_stAbc : StagedBodySpanScan stAbc :=
  stagedBodySpanScan aAbc_pre stAbc_run

/-! ## Non-vacuity witnesses -/

example : (docU8 [0x22, 0x61] 2).getD 1 0 =
    UInt8.ofNat (([0x22, 0x61] : List Nat).getD 1 0) :=
  docU8_getD (by decide) (by decide)

example : IsQuoteB (alignByte (docU8 [0x22, 0x61] 2) 0) = true ↔
    ([0x22, 0x61] : List Nat).getD 0 0 = 0x22 :=
  isQuoteB_alignByte_of_doc (by decide) (by decide) (by decide)

example : (alignCarry ([0x61] : List UInt8) (0 + 1)).oddRun = false :=
  oddRun_succ_false_of_not_backslash (bs := [0x61]) (r := 0) (by decide) (by decide)

example : (alignCarry ([0x5C, 0x22] : List UInt8) (0 + 2)).oddRun = false :=
  oddRun_add_two_false_of_backslash (bs := [0x5C, 0x22]) (r := 0)
    (by decide) (by decide) (by decide)

example : (alignCarry ([0x22] : List UInt8) (0 + 1)).oddRun = false :=
  oddRun_succ_false_of_quote (bs := [0x22]) (r := 0) (by decide) (by decide)

example : (alignCarry ([0x61, 0x22] : List UInt8) 1).oddRun = false :=
  spanFrom_oddRun_false (bs := [0x61, 0x22]) (l := [0x61, 0x22]) (base := 0) (c := 1)
    (by decide) (by decide)
    (by
      intro j hj
      by_cases h0 : j = 0
      · subst h0; decide
      · by_cases h1 : j = 1
        · subst h1; decide
        · have hj2 : j < 2 := by simpa using hj
          omega)
    (by decide)

example : docEntry (docU8 [0x22, 0x61, 0x22] 3) 2 = true :=
  docEntry_of_spanAt (doc := [0x22, 0x61, 0x22]) (n := 3) (quote := 0) (c := 2)
    (by decide)
    (by
      intro j hj
      by_cases h0 : j = 0
      · subst h0; decide
      · by_cases h1 : j = 1
        · subst h1; decide
        · by_cases h2 : j = 2
          · subst h2; decide
          · have hj3 : j < 3 := by simpa using hj
            omega)
    (by decide)
    (by decide)

example : ∃ k, k < 2 ∧ ([0x61, 0x22] : List Nat).getD k 0 = 0x22 ∧
    spanFrom [0x61, 0x22] 0 = some (0 + k) := by
  refine spanFrom_of_strChars (body := [0x61, 0x22]) (cs := [0x61])
    (rest := ByteString.empty) (base := 0) ?_ ?_
  · intro j hj
    by_cases h0 : j = 0
    · subst h0; decide
    · by_cases h1 : j = 1
      · subst h1; decide
      · have hj2 : j < 2 := by simpa using hj
        omega
  · rw [bytesOf_cons]
    refine StrChars.cons (mid := bytesOf [0x22]) ?_ ?_
    · exact StrChar.unescaped (Utf8Char.one (by decide : (0x61 : UInt8) < 0x80))
        (by decide) (by decide) (by decide) (by decide)
    · rw [bytesOf_cons]
      rw [show UInt8.ofNat 0x22 = (0x22 : UInt8) from by decide]
      exact StrChars.nil

example : ∃ e : ScanError,
    scanCharsEnd (StringBody.docView [0x22, 0x61] 2) (0 + 1) 0 = .error e :=
  scanCharsEnd_error_of_spanAt_none (doc := [0x22, 0x61]) (n := 2) (quote := 0)
    (by decide)
    (by
      intro j hj
      by_cases h0 : j = 0
      · subst h0; decide
      · by_cases h1 : j = 1
        · subst h1; decide
        · have hj2 : j < 2 := by simpa using hj
          omega)
    (by decide)

example : ModelFull.epAt (stagedBase stAbc) 0 = Stage1.epAt stAbc.ep stAbc.n 0 :=
  modelEpAt_eq_stage1_epAt stAbc 0

example : Stage1.epAt (entryArray [0x22, 0x61] 2) 2 0 =
    (stage1Positions (docU8 [0x22, 0x61] 2)).getD 0 2 :=
  entryArray_epAt_eq_stage1 [0x22, 0x61] 2 0 rfl

example : ∃ rt : Tape,
    parseBytes Limits.default (docBytes (stagedState stTrue) stTrue.n) = .ok rt :=
  modelAccepts_refOk_branch aTrue_pre stTrue_run
    stEntryPremises_true.clean.utf8 stEntryPremises_true.pref trace_success.2.2.1

example : ModelAccepts stTrue ↔
    ∃ rt, parseBytes Limits.default (docBytes (stagedState stTrue) stTrue.n) = .ok rt :=
  modelAccepts_iff_refOk_skip_branch aTrue_pre stTrue_run
    stEntryPremises_true.clean.utf8 stEntryPremises_true.pref rfl

example : StagedBodySpan stAbc :=
  stagedBodySpan_of_spanScan stagedBodySpanScan_stAbc
    (fun k hk hcarry hquote =>
      Nat.ne_of_lt (stAbc_span.spanOk k hk hcarry hquote).2.2.1)

example : StagedBodyStepAgrees stAbc 0 ∨ StagedBodyStepRefuses stAbc 0 := by
  have hk : (0 : Nat) < stAbc.ep.length := by
    rw [stAbc_ep_length]
    decide
  have hq0 : StagedBodyQuote stAbc 0 = 0 := abc_ep_zero
  have hquote : stAbc.doc.getD (StagedBodyQuote stAbc 0) 0 = 0x22 := by
    rw [hq0]
    decide
  have hcarry :
      (alignCarry (docU8 stAbc.doc stAbc.n) (StagedBodyQuote stAbc 0)).inside = false := by
    rw [hq0]
    simp [alignCarry, Refinement.JsonScanSpec.classCarryAt]
  exact stagedBody_step_split_at (stAbc_span.spanOk 0 hk hcarry hquote)
    (stAbc_utf8 0 hk hcarry hquote)

/-! ## Axiom report -/

#print axioms docU8_getD
#print axioms alignByte_docU8
#print axioms isQuoteB_alignByte_of_doc
#print axioms oddRun_succ_false_of_not_backslash
#print axioms oddRun_add_two_false_of_backslash
#print axioms spanFrom_oddRun_false
#print axioms oddRun_succ_false_of_quote
#print axioms docEntry_of_spanAt
#print axioms spanFrom_of_strChars
#print axioms scanCharsEnd_error_of_spanAt_none
#print axioms modelEpAt_eq_stage1_epAt
#print axioms entryArray_epAt_eq_stage1
#print axioms firstEntryFrom_eq_of_stagedClose
#print axioms spanAt_none_of_stagedClose
#print axioms scanError_of_unterminated
#print axioms stagedBodySpanScan
#print axioms stagedBody_step_split_at
#print axioms bodyVerdictAt_of_spanScan
#print axioms bodyOracle_of_spanScan_skip
#print axioms bodyOracle_of_spanScan
#print axioms modelAccepts_refOk_branch
#print axioms modelAccepts_iff_refOk_skip_branch
#print axioms stagedBodySpan_of_spanScan
#print axioms singleQuote_scanError
#print axioms stagedBodySpanScan_stAbc

end Zjson.ReleaseFast.Public
