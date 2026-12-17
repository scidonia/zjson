/-
# Diagnostic lemmas for exact rejection rows

The glue between the model's recorded rejection and the pinned reference's
`Reject`: the sentinel body verdict, the body-oracle producer from the exact
body domain, the model-vs-validator body value bridge, the pin map of a string
body refusal, the nested bad-literal offset identity, the no-scalar-overrun
prefix contradiction, and the exact trailing-data root row.
-/
import Zjson.ParserProof.ReferenceFull.BodyBridge
import Zjson.ParserProof.ReferenceFull.Lex
import Zjson.ParserProof.Reference.Gap
import Zjson.ParserProof.ReferenceFull.SimRef
import Zjson.ParserProof.StringBody.RefusalShape
import Zjson.ParserProof.StringBytes.RawModel

set_option maxHeartbeats 4000000

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.StringBody

/-! ## Private arithmetic and staging helpers -/

/-- A sentinel entry has a sentinel successor. -/
private theorem epAt_succ_eq_n {base : PhaseInput} {doc : List Nat}
    (hspec : base.ep = entryArray doc base.n) {k : Nat}
    (hk : ModelFull.epAt base k = base.n) :
    ModelFull.epAt base (k + 1) = base.n := by
  by_cases hklt : k < base.ep.length
  · rw [ModelFull.epAt_of_lt hklt, hspec] at hk
    have hgeL : (stage1Positions (docU8 doc base.n)).length ≤ k := by
      by_cases hkL : k < (stage1Positions (docU8 doc base.n)).length
      · exfalso
        rw [entryArray_getD_real doc base.n k hkL] at hk
        have hlt : (stage1Positions (docU8 doc base.n)).getD k 0 < base.n := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL]
          exact stage1Positions_docU8_lt doc base.n (List.getElem_mem hkL)
        omega
      · omega
    by_cases hk1 : k + 1 < base.ep.length
    · have hk1n : k + 1 < base.n + 8 := by
        rw [hspec, entryArray_length] at hk1
        exact hk1
      rw [ModelFull.epAt_of_lt hk1, hspec,
        entryArray_sentinel doc base.n (k + 1) (by omega) hk1n]
    · rw [ModelFull.epAt_of_ge (by omega)]
  · rw [ModelFull.epAt_of_ge (by omega)]

/-- A cursor at or past the carrier's end skips nowhere. -/
private theorem skipFrom_eq_self_of_size_le {bs : Bytes} {i : Nat} (h : bs.size ≤ i) :
    skipFrom bs i = i := by
  rw [skipFrom_def]
  have hdrop : bs.drop i = ByteString.empty := by
    apply ByteString.eq_of_data_toList_eq
    rw [ByteString.data_toList_drop, data_toList_drop_eq_nil h, ByteString.data_toList_empty]
  rw [hdrop, spaceRun_empty, Nat.add_zero]

/-- The carrier of the logical prefix is the stage-1 literal. -/
private theorem bytesOf_take_eq_literal_docU8 (doc : List Nat) (n : Nat) :
    bytesOf (doc.take n) = ByteString.literal (docU8 doc n) := rfl

/-- The stage-1 byte list's length. -/
theorem docU8_length (doc : List Nat) (n : Nat) :
    (docU8 doc n).length = min n doc.length := by
  unfold docU8
  rw [List.length_map, List.length_take]

/-- A below-length stage-1 lookup is the document byte. -/
theorem docU8_getD_eq {doc : List Nat} {n j : Nat} (hj : j < n) :
    (docU8 doc n).getD j 0 = UInt8.ofNat (doc.getD j 0) := by
  unfold docU8
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_take_of_lt hj]
  by_cases hjd : j < doc.length
  · rw [List.getElem?_eq_getElem hjd]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hjd)]
    rfl

/-- At a scalar byte below the logical length the reference skip over the
logical prefix is the identity. -/
private theorem skipFrom_eq_self_of_docScalar_bytesOf {doc : List Nat} {n p : Nat}
    (hpn : p < n) (hsc : docScalar (docU8 doc n) p = true) :
    skipFrom (bytesOf (doc.take n)) p = p := by
  by_cases hle : (bytesOf (doc.take n)).size ≤ p
  · exact skipFrom_eq_self_of_size_le hle
  · have hsz : (bytesOf (doc.take n)).size = (docU8 doc n).length := by
      show (bytesOf (doc.take n)).length = (docU8 doc n).length
      rw [Zjson.ParserProof.Reference.bytesOf_length, docU8, List.length_map]
    have hp' : p < (docU8 doc n).length := by omega
    have hb : (bytesOf (doc.take n))[p]? = some (alignByte (docU8 doc n) p) := by
      rw [bytesOf_take_eq_literal_docU8, literal_getElem?, alignByte_of_lt hp']
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
      rfl
    have hw : IsSpaceB (alignByte (docU8 doc n) p) = false := by
      have := (docScalar_true_components (bs := docU8 doc n) (j := p) hsc).2.2.2
      simpa [alignByte, List.getD_eq_getElem?_getD] using this
    exact skipFrom_eq_self_of_not_space hb hw

/-- The first firing index of a scan over a range: below the range's end, its
own index, and nothing before it fires. -/
private theorem findSome_range_some_lt' {ln : Nat} {f : Nat → Option Nat}
    (hf : ∀ j, f j = some j ∨ f j = none) :
    ∀ {k : Nat}, (List.range ln).findSome? f = some k →
      k < ln ∧ f k = some k ∧ ∀ j, j < k → f j = none := by
  induction ln with
  | zero => intro k h; simp at h
  | succ m ih =>
      intro k h
      rw [List.range_succ, List.findSome?_append] at h
      cases hm : (List.range m).findSome? f with
      | some a =>
          rw [hm] at h
          rw [Option.some_or] at h
          have hak : a = k := Option.some.inj h
          rw [← hak]
          obtain ⟨ha, hfa, hbefore⟩ := ih hm
          exact ⟨Nat.lt_succ_of_lt ha, hfa, hbefore⟩
      | none =>
          rw [hm] at h
          rw [Option.none_or] at h
          rw [List.findSome?_cons, List.findSome?_nil] at h
          cases hfm : f m with
          | none => rw [hfm] at h; cases h
          | some b =>
              rw [hfm] at h
              have hbm : b = m := by
                rcases hf m with h' | h'
                · rw [hfm] at h'; exact Option.some.inj h'
                · rw [hfm] at h'; cases h'
              have hbk : b = k := Option.some.inj h
              have hk : k = m := by rw [← hbk, hbm]
              rw [hk] at h ⊢
              have hnone := List.findSome?_eq_none_iff.mp hm
              exact ⟨Nat.lt_succ_self m, by rw [hfm]; exact h,
                fun j hj => hnone j (List.mem_range.mpr hj)⟩

/-- The scan over a range with a known first firing index. -/
private theorem findSome_range_eq_some_of_before_none' {f : Nat → Option Nat}
    {n k v : Nat} (hk : k < n) (hbefore : ∀ t, t < k → f t = none)
    (hkf : f k = some v) :
    (List.range n).findSome? f = some v := by
  have hsplit := Zjson.ParserProof.Reference.range_split hk
  have hnone : (List.range k).findSome? f = none :=
    List.findSome?_eq_none_iff.mpr (fun x hx => hbefore x (List.mem_range.mp hx))
  rw [hsplit, List.findSome?_append, hnone, Option.none_or, List.findSome?_cons, hkf]

/-- A range scan commutes with adding a constant to a firing index. -/
private theorem findSome_range_shift (f : Nat → Option Nat) (ln p : Nat) :
    (List.range ln).findSome? (fun j => (f j).map (fun k => p + k)) =
      ((List.range ln).findSome? f).map (fun k => p + k) := by
  induction ln with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.findSome?_append, List.findSome?_append, ih]
      cases h : (List.range m).findSome? f with
      | some a => simp [h]
      | none =>
          cases hfm : f m with
          | none => simp [List.findSome?_cons, h, hfm]
          | some a => simp [List.findSome?_cons, h, hfm]

/-- Injectivity of `UInt8.ofNat` on bytes. -/
private theorem ofNat_ne' {v k : Nat} (hv : v < 256) (hk : k < 256) (h : v ≠ k) :
    UInt8.ofNat v ≠ UInt8.ofNat k :=
  fun e => h ((Zjson.ParserProof.Reference.ofNat_eq_iff hv hk).mp e)

/-- Every keyword byte is a non-quote, non-delimiter, non-whitespace byte. -/
private theorem literalOf_isScalarClass {c j : Nat}
    (hlit : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hj : j < (literalOf c).length) :
    IsQuoteB (UInt8.ofNat ((literalOf c).getD j 0)) = false ∧
      IsDelimB (UInt8.ofNat ((literalOf c).getD j 0)) = false ∧
      IsSpaceB (UInt8.ofNat ((literalOf c).getD j 0)) = false := by
  rcases hlit with rfl | rfl | rfl
  · have hO : literalOf 0x74 = [0x74, 0x72, 0x75, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega
  · have hO : literalOf 0x66 = [0x66, 0x61, 0x6C, 0x73, 0x65] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | k + 5, hk => omega
  · have hO : literalOf 0x6E = [0x6E, 0x75, 0x6C, 0x6C] := by decide
    rw [hO] at hj ⊢
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | k + 4, hk => omega

/-- A byte that is not a quote, delimiter or whitespace is scalar at an
outside-a-string carry. -/
theorem docScalar_of_byte {bs : List UInt8} {j v : Nat}
    (hal : alignByte bs j = UInt8.ofNat v)
    (hins : (alignCarry bs j).inside = false)
    (hq : IsQuoteB (UInt8.ofNat v) = false)
    (hd : IsDelimB (UInt8.ofNat v) = false)
    (hs : IsSpaceB (UInt8.ofNat v) = false) :
    docScalar bs j = true := by
  simp [docScalar, isUnescapedQuote, inStringAfter, hal, hq, hd, hs, hins]

/-- A keyword byte at a document position is not the byte at the scalar run's
end: the run end is either the document end or a non-scalar byte. -/
private theorem scalarRunEnd_getD_ne_literal {doc : List Nat} {n p c j : Nat}
    (hn : n ≤ doc.length)
    (hsc : docScalar (docU8 doc n) p = true)
    (hpn : p < n)
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hj : j < (literalOf c).length)
    (hRj : scalarRunEnd (docU8 doc n) p = p + j)
    (hRn : p + j < n) :
    doc.getD (p + j) 0 ≠ (literalOf c).getD j 0 := by
  intro heq
  have hlenBS : (docU8 doc n).length = n := by rw [docU8_length, Nat.min_eq_left hn]
  have hp_le : p ≤ (docU8 doc n).length := by rw [hlenBS]; omega
  have hjpos : 0 < j := by
    by_cases hpos : 0 < j
    · exact hpos
    · exfalso
      have hj0 : j = 0 := by omega
      have hRp : scalarRunEnd (docU8 doc n) p = p := by rw [hRj, hj0, Nat.add_zero]
      rcases scalarRunEnd_stop (docU8 doc n) hp_le with h | h
      · rw [hlenBS] at h; omega
      · rw [hRp] at h; rw [hsc] at h; cases h
  have hprev : docScalar (docU8 doc n) (p + j - 1) = true :=
    scalarRunEnd_scalar_before (docU8 doc n) hp_le (j := p + j - 1) (by omega) (by rw [hRj]; omega)
  have hrn : p + j < (docU8 doc n).length := by rw [hlenBS]; exact hRn
  have hins : (alignCarry (docU8 doc n) (p + j)).inside = false :=
    alignCarry_inside_false_of_scalar_prev (r := p + j) (by omega) hrn hprev
  have hal : alignByte (docU8 doc n) (p + j) = UInt8.ofNat ((literalOf c).getD j 0) := by
    rw [alignByte_of_lt hrn, docU8_getD_eq hRn, heq]
  have hcls := literalOf_isScalarClass hc hj
  have hscR : docScalar (docU8 doc n) (p + j) = true :=
    docScalar_of_byte hal hins hcls.1 hcls.2.1 hcls.2.2
  have hstop : docScalar (docU8 doc n) (p + j) = false := by
    rcases scalarRunEnd_stop (docU8 doc n) hp_le with h | h
    · rw [hlenBS] at h; omega
    · rw [hRj] at h; exact h
  rw [hscR] at hstop
  cases hstop

/-! ## The sentinel body verdict -/

/-- A quote at or past the logical length has no closed span: the body scan
starts past the view and reports `ended`, which `BodyVerdictAt` accepts as the
unterminated case. -/
theorem bodyVerdictAt_sentinel {doc : List Nat} {n quote close : Nat}
    (hquote : n ≤ quote) (hclose : n ≤ close) : BodyVerdictAt doc n quote close := by
  unfold BodyVerdictAt
  rw [if_neg (by omega)]
  refine ⟨.ended, ?_⟩
  have hsz : (bytesOf (doc.take n)).size ≤ n := by
    show (bytesOf (doc.take n)).length ≤ n
    rw [Zjson.ParserProof.Reference.bytesOf_length, List.length_take]
    exact Nat.min_le_left n doc.length
  show scanCharsEnd (bytesOf (doc.take n)) (quote + 1) 0 = .error .ended
  have hzero : (bytesOf (doc.take n)).size - (quote + 1) = 0 := by
    omega
  unfold scanCharsEnd
  rw [hzero]
  with_unfolding_all rfl

/-- Every real opening entry whose span is closed, ASCII, and well formed
carries a `BodyVerdictAt`; a sentinel opening entry is the unterminated row. -/
theorem bodyOracle_of_bodySpansExact {i : EntryInput} {s : PhaseState}
    (hpre : CoveredPre i s) (h : BodySpansExact i s) : BodyOracle i s := by
  intro k hk hinside hquote
  have hspec : i.base.ep = entryArray s.doc i.base.n := hpre.2.2.2.2.2.1
  have hle : ModelFull.epAt i.base k ≤ i.base.n := epAt_le_n hspec k
  by_cases hlt : ModelFull.epAt i.base k < i.base.n
  · exact bodyVerdictAt_of_spanOk (h k hk hlt hinside hquote).1
  · have hkq : ModelFull.epAt i.base k = i.base.n := by omega
    have hs : ModelFull.epAt i.base (k + 1) = i.base.n := epAt_succ_eq_n hspec hkq
    rw [hkq, hs]
    exact bodyVerdictAt_sentinel (doc := s.doc) (n := i.base.n) (Nat.le_refl _) (Nat.le_refl _)

/-! ## The pin map of a string-body refusal -/

/-- On an exact body row, the pin map of the `rejectOf` string error is exactly
the model's `bodyErr` pair. `ScanError.ended` and `.badUTF8` are outside
`ExactRowClass`, so their rows are vacuous. -/
theorem pinErrorFull_rejectOf_of_exact {doc : List Nat} {n quote : Nat} {e : ScanError}
    (h : ExactRowClass (.invalid (rejectOf quote e))) :
    pinErrorFull doc n (.invalid (rejectOf quote e)) =
      some ⟨.invalid, (bodyErr doc n e quote).1, (bodyErr doc n e quote).2⟩ := by
  cases e <;> simp [rejectOf, bodyErr, pinErrorFull, ExactRowClass] at h ⊢

/-- Given a closed ASCII well-formed span, the model's body refusal, and the
reference scan error on that span, the pin map of the reference string rejection
is the model's `(reason, offset)`. -/
theorem body_pin_of_spanOk {doc : List Nat} {n quote close : Nat}
    (hspan : StringBody.SpanOk doc n quote close)
    (hwf : StringBody.WellFormedEscapes doc quote close)
    {reason : LoadsReason} {off : Nat}
    (hbody : ModelFull.bodyVerdict doc quote close = some (reason, off))
    {e : ScanError}
    (hscan : scanCharsEnd (StringBody.docView doc n) (quote + 1) 0 = .error e)
    (hexact : ExactRowClass (.invalid (rejectOf quote e))) :
    pinErrorFull doc n (.invalid (rejectOf quote e)) =
      some ⟨.invalid, reason, off⟩ := by
  have hraw := StringBytes.spanOk_rawSpanOk hspan
  have hmap := StringBytes.model_bodyVerdict_eq_map_stringBody_of_rawSpanOk hraw
  rw [hmap] at hbody
  cases hb : StringBody.bodyVerdict doc quote close with
  | none => rw [hb] at hbody; cases hbody
  | some pr =>
      obtain ⟨r, o⟩ := pr
      rw [hb] at hbody
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbody
      obtain ⟨hr, ho⟩ := hbody
      obtain ⟨e', hscan', hr', ho'⟩ :=
        StringBody.bodyVerdict_refusal_shape hspan hwf (r := r) (off := o) hb
      have hee : e = e' := by
        rw [hscan] at hscan'
        cases hscan'
        rfl
      subst hee
      have h1 : (bodyErr doc n e quote).1 = reason := hr'.symm.trans hr
      have h2 : (bodyErr doc n e quote).2 = off := ho'.symm.trans ho
      have hp := pinErrorFull_rejectOf_of_exact (doc := doc) (n := n) (quote := quote) (e := e) hexact
      rwa [h1, h2] at hp

/-! ## Nested bad-literal offsets -/

/-- The model's written offset is the `findSome?` over its truncated view. -/
private theorem neLitRef_off_eq_findSome {q : List Nat} {nn c ln : Nat}
    (hrej : (neLitRef (LitInput.mk false q nn (literalWord c) ln)).1 = false) :
    (neLitRef (LitInput.mk false q nn (literalWord c) ln)).2.getD 0 =
      ((List.range ln).findSome?
        (fun j => if j ≥ nn ∨ q.getD j 0 ≠ litByte (literalWord c) j then some j else none)).getD ln := by
  unfold neLitRef at hrej ⊢
  cases hf : (List.range ln).findSome?
      (fun j => if j ≥ nn ∨ q.getD j 0 ≠ litByte (literalWord c) j then some j else none) with
  | some k => simp
  | none =>
      have hne : nn ≠ ln := by
        intro heq
        have hf' : List.findSome? (fun j => if ln ≤ j ∨ ¬ q[j]?.getD 0 = litByte (literalWord c) j then some j else none) (List.range ln) = none := by
          simpa [heq, List.getD_eq_getElem?_getD, ge_iff_le] using hf
        subst heq
        simp [hf'] at hrej
      simp [hf, hne]

/-- The reference's whole-document first difference is the shifted `findSome?`. -/
private theorem firstDiff_eq_shift (s : PhaseState) (c p n ln : Nat)
    (hln : (literalOf c).length = ln) :
    firstDiff s.doc n p (literalOf c) =
      p + ((List.range ln).findSome?
        (fun j => if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0
          then some j else none)).getD ln := by
  unfold firstDiff
  rw [hln]
  have hfun : (fun j => if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0
      then some (p + j) else none) =
      fun j => Option.map (fun k => p + k)
        (if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0 then some j else none) := by
    funext j
    by_cases hcnd : p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0
    · rw [if_pos hcnd, if_pos hcnd]
      rfl
    · rw [if_neg hcnd, if_neg hcnd]
      rfl
  rw [hfun, findSome_range_shift]
  cases hx : (List.range ln).findSome?
      (fun j => if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0
        then some j else none) with
  | none => simp
  | some a => simp

/-- The short keyword case: the truncated view is the scalar run of a keyword
whose reference prefix test fails. The scalar run ends either at the document
end or on a byte that is not a keyword byte, so the model's window reaches the
first difference. -/
theorem neLitRef_off_eq_firstDiff_at_short {s : PhaseState} {c p ip n ee : Nat}
    (hc : c = 0x74 ∨ c = 0x66 ∨ c = 0x6E)
    (hpip : p < ip) (hipn : ip ≤ n) (hn : n ≤ s.doc.length)
    (hp : s.doc.getD p 0 = c)
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hsc : docScalar (docU8 s.doc n) p = true)
    (hpn : p < n)
    (hRun : ee = scalarRunEnd (docU8 s.doc n) p)
    (hpre : HasPrefixB (StringBody.docView s.doc n) p
      (Zjson.ParserProof.Reference.literalBytes c) = false)
    (hee : ee = (gapEndM s p ip (ip - p)).val)
    (hrej : (neLitRef (LitInput.mk false ((s.doc.drop p).take (ee - p)) (ee - p)
        (literalWord c) (literalLenOf c))).1 = false) :
    p + (neLitRef (LitInput.mk false ((s.doc.drop p).take (ee - p)) (ee - p)
        (literalWord c) (literalLenOf c))).2.getD 0 =
      firstDiff s.doc n p (literalOf c) := by
  let ln := literalLenOf c
  let q := (s.doc.drop p).take (ee - p)
  let F : Nat → Option Nat :=
    fun j => if j ≥ ee - p ∨ q.getD j 0 ≠ litByte (literalWord c) j then some j else none
  let G : Nat → Option Nat :=
    fun j => if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0 then some j else none
  have hF : F = fun j => if j ≥ ee - p ∨ q.getD j 0 ≠ litByte (literalWord c) j then some j else none := rfl
  have hG : G = fun j => if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0 then some j else none := rfl
  have hF' : ∀ j, F j = (if j ≥ ee - p ∨ q.getD j 0 ≠ litByte (literalWord c) j then some j else none) :=
    fun j => rfl
  have hG' : ∀ j, G j = (if p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0 then some j else none) :=
    fun j => rfl
  have hrejq : (neLitRef (LitInput.mk false q (ee - p) (literalWord c) ln)).1 = false := hrej
  have hlenBS : (docU8 s.doc n).length = n := by rw [docU8_length, Nat.min_eq_left hn]
  have hp_le : p ≤ (docU8 s.doc n).length := by rw [hlenBS]; omega
  have hRle : scalarRunEnd (docU8 s.doc n) p ≤ n := by
    simpa [hlenBS] using scalarRunEnd_le (docU8 s.doc n) hp_le
  have hRge : p ≤ scalarRunEnd (docU8 s.doc n) p := scalarRunEnd_ge _ _
  have heen : ee ≤ n := by rw [hRun]; exact hRle
  have hln : (literalOf c).length = ln := Zjson.ParserProof.Reference.literalOf_length c
  have hqget : ∀ j, j < ee - p → q.getD j 0 = s.doc.getD (p + j) 0 := by
    intro j hj
    unfold q
    rw [getD_take j hj, getD_drop]
  have hPR : ∀ j, j < ee - p → j < ln → F j = G j := by
    intro j hj hej
    have hqj := hqget j hj
    have hlit : litByte (literalWord c) j = (literalOf c).getD j 0 :=
      Zjson.ParserProof.Reference.litByte_literalOf (c := c) (j := j) (by rw [hln]; exact hej)
    have hjn : p + j < n := by
      have : p + j < ee := by omega
      omega
    have hcond : (j ≥ ee - p ∨ q.getD j 0 ≠ litByte (literalWord c) j) ↔
        (p + j ≥ n ∨ s.doc.getD (p + j) 0 ≠ (literalOf c).getD j 0) := by
      constructor
      · rintro (h | h)
        · omega
        · right; rw [← hqj, ← hlit]; exact h
      · rintro (h | h)
        · omega
        · right; rw [hqj, hlit]; exact h
    by_cases hcnd : j ≥ ee - p ∨ q.getD j 0 ≠ litByte (literalWord c) j
    · rw [show F j = some j from by rw [hF' j, if_pos hcnd],
          show G j = some j from by rw [hG' j, if_pos (hcond.mp hcnd)]]
    · rw [show F j = none from by rw [hF' j, if_neg hcnd],
          show G j = none from by rw [hG' j, if_neg (fun h => hcnd (hcond.mpr h))]]
  have hoff : (neLitRef (LitInput.mk false q (ee - p) (literalWord c) ln)).2.getD 0
      = ((List.range ln).findSome? F).getD ln := by
    rw [hF]
    exact neLitRef_off_eq_findSome (q := q) (nn := ee - p) (c := c) (ln := ln) hrejq
  have hfd : firstDiff s.doc n p (literalOf c)
      = p + ((List.range ln).findSome? G).getD ln := by
    rw [hG]
    exact firstDiff_eq_shift s c p n ln hln
  have hfind : ((List.range ln).findSome? F) = ((List.range ln).findSome? G) := by
    cases hf : (List.range ln).findSome? F with
    | none =>
        have hFnone : ∀ j, j < ln → F j = none := by
          intro j hj
          exact List.findSome?_eq_none_iff.mp hf j (List.mem_range.mpr hj)
        have hle_ep : ln ≤ ee - p := by
          by_cases hlt : ee - p < ln
          · exfalso
            have hfire : F (ee - p) = some (ee - p) := by
              rw [hF' (ee - p), if_pos (Or.inl (Nat.le_refl _))]
            have hnone := hFnone (ee - p) hlt
            rw [hfire] at hnone; cases hnone
          · omega
        have hGnone : ∀ j, j < ln → G j = none := by
          intro j hj
          have hjlt : j < ee - p := by omega
          rw [← hPR j hjlt hj]
          exact hFnone j hj
        rw [List.findSome?_eq_none_iff.mpr (fun x hx => hGnone x (List.mem_range.mp hx))]
    | some k =>
        have hFshape : ∀ j, F j = some j ∨ F j = none := by
          intro j
          by_cases hcnd : j ≥ ee - p ∨ q.getD j 0 ≠ litByte (literalWord c) j
          · left; rw [hF' j, if_pos hcnd]
          · right; rw [hF' j, if_neg hcnd]
        obtain ⟨hklt, hFk, hFbefore⟩ := findSome_range_some_lt' hFshape hf
        have hk_le : k ≤ ee - p := by
          by_cases hle : k ≤ ee - p
          · exact hle
          · exfalso
            have hkgt : ee - p < k := by omega
            have hfire : F (ee - p) = some (ee - p) := by
              rw [hF' (ee - p), if_pos (Or.inl (Nat.le_refl _))]
            have hnone := hFbefore (ee - p) hkgt
            rw [hfire] at hnone; cases hnone
        have hGk : G k = some k := by
          by_cases hklt_ep : k < ee - p
          · rw [← hPR k hklt_ep hklt]; exact hFk
          · have hkeq : k = ee - p := by omega
            have hpkn : p + k = ee := by
              have heep : p ≤ ee := by rw [hRun]; exact hRge
              omega
            have hRj : scalarRunEnd (docU8 s.doc n) p = p + k := by omega
            by_cases hge : p + k ≥ n
            · rw [hG' k, if_pos (Or.inl hge)]
            · have hltn : p + k < n := by omega
              have hne : s.doc.getD (p + k) 0 ≠ (literalOf c).getD k 0 :=
                scalarRunEnd_getD_ne_literal hn hsc hpn hc (by rwa [hln]) hRj hltn
              rw [hG' k, if_pos (Or.inr hne)]
        have hGbefore : ∀ j, j < k → G j = none := by
          intro j hj
          have hjlt_ep : j < ee - p := by
            by_cases hle : j < ee - p
            · exact hle
            · exfalso
              have hge : ee - p ≤ j := by omega
              have hfire : F j = some j := by rw [hF' j, if_pos (Or.inl hge)]
              have hnone := hFbefore j hj
              rw [hfire] at hnone; cases hnone
          have hjlt : j < ln := by omega
          rw [← hPR j hjlt_ep hjlt]
          exact hFbefore j hj
        rw [findSome_range_eq_some_of_before_none' hklt hGbefore hGk]
  have hoff'' : (neLitRef (LitInput.mk false ((s.doc.drop p).take (ee - p)) (ee - p)
      (literalWord c) (literalLenOf c))).2.getD 0
      = ((List.range ln).findSome? F).getD ln := hoff
  rw [hoff'', hfind, hfd]

/-! ## The no-scalar-overrun prefix contradiction -/

/-- A reference scalar value accepted at a strict prefix of the next entry is
impossible under `NoScalarOverrun`: the token end is the next entry and the
residue byte is scalar, so the whitespace skip is the identity. -/
theorem noScalarOverrun_prefix_absurd {doc : List Nat} {n k p pvNext : Nat}
    (hns : NoScalarOverrun doc n)
    (hk : (entryArray doc n).getD k 0 = p)
    (hklt : k < (entryArray doc n).length)
    (hpn : p < n)
    (hsc : docScalar (docU8 doc n) p = true)
    (hstart : ModelFull.scalarStart (doc.getD p 0) = true)
    (hnext : pvNext = tokenEnd doc n p)
    (hscNext : docScalar (docU8 doc n) pvNext = true)
    (hlt : pvNext < (entryArray doc n).getD (k + 1) 0) : False := by
  have hpv : pvNext < n := by
    have hle := entryArray_getD_le doc n (k + 1)
    omega
  have hstart' : doc.getD p 0 = 0x74 ∨ doc.getD p 0 = 0x66 ∨ doc.getD p 0 = 0x6E ∨
      doc.getD p 0 = 0x2D ∨ (0x30 ≤ doc.getD p 0 ∧ doc.getD p 0 ≤ 0x39) := by
    have hs := hstart
    simp only [ModelFull.scalarStart, decide_eq_true_eq] at hs
    rcases hs with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hns' := hns p k (doc.getD p 0) hpn hk hklt hsc rfl hstart'
  have hself : skipFrom (bytesOf (doc.take n)) pvNext = pvNext :=
    skipFrom_eq_self_of_docScalar_bytesOf hpv hscNext
  rw [← hnext, hself] at hns'
  omega

/-! ## The root trailing-data row -/

/-- A reference value accepted at the root with a residue is the reference's
`trailingData` rejection at the whitespace skip of the residue. -/
theorem parseBytes_trailingData_of_value_done {i : EntryInput} {s : PhaseState}
    (h : CoveredPre i s) {pv : Parsed (skipFrom (refBytes i s) 0)}
    (hval : parseValue (refBytes i s) (skipFrom (refBytes i s) 0)
      Limits.default.maxDepth = .done pv)
    (htrail : skipFrom (refBytes i s) pv.next < i.base.n)
    (hbom : HasBOMB (docBytes s i.base.n) = false) :
    parseBytes Limits.default (docBytes s i.base.n) =
      .error (.invalid (.trailingData (skipFrom (refBytes i s) pv.next))) := by
  have hlen : (docBytes s i.base.n).length = i.base.n := by
    unfold Zjson.ParserProof.Agreement.docBytes
    rw [Zjson.ParserProof.Reference.bytesOf_length, List.length_take,
      Nat.min_eq_left (coveredPre_docLen h)]
  have hvalD : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth = .done pv := by
    simpa [refBytes_eq_docBytes] using hval
  unfold parseBytes
  have hnm : i.base.n ≤ Limits.default.maxInput := h.2.2.2.2.2.2.2.1
  rw [if_neg (by rw [hlen]; exact Nat.not_lt.mpr hnm)]
  rw [if_neg (by rw [hbom]; simp)]
  cases hv : parseValue (docBytes s i.base.n) (skipFrom (docBytes s i.base.n) 0)
      Limits.default.maxDepth with
  | done p =>
      rw [hv] at hvalD
      cases hvalD
      dsimp only
      rw [if_pos (by rw [hlen]; exact htrail)]
      rfl
  | fail e' =>
      rw [hv] at hvalD
      cases hvalD


#print axioms bodyVerdictAt_sentinel
#print axioms bodyOracle_of_bodySpansExact
#print axioms pinErrorFull_rejectOf_of_exact
#print axioms body_pin_of_spanOk
#print axioms neLitRef_off_eq_firstDiff_at_short
#print axioms noScalarOverrun_prefix_absurd
#print axioms parseBytes_trailingData_of_value_done
#print axioms docU8_length
#print axioms docU8_getD_eq
#print axioms docScalar_of_byte

end Zjson.ParserProof.ReferenceFull
