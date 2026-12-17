/-
# The string-opening scan branch

For every reachable string-opening staged entry, the pinned source either finds
a closing delimiter inside the document or refuses the unterminated string. The
entry array's successor at a quote is the delimiter scan's close when that close
is inside the document; when it is the document end, both source body steps take
the `unexpectedEnd` arm rather than a failed closing-bound read.

This derives the branch from the staged entry array instead of carrying the
universal `StagedBodySpan` premise, which the lone-quote document refutes. The
remaining premises are `StagedBodyUtf8` and the explicit absence of an
unterminated read entry; the span itself is derived.
-/
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Safety.Access
import Zjson.ParserProof.Stage1.QuoteOpen
import Zjson.ParserProof.StringBody.ScanBridge
import Zjson.ReleaseFast.Public.WalkFacts

set_option autoImplicit false

open LeanLLVM LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Safety
open Zjson.ReleaseFast.Public
  (docU8_getD alignByte_docU8 isQuoteB_alignByte_of_doc
    oddRun_succ_false_of_not_backslash oddRun_add_two_false_of_backslash
    entryArray_epAt_eq_stage1 modelEpAt_eq_stage1_epAt)

namespace Zjson.ReleaseFast.Body

private theorem oddRun_false_of_entry_quote_inside {bs : List UInt8} {q : Nat}
    (hq : IsQuoteB (alignByte bs q) = true)
    (hins : (alignCarry bs q).inside = true)
    (hentry : docEntry bs q = true) :
    (alignCarry bs q).oddRun = false := by
  have hu := docEntry_quote_inside_unescaped (bs := bs) (p := q) hq hins hentry
  have hnot : ¬ (alignCarry bs q).oddRun = true := by
    intro hodd
    simp [Refinement.JsonScanSpec.isUnescapedQuote, hodd] at hu
  cases h : (alignCarry bs q).oddRun with
  | false => rfl
  | true => exact absurd h hnot

end Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Body

private theorem isBackslashB_alignByte_false_of_ne {doc : List Nat} {n j : Nat}
    (hn : n ≤ doc.length) (hj : j < n) (hb : doc.getD j 0 < 256)
    (hne : doc.getD j 0 ≠ 0x5C) :
    IsBackslashB (alignByte (docU8 doc n) j) = false := by
  rw [alignByte_docU8 hn hj]
  have hne' : UInt8.ofNat (doc.getD j 0) ≠ (0x5C : UInt8) := by
    intro h
    have h' : UInt8.ofNat (doc.getD j 0) = UInt8.ofNat 0x5C := by simpa using h
    exact hne ((Zjson.ParserProof.Reference.ofNat_eq_iff hb (by decide)).mp h')
  unfold IsBackslashB
  rw [decide_eq_false_iff_not]
  exact hne'

private def slice (doc : List Nat) (r q : Nat) : List Nat :=
  (doc.drop r).take (q - r)

private theorem slice_eq_cons {doc : List Nat} {r q : Nat}
    (hrq : r < q) (hq : q ≤ doc.length) :
    slice doc r q = doc.getD r 0 :: slice doc (r + 1) q := by
  unfold slice
  have hrd : r < doc.length := by omega
  rw [List.drop_eq_getElem_cons hrd]
  have hs : q - r = (q - (r + 1)) + 1 := by omega
  rw [hs, List.take_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrd]
  simp

private theorem bodyShape_cons_ordinary (b : Nat) (l : List Nat)
    (hb22 : b ≠ 0x22) (hb5C : b ≠ 0x5C) (hl : BodyShape l) :
    BodyShape (b :: l) := by
  cases l with
  | nil => rw [BodyShape.eq_2]; simp [hb22, hb5C, BodyShape]
  | cons x xs => rw [BodyShape.eq_3]; simp [hb22, hb5C, hl]

private theorem bodyShape_cons_backslash_cons (x : Nat) (xs : List Nat)
    (hl : BodyShape xs) : BodyShape (0x5C :: x :: xs) := by
  rw [BodyShape.eq_3]
  simp [hl]

private theorem bodyShape_slice_aux :
    ∀ d, ∀ (doc : List Nat) (n r q : Nat), q - r = d →
      q ≤ n → n ≤ doc.length →
      (∀ j, j < n → doc.getD j 0 < 256) →
      (alignCarry (docU8 doc n) r).oddRun = false →
      (∀ s, r ≤ s → s < q → docEntry (docU8 doc n) s = false) →
      (alignCarry (docU8 doc n) q).oddRun = false →
      BodyShape (slice doc r q) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro doc n r q hd hqn hlen hbytes hodd hnone hqodd
    by_cases hrq : r < q
    · have hqdl : q ≤ doc.length := Nat.le_trans hqn hlen
      have hrlen : r < doc.length := by omega
      have hbr : doc.getD r 0 < 256 := hbytes r (by omega)
      rw [slice_eq_cons hrq hqdl]
      by_cases hb22 : doc.getD r 0 = 0x22
      · exfalso
        have hqB : IsQuoteB (alignByte (docU8 doc n) r) = true := by
          rw [alignByte_docU8 hlen (by omega), hb22]
          decide
        have hisq : Refinement.JsonScanSpec.isUnescapedQuote
            (alignCarry (docU8 doc n) r) (alignByte (docU8 doc n) r) = true := by
          simp [Refinement.JsonScanSpec.isUnescapedQuote, hqB, hodd]
        have hentry_t : docEntry (docU8 doc n) r = true := by
          simp [docEntry, hisq]
        rw [hnone r (Nat.le_refl r) hrq] at hentry_t
        simp at hentry_t
      · by_cases hb5C : doc.getD r 0 = 0x5C
        · have hbs5C : IsBackslashB (alignByte (docU8 doc n) r) = true := by
            rw [alignByte_docU8 hlen (by omega), hb5C]
            decide
          have hr1lt : r + 1 < q := by
            by_cases hlt : r + 1 < q
            · exact hlt
            · exfalso
              have hqeq : q = r + 1 := by omega
              have hstep : alignCarry (docU8 doc n) (r + 1) =
                  Refinement.JsonScanSpec.classStep (alignCarry (docU8 doc n) r)
                    (alignByte (docU8 doc n) r) :=
                alignCarry_succ (docU8 doc n) (by rw [docU8_length_eq doc n hlen]; omega)
              have hodd1 : (alignCarry (docU8 doc n) (r + 1)).oddRun = true := by
                rw [hstep]
                simp [Refinement.JsonScanSpec.classStep, hbs5C, hodd]
              rw [← hqeq, hqodd] at hodd1
              simp at hodd1
          rw [slice_eq_cons (r := r + 1) (q := q) (by omega) hqdl]
          have hodd2 : (alignCarry (docU8 doc n) (r + 2)).oddRun = false :=
            oddRun_add_two_false_of_backslash (bs := docU8 doc n) (r := r)
              (by rw [docU8_length_eq doc n hlen]; omega) hodd hbs5C
          have hnone' : ∀ s, r + 2 ≤ s → s < q → docEntry (docU8 doc n) s = false :=
            fun s hs hsq => hnone s (by omega) hsq
          have hd' : q - (r + 2) < d := by omega
          rw [hb5C, show r + 1 + 1 = r + 2 from by omega]
          exact bodyShape_cons_backslash_cons (doc.getD (r + 1) 0) (slice doc (r + 2) q)
            (ih (q - (r + 2)) hd' doc n (r + 2) q rfl hqn hlen hbytes hodd2 hnone' hqodd)
        · have hbnbs : IsBackslashB (alignByte (docU8 doc n) r) = false :=
            isBackslashB_alignByte_false_of_ne hlen (by omega) hbr hb5C
          have hodd1 : (alignCarry (docU8 doc n) (r + 1)).oddRun = false :=
            oddRun_succ_false_of_not_backslash (bs := docU8 doc n) (r := r)
              (by rw [docU8_length_eq doc n hlen]; omega) hbnbs
          have hnone' : ∀ s, r + 1 ≤ s → s < q → docEntry (docU8 doc n) s = false :=
            fun s hs hsq => hnone s (by omega) hsq
          have hd' : q - (r + 1) < d := by omega
          exact bodyShape_cons_ordinary (doc.getD r 0) (slice doc (r + 1) q)
            hb22 hb5C
            (ih (q - (r + 1)) hd' doc n (r + 1) q rfl hqn hlen hbytes hodd1 hnone' hqodd)
    · have hzero : q - r = 0 := by omega
      simp [slice, hzero, BodyShape]

end Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Body

private theorem spanFrom_quote_tail (tail : List Nat) (base : Nat) :
    spanFrom (0x22 :: tail) base = some base := by
  cases tail <;> simp [spanFrom]

private theorem spanFrom_esc_cons (e : Nat) (rest1 tail : List Nat) (base : Nat) :
    spanFrom (0x5C :: e :: (rest1 ++ 0x22 :: tail)) base
      = spanFrom (rest1 ++ 0x22 :: tail) (base + 2) := by
  rw [spanFrom.eq_3]
  simp

private theorem spanFrom_ordinary_cons (b head : Nat) (rest tail : List Nat) (base : Nat)
    (hb22 : b ≠ 0x22) (hb5C : b ≠ 0x5C) :
    spanFrom (b :: head :: (rest ++ 0x22 :: tail)) base
      = spanFrom (head :: (rest ++ 0x22 :: tail)) (base + 1) := by
  rw [spanFrom.eq_3]
  simp [hb22, hb5C]

private theorem spanFrom_bodyShape_aux :
    ∀ d, ∀ body : List Nat, body.length = d →
      ∀ (tail : List Nat) (base : Nat), BodyShape body →
        spanFrom (body ++ 0x22 :: tail) base = some (base + body.length) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro body hlen tail base hshape
    cases body with
    | nil =>
        simpa using spanFrom_quote_tail tail base
    | cons b rest =>
      cases rest with
      | nil =>
          rw [BodyShape.eq_2] at hshape
          simp at hshape
          obtain ⟨hb22, hb5C, -⟩ := hshape
          change spanFrom (b :: 0x22 :: tail) base = some (base + [b].length)
          rw [spanFrom.eq_3]
          simpa [hb22, hb5C] using spanFrom_quote_tail tail (base + 1)
      | cons e es =>
          rw [BodyShape.eq_3] at hshape
          by_cases hb22 : b = 0x22
          · simp [hb22] at hshape
          · by_cases hb5C : b = 0x5C
            · simp [hb5C] at hshape
              have hlt : es.length < d := by
                have h : es.length < (b :: e :: es).length := by
                  simp only [List.length_cons]; omega
                omega
              have hrec := ih es.length hlt es rfl tail (base + 2) hshape
              simp only [List.cons_append]
              rw [hb5C, spanFrom_esc_cons e es tail base, hrec]
              simp only [Option.some.injEq, List.length_cons]
              omega
            · simp [hb22, hb5C] at hshape
              have hlt : (e :: es).length < d := by
                have h : (e :: es).length < (b :: e :: es).length := by
                  simp only [List.length_cons]; omega
                omega
              have hrec := ih (e :: es).length hlt (e :: es) rfl tail (base + 1) hshape
              simp only [List.cons_append] at hrec
              simp only [List.cons_append]
              rw [spanFrom_ordinary_cons b e es tail base hb22 hb5C, hrec]
              simp only [Option.some.injEq, List.length_cons]
              omega

end Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Body

private theorem spanFrom_bodyShape (body tail : List Nat) (base : Nat)
    (hshape : BodyShape body) :
    spanFrom (body ++ 0x22 :: tail) base = some (base + body.length) :=
  spanFrom_bodyShape_aux body.length body rfl tail base hshape

private theorem spanAt_eq_close_of_bodyShape {doc : List Nat} {n quote close : Nat}
    (hcloseQuote : doc.getD close 0 = 0x22) (hqclose : quote + 1 ≤ close)
    (hclose : close < n) (hlen : n ≤ doc.length)
    (hshape : BodyShape (bodyList doc quote close)) :
    spanAt doc n quote = some close := by
  unfold spanAt
  have htake : (doc.drop (quote + 1)).take (n - (quote + 1)) =
      (doc.take n).drop (quote + 1) :=
    (List.drop_take (l := doc) (i := quote + 1) (j := n)).symm
  have hdecomp := docView_decomp (doc := doc) (n := n) (quote := quote) (close := close)
    hqclose hclose hlen hcloseQuote
  rw [htake, hdecomp]
  have hbodyLen := bodyList_length (doc := doc) (n := n) (quote := quote) (close := close)
    hclose hlen
  have hscan := spanFrom_bodyShape (bodyList doc quote close)
    ((doc.take n).drop (close + 1)) (quote + 1) hshape
  rw [hscan, hbodyLen]
  congr 1
  omega

end Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Body

private theorem entryArray_scanBranch (doc : List Nat) (n k : Nat)
    (hdoc : doc.length = n)
    (hbytes : ∀ j, j < n → doc.getD j 0 < 256)
    (hcarry : (alignCarry (docU8 doc n)
      (Stage1.epAt (entryArray doc n) n k)).inside = false)
    (hquote : doc.getD (Stage1.epAt (entryArray doc n) n k) 0 = 0x22) :
    RawSpanOk doc n (Stage1.epAt (entryArray doc n) n k)
        (Stage1.epAt (entryArray doc n) n (k + 1)) ∨
      Stage1.epAt (entryArray doc n) n (k + 1) = n := by
  let bs := docU8 doc n
  let p := Stage1.epAt (entryArray doc n) n k
  let q := Stage1.epAt (entryArray doc n) n (k + 1)
  have hlen : n ≤ doc.length := by omega
  have hkL : k < (stage1Positions bs).length := by
    by_cases h : k < (stage1Positions bs).length
    · exact h
    · exfalso
      have hge : (stage1Positions bs).length ≤ k := Nat.le_of_not_lt h
      have hp_eq : p = n := by
        dsimp [p, bs]
        rw [entryArray_epAt_eq_stage1 doc n k hdoc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        rfl
      have hdocq : doc.getD n 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      have hquote' : doc.getD p 0 = 0x22 := by simpa [p] using hquote
      rw [hp_eq, hdocq] at hquote'
      exact absurd hquote' (by decide)
  have hp_getD : p = (stage1Positions bs).getD k n := by
    dsimp [p, bs]
    exact entryArray_epAt_eq_stage1 doc n k hdoc
  have hp_elem : p = (stage1Positions bs)[k]'hkL := by
    rw [hp_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL]
    simp
  have hp_lt : p < n := by
    rw [hp_elem]
    exact stage1Positions_docU8_lt doc n (List.getElem_mem hkL)
  have hmem : p ∈ stage1Positions bs := by
    rw [hp_elem]
    exact List.getElem_mem hkL
  have hentry : docEntry bs p = true :=
    (stage1Positions_mem_iff bs p).mp hmem |>.2
  have hquoteB : IsQuoteB (alignByte bs p) = true :=
    (isQuoteB_alignByte_of_doc hlen hp_lt (hbytes p hp_lt)).mpr hquote
  have hcarry' : (alignCarry bs p).inside = false := by
    simpa [p, bs] using hcarry
  have hp_bs : p < bs.length := by
    rw [show bs.length = n from docU8_length_eq doc n hlen]
    exact hp_lt
  have hnext := nextEntryAfter_eq_of_quoteOpen bs p hp_bs hentry hquoteB hcarry'
  have hq_eq : q = nextEntryAfter bs p := by
    dsimp [q]
    have hk8' : k + 1 < n + 8 := by
      have h : (stage1Positions bs).length ≤ n := by
        simpa [bs] using stage1Positions_docU8_length_le doc n
      omega
    rw [entryArray_epAt_eq_getD_length doc n (k + 1) hlen hk8',
      stage1Positions_succ_eq_nextEntryAfter bs k hkL, hp_elem]
  by_cases hqlt : q < n
  · left
    have hp_lt_q : p < q := by
      rw [hq_eq]
      exact hnext.1
    have hnone : ∀ j, p < j → j < q → docEntry bs j = false := by
      intro j hpj hjq
      rw [hq_eq] at hjq
      exact hnext.2.1 j hpj hjq
    have hqB : IsQuoteB (alignByte bs q) = true := by
      rw [hq_eq]
      rcases hnext.2.2 with hlen' | hinfo
      · have hqeqn : q = n := by
          rw [hq_eq, hlen']
          exact docU8_length_eq doc n hlen
        omega
      · exact hinfo.1
    have hqentry : docEntry bs q = true := by
      rw [hq_eq]
      rcases hnext.2.2 with hlen' | hinfo
      · have hqeqn : q = n := by
          rw [hq_eq, hlen']
          exact docU8_length_eq doc n hlen
        omega
      · exact hinfo.2.1
    have hqins : (alignCarry bs q).inside = true := by
      rw [hq_eq]
      rcases hnext.2.2 with hlen' | hinfo
      · have hqeqn : q = n := by
          rw [hq_eq, hlen']
          exact docU8_length_eq doc n hlen
        omega
      · exact hinfo.2.2
    have hpp : p + 1 ≤ q := by omega
    have hqn : q ≤ n := by omega
    have hoddP : (alignCarry bs (p + 1)).oddRun = false := by
      have hstep := alignCarry_succ bs hp_bs
      rw [hstep]
      simp [Refinement.JsonScanSpec.classStep, isBackslashB_false_of_quote hquoteB]
    have hnone' : ∀ s, p + 1 ≤ s → s < q → docEntry bs s = false :=
      fun s hs hsq => hnone s (by omega) hsq
    have hqodd : (alignCarry bs q).oddRun = false :=
      oddRun_false_of_entry_quote_inside hqB hqins hqentry
    have hslice := bodyShape_slice_aux (q - (p + 1)) doc n (p + 1) q rfl hqn hlen
      hbytes hoddP hnone' hqodd
    have hshape : BodyShape (bodyList doc p q) := by
      simpa [slice, bodyList] using hslice
    have hcloseQuote : doc.getD q 0 = 0x22 :=
      (isQuoteB_alignByte_of_doc hlen hqlt (hbytes q hqlt)).mp hqB
    have hspan := spanAt_eq_close_of_bodyShape hcloseQuote hpp hqlt hlen hshape
    exact ⟨hspan, hquote, hqlt, hlen, hbytes⟩
  · right
    have hq_le : q ≤ n := by
      rw [hq_eq]
      unfold nextEntryAfter
      rw [← docU8_length_eq doc n hlen]
      exact firstEntryFrom_le bs (p + 1) (by omega)
    omega

end Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Body

/-- The derived per-entry string-span branch. At every staged entry whose byte is
the opening quote and whose classifier carry is outside a string, the entry
array's next position is either the delimiter scan's closing quote inside the
document, or the logical end, in which case both body steps refuse as
unterminated at the opening position. -/
def StagedBodySpanBranch (st : Staged) : Prop :=
  ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
    st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
    RawSpanOk st.doc st.n (StagedBodyQuote st k) (StagedBodyClose st k) ∨
      (StagedBodyClose st k = st.n ∧
        stringCoreFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
            (stagedState st) =
          invOut (stagedState st) k .unexpectedEnd (StagedBodyQuote st k) ∧
        policyBodyFull (stagedBase st) (StagedBodyQuote st k) (StagedBodyClose st k) k
            (stagedState st) =
          invOut (stagedState st) k .unexpectedEnd (StagedBodyQuote st k))

/-- No read entry is unterminated: every opening-quote read ends strictly inside
the document. This is the explicit premise left after the branch is derived; it
is read off the entry array's next slot and the logical length, not from a
supplied span. -/
def StagedNoUnterminatedRead (st : Staged) : Prop :=
  ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
    st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
    StagedBodyClose st k ≠ st.n

private theorem stringCore_unterminated {base : PhaseInput} {p close k : Nat}
    {s : PhaseState} (hclose : close = base.n) :
    stringCoreFull base p close k s = invOut s k .unexpectedEnd p := by
  simp [stringCoreFull, hclose]

private theorem policyBody_unterminated {base : PhaseInput} {p close k : Nat}
    {s : PhaseState} (hclose : close = base.n) :
    policyBodyFull base p close k s = invOut s k .unexpectedEnd p := by
  simp [policyBodyFull, hclose]

theorem stagedBodyFields {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    st.doc.length = st.n ∧ st.ep = entryArray st.doc st.n ∧
      st.ep.length = st.n + 8 ∧
      (∀ j, j < st.n → st.doc.getD j 0 < 256) := by
  refine ⟨(staged_readable hrun).docLength, staged_ep_spec hrun, ?_, ?_⟩
  · rw [staged_ep_spec hrun, entryArray_length]
  · intro j hj
    exact (staged_readable_bytes hpre hrun).1 j hj |>.2

theorem stagedBodySpanBranch {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st)) :
    StagedBodySpanBranch st := by
  intro k hk hcarry hquote
  obtain ⟨hdoc, hep, -, hbytes⟩ := stagedBodyFields hpre hrun
  have hcarryE : (alignCarry (docU8 st.doc st.n)
      (Stage1.epAt (entryArray st.doc st.n) st.n k)).inside = false := by
    simpa [StagedBodyQuote, modelEpAt_eq_stage1_epAt st k, Stage1.epAt, hep] using hcarry
  have hquoteE : st.doc.getD (Stage1.epAt (entryArray st.doc st.n) st.n k) 0 = 0x22 := by
    simpa [StagedBodyQuote, modelEpAt_eq_stage1_epAt st k, Stage1.epAt, hep] using hquote
  have hcore := entryArray_scanBranch st.doc st.n k hdoc hbytes hcarryE hquoteE
  have hp_eq : ModelFull.epAt (stagedBase st) k =
      Stage1.epAt (entryArray st.doc st.n) st.n k := by
    rw [modelEpAt_eq_stage1_epAt st k, hep]
  have hq_eq : ModelFull.epAt (stagedBase st) (k + 1) =
      Stage1.epAt (entryArray st.doc st.n) st.n (k + 1) := by
    rw [modelEpAt_eq_stage1_epAt st (k + 1), hep]
  rcases hcore with hraw | hqn
  · left
    simpa [StagedBodyQuote, StagedBodyClose, hp_eq, hq_eq] using hraw
  · right
    have hclose : StagedBodyClose st k = st.n := by
      simpa [StagedBodyClose, hq_eq] using hqn
    refine ⟨hclose, ?_, ?_⟩
    · exact stringCore_unterminated (base := stagedBase st)
        (p := StagedBodyQuote st k) (close := StagedBodyClose st k) (k := k)
        (s := stagedState st) (by simpa [stagedBase] using hclose)
    · exact policyBody_unterminated (base := stagedBase st)
        (p := StagedBodyQuote st k) (close := StagedBodyClose st k) (k := k)
        (s := stagedState st) (by simpa [stagedBase] using hclose)

theorem stagedBodySpan_of_scanBranch {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hterm : StagedNoUnterminatedRead st) :
    StagedBodySpan st := by
  refine ⟨?_⟩
  intro k hk hcarry hquote
  rcases stagedBodySpanBranch hpre hrun k hk hcarry hquote with h | ⟨hclose, -⟩
  · exact h
  · exact absurd hclose (hterm k hk hcarry hquote)

theorem stagedBodyClean_of_scanBranch {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hutf : StagedBodyUtf8 st) (hterm : StagedNoUnterminatedRead st) :
    StagedBodyClean st :=
  ⟨stagedBodySpan_of_scanBranch hpre hrun hterm, hutf⟩

theorem singleQuote_branch_unterminated {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hn : st.n = 1) (hdoc : st.doc = [0x22]) :
    StagedBodyQuote st 0 = 0 ∧ StagedBodyClose st 0 = st.n ∧
      stringCoreFull (stagedBase st) 0 (StagedBodyClose st 0) 0 (stagedState st) =
        invOut (stagedState st) 0 .unexpectedEnd 0 ∧
      policyBodyFull (stagedBase st) 0 (StagedBodyClose st 0) 0 (stagedState st) =
        invOut (stagedState st) 0 .unexpectedEnd 0 := by
  obtain ⟨-, hep, -, -⟩ := stagedBodyFields hpre hrun
  have hq0 : StagedBodyQuote st 0 = 0 := by
    unfold StagedBodyQuote
    rw [ModelFull.epAt, stagedBase, hep, hdoc, hn]
    rw [ite_eq_left (by rw [entryArray_length]; decide)]
    change (entryArray [0x22] 1).getD 0 0 = 0
    with_unfolding_all decide
  have hc1 : StagedBodyClose st 0 = st.n := by
    unfold StagedBodyClose
    rw [ModelFull.epAt, stagedBase, hep, hdoc, hn]
    rw [ite_eq_left (by rw [entryArray_length]; decide)]
    change (entryArray [0x22] 1).getD 1 0 = 1
    with_unfolding_all decide
  have hbr := stagedBodySpanBranch hpre hrun 0 (by
      rw [hep, hdoc, hn]
      rw [entryArray_length]
      decide)
    (by
      rw [hq0, hdoc, hn]
      with_unfolding_all decide)
    (by
      rw [hq0, hdoc]
      with_unfolding_all decide)
  rcases hbr with hraw | h
  · exfalso
    have := hraw.2.2.1
    rw [hc1, hn] at this
    omega
  · refine ⟨hq0, hc1, ?_, ?_⟩
    · simpa [hq0, hc1] using h.2.1
    · simpa [hq0, hc1] using h.2.2

end Zjson.ReleaseFast.Body

namespace Zjson.ReleaseFast.Body

#check StagedBodySpanBranch
#check stagedBodySpanBranch
#check stagedBodySpan_of_scanBranch
#check stagedBodyClean_of_scanBranch
#check singleQuote_branch_unterminated

#print axioms stagedBodyFields
#print axioms stagedBodySpanBranch
#print axioms stagedBodySpan_of_scanBranch
#print axioms stagedBodyClean_of_scanBranch
#print axioms singleQuote_branch_unterminated

end Zjson.ReleaseFast.Body
