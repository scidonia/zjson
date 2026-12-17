/-
# Public output: adapter contract, refusal diagnostics and the conditional target

`nativeObject`, `StatusAgreesAt` and `NativeTapeOutput` fix the adapter's output
vocabulary; `decodeNativeOut` is inverted on success and on refusal; the status
agreement derives both acceptance directions, every public refusal class and the
public reason/offset pair of the invalid class; `NativeWalkOutput` composes with
`PublicSuccess` to give the reference-level contract; and
`NativeEntryContracts → publicTarget` states the target conditional on the pin's
two external assumptions. The witnesses inhabit `StatusAgreesAt` at an accepting
and at a refusing input, every `NativeTapeOutput` and `NativeWalkOutput` field at
`true`, and the success projections end to end; `NativeStatusAgrees` and the
universal `NativeEntryContracts` remain the pin's stated external assumptions and
are not instantiated.
-/
import Zjson.ReleaseFast.Public.Target
import Zjson.ReleaseFast.Boundary.Defs
import Zjson.ReleaseFast.Boundary.Witnesses
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ReferenceFull.Agreement
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.Tape
import LeanLLVM.JSON.ByteString
import LeanLLVM.JSON.Correct

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Boundary

/-! ## Adapter output, status and entry-contract vocabulary -/

/-- The pinned producer's returned object for one input at the default limits. -/
def nativeObject (bs : ByteArray) : ByteArray :=
  nativeTapeRun bs Limits.default.maxInput.toUInt64
    Limits.default.maxDepth.toUInt64 Limits.default.maxTokens.toUInt64

/-- The producer's status word agrees with the reference's decision at one input:
a zero status means the reference accepts, and any other status means it refuses. -/
def StatusAgreesAt (bs : ByteArray) (out : ByteArray) : Prop :=
  (readWord out 0 &&& 0xFF).toNat = 0 ↔
    ∃ rt : Tape, parseBytes Limits.default bs = .ok rt

/-- The status contract at the pinned producer's own object. -/
def NativeStatusAgrees (bs : ByteArray) : Prop := StatusAgreesAt bs (nativeObject bs)

/-- The adapter's output-side observation contract: the object is the 16-byte
header plus one eight-byte record per reference token, the records read in order
carry the reference's packed words, and they decode to the reference's token
list. -/
structure NativeTapeOutput (out : ByteArray) (rt : Tape) : Prop where
  extent : out.size = 16 + 8 * rt.tokens.length
  packed : (List.range rt.tokens.length).map
      (fun i => (readWord out (recordOffset i)).toNat) = packedTokens rt.tokens
  decode : (List.range rt.tokens.length).map
      (fun i => recordToken (readWord out (recordOffset i))) = rt.tokens

/-- `decodeNativeOut` past its `let` bindings. -/
private theorem decodeNativeOut_eq (l : Limits) (input out : ByteArray) :
    decodeNativeOut l input out =
      (match (readWord out 0 &&& 0xFF).toNat with
       | 0 => .ok { input := input, buffer := out, count := (out.size - 16) / 8 }
       | _ =>
           match parseBytes l input with
           | .error e => .error e
           | .ok _ =>
               .error (producerRefusal ((readWord out 0 &&& 0xFF).toNat)
                 (((readWord out 0 >>> 8) &&& 0xFF).toNat) (readWord out 8)
                 (((readWord out 0 >>> 16) &&& 0xFF).toUInt8)
                 (((readWord out 0 >>> 24) &&& 0xFF).toNat))) := rfl

/-- A zero status word takes the success branch. -/
private theorem decodeNativeOut_zero {l : Limits} {input out : ByteArray}
    (h : (readWord out 0 &&& 0xFF).toNat = 0) :
    decodeNativeOut l input out =
      .ok { input := input, buffer := out, count := (out.size - 16) / 8 } := by
  simp only [decodeNativeOut_eq, h]

/-- A nonzero status word replays the reference parse. -/
private theorem decodeNativeOut_nonzero {l : Limits} {input out : ByteArray}
    (h : (readWord out 0 &&& 0xFF).toNat ≠ 0) :
    decodeNativeOut l input out =
      (match parseBytes l input with
       | .error e => .error e
       | .ok _ =>
           .error (producerRefusal ((readWord out 0 &&& 0xFF).toNat)
             (((readWord out 0 >>> 8) &&& 0xFF).toNat) (readWord out 8)
             (((readWord out 0 >>> 16) &&& 0xFF).toUInt8)
             (((readWord out 0 >>> 24) &&& 0xFF).toNat))) := by
  rw [decodeNativeOut_eq]
  cases hpred : (readWord out 0 &&& 0xFF).toNat with
  | zero => exact absurd hpred h
  | succ k => rfl

/-! ## Decoding: success inversion -/

/-- A successful `decodeNativeOut` has a zero status word and is the caller's
input, the returned object, and `(size - 16) / 8` records. -/
theorem decodeNativeOut_ok_decompose {l : Limits} {input out : ByteArray}
    {t : NativeTape} (h : decodeNativeOut l input out = .ok t) :
    (readWord out 0 &&& 0xFF).toNat = 0 ∧
      t = { input := input, buffer := out, count := (out.size - 16) / 8 } := by
  by_cases hs : (readWord out 0 &&& 0xFF).toNat = 0
  · refine ⟨hs, ?_⟩
    have hd := decodeNativeOut_zero (l := l) (input := input) (out := out) hs
    rw [hd] at h
    injection h with ht
    exact ht.symm
  · have hd := decodeNativeOut_nonzero (l := l) (input := input) (out := out) hs
    rw [hd] at h
    cases hp : parseBytes l input with
    | ok rt => rw [hp] at h; dsimp only at h; cases h
    | error e => rw [hp] at h; dsimp only at h; cases h

/-- A zero status word decodes to the successful tape. -/
theorem decodeNativeOut_ok_of_status {l : Limits} {input out : ByteArray}
    (h : (readWord out 0 &&& 0xFF).toNat = 0) :
    decodeNativeOut l input out =
      .ok { input := input, buffer := out, count := (out.size - 16) / 8 } := by
  exact decodeNativeOut_zero h

/-! ## Decoding: refusal inversion and replay -/

/-- A nonzero status word decodes to the reference's refusal verbatim. -/
theorem decodeNativeOut_error_of_status {l : Limits} {input out : ByteArray}
    {e : ParseError} (hs : (readWord out 0 &&& 0xFF).toNat ≠ 0)
    (he : parseBytes l input = .error e) :
    decodeNativeOut l input out = .error e := by
  simp only [decodeNativeOut_nonzero hs, he]

/-- A refusing `decodeNativeOut` reports the reference's error, or — only when
the reference accepts — the producer's own header refusal. -/
theorem decodeNativeOut_error_decompose {l : Limits} {input out : ByteArray}
    {e : ParseError} (h : decodeNativeOut l input out = .error e) :
    (∃ e', parseBytes l input = .error e' ∧ e = e') ∨
      ((∃ rt : Tape, parseBytes l input = .ok rt) ∧
        e = producerRefusal ((readWord out 0 &&& 0xFF).toNat)
          (((readWord out 0 >>> 8) &&& 0xFF).toNat) (readWord out 8)
          (((readWord out 0 >>> 16) &&& 0xFF).toUInt8)
          (((readWord out 0 >>> 24) &&& 0xFF).toNat)) := by
  by_cases hs : (readWord out 0 &&& 0xFF).toNat = 0
  · have hd := decodeNativeOut_zero (l := l) (input := input) (out := out) hs
    rw [hd] at h
    cases h
  · have hd := decodeNativeOut_nonzero (l := l) (input := input) (out := out) hs
    rw [hd] at h
    cases hp : parseBytes l input with
    | ok rt =>
        rw [hp] at h
        dsimp only at h
        injection h with he
        exact Or.inr ⟨⟨rt, rfl⟩, he.symm⟩
    | error e' =>
        rw [hp] at h
        dsimp only at h
        injection h with he
        exact Or.inl ⟨e', rfl, he.symm⟩

/-! ## Both acceptance directions -/

/-- The status agreement gives the acceptance equivalence at one producer object. -/
theorem decodeOk_iff_refOk {bs out : ByteArray} (hstatus : StatusAgreesAt bs out) :
    (∃ t : NativeTape, decodeNativeOut Limits.default bs out = .ok t) ↔ refOk bs := by
  constructor
  · rintro ⟨t, hok⟩
    exact hstatus.mp (decodeNativeOut_ok_decompose hok).1
  · intro href
    unfold refOk at href
    obtain ⟨rt, hrt⟩ := href
    exact ⟨_, decodeNativeOut_ok_of_status (hstatus.mpr ⟨rt, hrt⟩)⟩

/-- The status agreement gives the acceptance equivalence at the public entry. -/
theorem nativeOk_iff_refOk {bs : ByteArray} (hstatus : NativeStatusAgrees bs) :
    nativeOk bs ↔ refOk bs := by
  simpa [nativeOk, parseBytesNativeTape, nativeObject] using
    (decodeOk_iff_refOk (bs := bs) (out := nativeObject bs)
      (hstatus : StatusAgreesAt bs (nativeObject bs)))

/-! ## Every public refusal class -/

/-- The status agreement gives the refusal equivalence at one producer object. -/
theorem decodeRefuses_iff_refRefuses {bs out : ByteArray} {e : ParseError}
    (hstatus : StatusAgreesAt bs out) :
    (decodeNativeOut Limits.default bs out = .error e) ↔ refRefuses bs e := by
  constructor
  · intro h
    unfold refRefuses
    by_cases hs : (readWord out 0 &&& 0xFF).toNat = 0
    · have hd := decodeNativeOut_zero (l := Limits.default) (input := bs) (out := out) hs
      rw [hd] at h
      cases h
    · have hd := decodeNativeOut_nonzero (l := Limits.default) (input := bs) (out := out) hs
      rw [hd] at h
      cases hp : parseBytes Limits.default bs with
      | ok rt =>
          rw [hp] at h
          exact absurd (hstatus.mpr ⟨rt, hp⟩) hs
      | error e' =>
          rw [hp] at h
          dsimp only at h
          injection h with he
          rw [he]
  · intro href
    unfold refRefuses at href
    by_cases hs : (readWord out 0 &&& 0xFF).toNat = 0
    · obtain ⟨rt, hok⟩ := hstatus.mp hs
      rw [href] at hok
      cases hok
    · exact decodeNativeOut_error_of_status hs href

/-- The status agreement gives the refusal equivalence at the public entry. -/
theorem nativeRefuses_iff_refRefuses {bs : ByteArray} {e : ParseError}
    (hstatus : NativeStatusAgrees bs) :
    nativeRefuses bs e ↔ refRefuses bs e := by
  simpa [nativeRefuses, refRefuses, parseBytesNativeTape, nativeObject] using
    (decodeRefuses_iff_refRefuses (bs := bs) (out := nativeObject bs) (e := e)
      (hstatus : StatusAgreesAt bs (nativeObject bs)))

/-- The syntax refusal class: every `Reject` constructor. -/
theorem nativeRefuses_invalid_iff {bs : ByteArray} {r : Reject}
    (hstatus : NativeStatusAgrees bs) :
    nativeRefuses bs (.invalid r) ↔ refRefuses bs (.invalid r) :=
  nativeRefuses_iff_refRefuses hstatus

/-- The over-long refusal class. -/
theorem nativeRefuses_inputTooLong_iff {bs : ByteArray}
    (hstatus : NativeStatusAgrees bs) :
    nativeRefuses bs .inputTooLong ↔ refRefuses bs .inputTooLong :=
  nativeRefuses_iff_refRefuses hstatus

/-- The depth refusal class. -/
theorem nativeRefuses_depthExceeded_iff {bs : ByteArray}
    (hstatus : NativeStatusAgrees bs) :
    nativeRefuses bs .depthExceeded ↔ refRefuses bs .depthExceeded :=
  nativeRefuses_iff_refRefuses hstatus

/-- The capacity refusal class. -/
theorem nativeRefuses_outOfCapacity_iff {bs : ByteArray}
    (hstatus : NativeStatusAgrees bs) :
    nativeRefuses bs .outOfCapacity ↔ refRefuses bs .outOfCapacity :=
  nativeRefuses_iff_refRefuses hstatus

/-- The four public refusal classes cover every `ParseError`. -/
theorem parseError_classes (e : ParseError) :
    (∃ r : Reject, e = .invalid r) ∨ e = .inputTooLong ∨ e = .depthExceeded ∨
      e = .outOfCapacity := by
  cases e with
  | invalid r => exact Or.inl ⟨r, rfl⟩
  | inputTooLong => exact Or.inr (Or.inl rfl)
  | depthExceeded => exact Or.inr (Or.inr (Or.inl rfl))
  | outOfCapacity => exact Or.inr (Or.inr (Or.inr rfl))

/-- A native refusal carries the reference's error value, and with it the
constructor, the `Reject` reason and the offset. -/
theorem nativeRefusal_carries_reference_error {bs : ByteArray} {e : ParseError}
    (hstatus : NativeStatusAgrees bs) (h : nativeRefuses bs e) :
    ∃ e', parseBytes Limits.default bs = .error e' ∧ e = e' :=
  ⟨e, (nativeRefuses_iff_refRefuses hstatus).mp h, rfl⟩

/-! ## The public refusal pair -/

/-- Every invalid refusal has a public reason and offset under the pinned map. -/
theorem invalidExposes_pinnedPair (doc : List Nat) (n : Nat) (r : Reject) :
    ∃ reason off, pinErrorFull doc n (.invalid r) = some ⟨.invalid, reason, off⟩ := by
  cases r <;> exact ⟨_, _, rfl⟩

/-- The native invalid refusal exposes the reference's reason and offset: it is
the reference's `.invalid r`, and the pinned map gives its public pair. -/
theorem nativeInvalid_exposes {bs : ByteArray} {r : Reject}
    (doc : List Nat) (n : Nat) (hstatus : NativeStatusAgrees bs)
    (h : nativeRefuses bs (.invalid r)) :
    ∃ e reason off, parseBytes Limits.default bs = .error (.invalid e) ∧
      pinErrorFull doc n (.invalid e) = some ⟨.invalid, reason, off⟩ := by
  obtain ⟨e', he, heq⟩ := nativeRefusal_carries_reference_error hstatus h
  cases heq
  obtain ⟨reason, off, hp⟩ := invalidExposes_pinnedPair doc n r
  exact ⟨r, reason, off, he, hp⟩

/-! ## The walk-level contract and the ordered packed words -/

/-- The walk-level output contract: the producer's object is the header plus one
record per walk count, its packed words are the walk's emitted tape, and its
records decode to the reference token list. -/
structure NativeWalkOutput (out : ByteArray) (st : Staged) (rt : Tape) : Prop where
  extent : out.size = 16 + 8 * (stagedWalk st).state.count
  packed : (List.range (stagedWalk st).state.count).map
      (fun i => (readWord out (recordOffset i)).toNat) = (stagedWalk st).state.tape
  decode : (List.range (stagedWalk st).state.count).map
      (fun i => recordToken (readWord out (recordOffset i))) = rt.tokens

/-- The walk-level contract and the landed success projections give the
reference-level output contract. -/
theorem nativeTapeOutput_of_walk {out : ByteArray} {st : Staged} {rt : Tape}
    (hpub : PublicSuccess st rt) (hw : NativeWalkOutput out st rt) :
    NativeTapeOutput out rt := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hw.extent, hpub.countEq]
  · have hnil : (stagedState st).tape = [] := rfl
    rw [← hpub.countEq, hw.packed, hpub.tapeEq, hnil]
    simp
  · rw [← hpub.countEq, hw.decode]

/-- On an accepting reference parse the producer's ordered words are the
reference's packed token list. -/
theorem nativeWords_eq_packedTokens {out : ByteArray} {st : Staged} {rt : Tape}
    (hpub : PublicSuccess st rt) (hw : NativeWalkOutput out st rt) :
    (List.range rt.tokens.length).map
      (fun i => (readWord out (recordOffset i)).toNat) = packedTokens rt.tokens := by
  exact (nativeTapeOutput_of_walk hpub hw).packed

/-! ## The success projections -/

/-- The success projections the public target states: the reference's input, the
caller's input, the decoded token list, the record count, and the packed extent. -/
theorem nativeSuccess_of_output {l : Limits} {input out : ByteArray}
    {t : NativeTape} {rt : Tape} (hok : decodeNativeOut l input out = .ok t)
    (href : parseBytes l input = .ok rt) (hout : NativeTapeOutput out rt) :
    rt.input = input ∧ t.input = input ∧ t.tokens = rt.tokens ∧
      t.count = rt.tokens.length ∧ t.buffer.size = 16 + 8 * t.count := by
  obtain ⟨-, ht⟩ := decodeNativeOut_ok_decompose hok
  obtain ⟨-, -, hrin, -⟩ := decodeTape_correct l input rt href
  have ht_in : t.input = input := by rw [ht]
  have ht_buf : t.buffer = out := by rw [ht]
  have ht_cnt : t.count = (out.size - 16) / 8 := by rw [ht]
  have hc : (out.size - 16) / 8 = rt.tokens.length := by
    rw [hout.extent, Nat.add_sub_cancel_left,
      Nat.mul_div_right _ (by decide : 0 < 8)]
  refine ⟨hrin, ht_in, ?_, ?_, ?_⟩
  · show (List.range t.count).map
        (fun i => recordToken (readWord t.buffer (recordOffset i))) = rt.tokens
    rw [ht_cnt, ht_buf, hc]
    exact hout.decode
  · rw [ht_cnt]
    exact hc
  · rw [ht_buf, ht_cnt, hc]
    exact hout.extent

/-- The same projections at the public entry. -/
theorem nativeSuccess_of_entry {bs : ByteArray} {t : NativeTape} {rt : Tape}
    (hok : parseBytesNativeTape Limits.default bs = .ok t)
    (href : parseBytes Limits.default bs = .ok rt)
    (hout : NativeTapeOutput (nativeObject bs) rt) :
    rt.input = bs ∧ t.input = bs ∧ t.tokens = rt.tokens ∧
      t.count = rt.tokens.length ∧ t.buffer.size = 16 + 8 * t.count := by
  have hok' : decodeNativeOut Limits.default bs (nativeObject bs) = .ok t := hok
  exact nativeSuccess_of_output (l := Limits.default) (input := bs) (out := nativeObject bs)
    hok' href hout

/-! ## The entry contracts and the conditional target -/

/-- The two adapter contracts the public target rests on. -/
structure NativeEntryContracts : Prop where
  status : ∀ bs : ByteArray, NativeStatusAgrees bs
  output : ∀ (bs : ByteArray) (rt : Tape), parseBytes Limits.default bs = .ok rt →
    NativeTapeOutput (nativeObject bs) rt

/-- The per-input public target follows from the two adapter contracts. -/
theorem publicTargetAt_of_native (h : NativeEntryContracts) (bs : ByteArray) :
    publicTargetAt bs := by
  unfold publicTargetAt
  refine ⟨?_, ?_⟩
  · intro _
    refine ⟨nativeOk_iff_refOk (h.status bs), ?_,
      fun e => nativeRefuses_iff_refRefuses (h.status bs)⟩
    intro t hok
    have hrok : refOk bs := (nativeOk_iff_refOk (h.status bs)).mp ⟨t, hok⟩
    unfold refOk at hrok
    obtain ⟨rt, href⟩ := hrok
    have hproj := nativeSuccess_of_entry (bs := bs) (t := t) (rt := rt) hok href
      (h.output bs rt href)
    exact ⟨rt, href, hproj.1, hproj.2.1, hproj.2.2.1, hproj.2.2.2.1,
      hproj.2.2.2.2⟩
  · intro hlt
    have he : parseBytes Limits.default bs = .error .inputTooLong :=
      parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    have hs : (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 := by
      intro h0
      obtain ⟨rt, hok⟩ := (h.status bs).mp h0
      rw [he] at hok
      cases hok
    exact ⟨decodeNativeOut_error_of_status hs he, he⟩

/-- The public target follows from the two adapter contracts. -/
theorem publicTarget_of_native (h : NativeEntryContracts) : publicTarget := by
  intro bs
  exact publicTargetAt_of_native h bs

/-! ## Non-vacuity witnesses -/

/-- The reference view of `true`. -/
def adapterTrueBytes : ByteArray := docBytes (stagedState stTrue) stTrue.n

/-- A zero-status success object for `true`: a 16-byte zero header and the
single packed record `kind 7, start 0, stop 4`. -/
def adapterOutTrue : ByteArray :=
  ByteString.literal
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0x07, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00]

/-- A nonzero-status object for the refusing input `tru`. -/
def adapterOutBad : ByteArray :=
  ByteString.literal
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The refusing input `tru`. -/
def adapterBadBytes : ByteArray := ByteString.literal [0x74, 0x72, 0x75]

/-- The reference tape for `true`. -/
def adapterReferenceTrue : Tape :=
  { input := adapterTrueBytes, tokens := [.bool true ⟨0, 4⟩] }

/-- The successful native tape at the concrete object: the caller's input, the
zero-status object, and the one record it carries. -/
def adapterTrueTape : NativeTape :=
  { input := adapterTrueBytes, buffer := adapterOutTrue, count := 1 }

theorem stTrue_ref_true :
    parseBytes Limits.default adapterTrueBytes = .ok adapterReferenceTrue := by
  simpa [adapterTrueBytes, adapterReferenceTrue, stTrue_docBytes] using wTrue_ref

theorem decodeOk_witness :
    decodeNativeOut Limits.default adapterTrueBytes adapterOutTrue = .ok adapterTrueTape := by
  have hs : (readWord adapterOutTrue 0 &&& 0xFF).toNat = 0 := by
    with_unfolding_all decide
  rw [decodeNativeOut_ok_of_status (l := Limits.default) hs]
  have hc : (adapterOutTrue.size - 16) / 8 = 1 := by
    with_unfolding_all decide
  rw [hc]
  rfl

theorem decodeError_witness :
    decodeNativeOut Limits.default adapterBadBytes adapterOutBad =
      .error (.invalid (.badLiteral 0 (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) := by
  have hs : (readWord adapterOutBad 0 &&& 0xFF).toNat ≠ 0 := by
    with_unfolding_all decide
  have he : parseBytes Limits.default adapterBadBytes =
      .error (.invalid (.badLiteral 0 (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) := by
    with_unfolding_all rfl
  exact decodeNativeOut_error_of_status hs he

theorem statusAgrees_witness : StatusAgreesAt adapterTrueBytes adapterOutTrue := by
  unfold StatusAgreesAt
  exact ⟨fun _ => ⟨adapterReferenceTrue, stTrue_ref_true⟩,
    fun _ => by with_unfolding_all decide⟩

theorem statusAgrees_bad : StatusAgreesAt adapterBadBytes adapterOutBad := by
  unfold StatusAgreesAt
  have href : parseBytes Limits.default adapterBadBytes =
      .error (.invalid (.badLiteral 0 (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) := by
    with_unfolding_all rfl
  constructor
  · intro h0
    have hne : (readWord adapterOutBad 0 &&& 0xFF).toNat ≠ 0 := by
      with_unfolding_all decide
    exact absurd h0 hne
  · rintro ⟨rt, hok⟩
    rw [href] at hok
    cases hok

theorem decodeOk_iff_refOk_witness :
    (∃ t : NativeTape, decodeNativeOut Limits.default adapterTrueBytes adapterOutTrue = .ok t) ↔
      refOk adapterTrueBytes :=
  decodeOk_iff_refOk statusAgrees_witness

theorem decodeRefuses_witness :
    (decodeNativeOut Limits.default adapterBadBytes adapterOutBad =
        .error (.invalid (.badLiteral 0 (ByteString.literal [0x74, 0x72, 0x75, 0x65])))) ↔
      refRefuses adapterBadBytes
        (.invalid (.badLiteral 0 (ByteString.literal [0x74, 0x72, 0x75, 0x65]))) :=
  decodeRefuses_iff_refRefuses statusAgrees_bad

theorem nativeOutput_witness : NativeTapeOutput adapterOutTrue adapterReferenceTrue := by
  refine ⟨?_, ?_, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide
  · with_unfolding_all decide

theorem publicSuccess_witness : PublicSuccess stTrue adapterReferenceTrue :=
  publicBoundary_witness.success adapterReferenceTrue stTrue_ref_true

set_option maxRecDepth 1000000 in
theorem nativeWalkOutput_witness :
    NativeWalkOutput adapterOutTrue stTrue adapterReferenceTrue := by
  have hcount : (stagedWalk stTrue).state.count = 1 := by
    first | with_unfolding_all rfl | with_unfolding_all decide
  have htape : (stagedWalk stTrue).state.tape = [7 + 4 * 2 ^ 34] := by
    first | with_unfolding_all rfl | with_unfolding_all decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hcount]
    with_unfolding_all decide
  · rw [hcount, htape]
    with_unfolding_all decide
  · rw [hcount]
    with_unfolding_all decide

theorem nativeSuccess_witness :
    adapterReferenceTrue.input = adapterTrueBytes ∧
      adapterTrueTape.input = adapterTrueBytes ∧
      adapterTrueTape.tokens = adapterReferenceTrue.tokens ∧
      adapterTrueTape.count = adapterReferenceTrue.tokens.length ∧
      adapterTrueTape.buffer.size = 16 + 8 * adapterTrueTape.count := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · with_unfolding_all decide
  · with_unfolding_all decide

theorem invalidExposes_witness :
    ∃ reason off,
      pinErrorFull [] 0 (.invalid (.badNumber 0)) = some ⟨.invalid, reason, off⟩ :=
  ⟨.badNumber, _, rfl⟩

/-! ## Axiom census -/

#print axioms decodeNativeOut_ok_decompose
#print axioms decodeNativeOut_ok_of_status
#print axioms decodeNativeOut_error_of_status
#print axioms decodeNativeOut_error_decompose
#print axioms decodeOk_iff_refOk
#print axioms nativeOk_iff_refOk
#print axioms decodeRefuses_iff_refRefuses
#print axioms nativeRefuses_iff_refRefuses
#print axioms nativeRefuses_invalid_iff
#print axioms nativeRefuses_inputTooLong_iff
#print axioms nativeRefuses_depthExceeded_iff
#print axioms nativeRefuses_outOfCapacity_iff
#print axioms parseError_classes
#print axioms nativeRefusal_carries_reference_error
#print axioms invalidExposes_pinnedPair
#print axioms nativeInvalid_exposes
#print axioms nativeTapeOutput_of_walk
#print axioms nativeWords_eq_packedTokens
#print axioms nativeSuccess_of_output
#print axioms nativeSuccess_of_entry
#print axioms publicTargetAt_of_native
#print axioms publicTarget_of_native
#print axioms stTrue_ref_true
#print axioms decodeOk_witness
#print axioms decodeError_witness
#print axioms statusAgrees_witness
#print axioms statusAgrees_bad
#print axioms decodeOk_iff_refOk_witness
#print axioms decodeRefuses_witness
#print axioms nativeOutput_witness
#print axioms publicSuccess_witness
#print axioms nativeWalkOutput_witness
#print axioms nativeSuccess_witness
#print axioms invalidExposes_witness
#print axioms decodeNativeOut_eq
#print axioms decodeNativeOut_zero
#print axioms decodeNativeOut_nonzero

end Zjson.ReleaseFast.Public
