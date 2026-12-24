/-
# Shipped encoder carrier and CPython float linkage (parser-compatible lane)

This module exposes the encoder-side carrier facts that `Z4`'s
`ShippedEncoderRefinement` assembly can import without the conflicting
`Zjson.CPython.Options` / `Zjson.CPython.Contract` `CallResult` lanes.  It
imports only the parser-lane-compatible integration, CPython `PyJson`, pure
encoder and encoder-float modules.

Three facts are provided:

* `shippedCompactDumps` is the shipped compact dumps implementation over a
  CPython `FloatText` interface and the pure compact encoder walk
  (`Zjson.Python.Dumps.encodePyValue`); `shippedDumpsModelImplementation`
  discharges the `DumpsModelImplementation` obligations at compact options.

* `shippedFloatText` is the CPython `FloatText` interface over the pinned Ryu
  backend and primitive record: its `render` is the proved source value text
  `zigValueText t ops`, its `rfc` field is proved from the proved
  `FloatRendererSourceContract` (`zigFloatRendererSourceContract_proved`) and
  the scientific/short-form source observations, and its renderer agrees with
  the `valueText` field of `floatRenderersOf (zigRenderScientific t)
  (zigShortFormBytes ops)`.

* `shippedFloatText_source_pins` records the concrete source pins at the
  pinned full Ryu backend and `leanFloatOps` (`zigFloatSourceVersion`,
  `zigFloatSourcePath`, `zigFloatSourceSha256`, and the roundToInteger,
  writeShortFloat and keyFloatText digests), and
  `shippedEncoderCarrier_witness` records the concrete non-vacuous witness:
  renderer equality, the RFC-number obligation at `0.0`, the
  `DumpsModelImplementation` carrier and a concrete compact-dumps evaluation.

This module does not claim that the Zig byte writer refines the pure walk;
that source-level obligation is the `ShippedEncoderSourceClosure` branch
denotation lane (`Zjson.Integration.EncoderClosure`).  It also does not edit or
weaken the landed `EndToEnd`/`ShippedRefinement` interfaces.
-/
import Zjson.Integration.EndToEnd
import Zjson.Integration.PyJsonConstruction
import Zjson.CPython.PyJson
import Zjson.Python.Dumps
import Zjson.Python.DumpsLaws
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatBoundary
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSourceContract
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatSearchSource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatKeySource
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRealization
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatExternalBoundary
import Zjson.Theory.ZigSubset.Encoder.IntSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Integration

open LeanLLVM.JSON
open ByteString
open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.Encoder

/-! ## RFC-number closures for the proved float renderer bytes -/

private theorem isDigitB_iff (b : UInt8) :
    IsDigitB b = true ↔ 0x30 ≤ b ∧ b ≤ 0x39 := by
  simp [IsDigitB, Bool.and_eq_true, decide_eq_true_eq]

private theorem uint8_thirty_or_ge31 {b : UInt8} (h30 : 0x30 ≤ b) :
    b = 0x30 ∨ 0x31 ≤ b := by
  by_cases h31 : 0x31 ≤ b
  · exact Or.inr h31
  · left
    have h30n : (0x30 : UInt8).toNat ≤ b.toNat :=
      UInt8.le_iff_toNat_le.mp h30
    have h31n : ¬ ((0x31 : UInt8).toNat ≤ b.toNat) := by
      intro h
      exact h31 (UInt8.le_iff_toNat_le.mpr h)
    have h30v : (0x30 : UInt8).toNat = 48 := by decide
    have h31v : (0x31 : UInt8).toNat = 49 := by decide
    have hle : b ≤ 0x30 :=
      UInt8.le_iff_toNat_le.mpr (show b.toNat ≤ (0x30 : UInt8).toNat by omega)
    exact UInt8.le_antisymm hle h30

private theorem literal_append_bytes (a b : List UInt8) :
    ByteString.literal (a ++ b) =
      ByteString.literal a ++ ByteString.literal b := by
  apply ByteString.eq_of_toList_eq
  simp [ByteString.toList_literal, ByteString.toList_append]

private theorem literal_append_cons (a : List UInt8) (b : UInt8)
    (rest : List UInt8) :
    ByteString.literal (a ++ b :: rest) =
      ByteString.literal a ++ ByteString.cons b (ByteString.literal rest) := by
  rw [literal_append_bytes, ByteString.literal_cons]

private theorem isDigitB_decimalDigitList (m : Nat) {b : UInt8}
    (hb : b ∈ decimalDigitList m) : IsDigitB b = true := by
  obtain ⟨h1, h2⟩ :=
    Zjson.Python.DumpsLaws.S8.decimalDigitList_digit m b hb
  exact (isDigitB_iff b).mpr ⟨h1, h2⟩

private theorem digits_literal_of_nonempty : ∀ (l : List UInt8), l ≠ [] →
    (∀ b ∈ l, IsDigitB b = true) → Digits (ByteString.literal l)
  | [], hne, _ => absurd rfl hne
  | a :: t, _, hdig => by
      rw [ByteString.literal_cons]
      cases t with
      | nil => exact Digits.one (hdig a (by simp))
      | cons b u =>
          exact Digits.more (hdig a (by simp))
            (digits_literal_of_nonempty (b :: u) (by simp)
              (fun x hx => hdig x (by simp [hx])))

private theorem digits_decimalDigitList (m : Nat) :
    Digits (ByteString.literal (decimalDigitList m)) :=
  digits_literal_of_nonempty _
    (Zjson.Python.DumpsLaws.S8.decimalDigitList_ne_nil m)
    (fun b hb => isDigitB_decimalDigitList m hb)

private theorem digits0_decimalDigitList (m : Nat) :
    Digits0 (ByteString.literal (decimalDigitList m)) := by
  apply Zjson.Python.DumpsLaws.digits0_literal
  intro b hb
  exact isDigitB_decimalDigitList m hb

private theorem decimalDigitList_zero : decimalDigitList 0 = [0x30] := by
  unfold decimalDigitList
  rw [Nat.toDigits_zero 10]
  decide

private theorem intPart_decimalDigitList (m : Nat) :
    IntPart (ByteString.literal (decimalDigitList m)) := by
  by_cases hm : m = 0
  · subst hm
    rw [decimalDigitList_zero, ByteString.literal_cons]
    exact IntPart.zero
  · exact Zjson.Python.DumpsLaws.intPart_decimalDigits m hm

private theorem intPart_single_of_digit {d : UInt8}
    (hd : IsDigitB d = true) : IntPart (ByteString.literal [d]) := by
  rw [ByteString.literal_cons]
  obtain ⟨h30, h39⟩ := (isDigitB_iff d).mp hd
  rcases uint8_thirty_or_ge31 h30 with h0 | h31
  · subst h0
    exact IntPart.zero
  · exact IntPart.lead h31 h39 Digits0.nil

private theorem literal_cons_dot_append (d : UInt8) (rest : List UInt8)
    (expBytes : ByteString) :
    ByteString.literal (d :: 0x2E :: rest) ++ expBytes =
      ByteString.literal [d] ++
        (ByteString.cons 0x2E (ByteString.literal rest) ++ expBytes) := by
  apply ByteString.eq_of_toList_eq
  simp [ByteString.toList_literal, ByteString.toList_cons, ByteString.toList_append]

private theorem decimalDigitList_cons_tail (m : Nat) {d : UInt8}
    {rest : List UInt8} (h : decimalDigitList m = d :: rest) :
    IsDigitB d = true ∧ ∀ b ∈ rest, IsDigitB b = true := by
  constructor
  · exact isDigitB_decimalDigitList m (by rw [h]; simp)
  · intro b hb
    exact isDigitB_decimalDigitList m (by rw [h]; simp [hb])

private theorem numBody_keyMantissa_append (m : Nat) (expBytes : ByteString)
    (he : ExpPart expBytes) :
    NumBody (ByteString.literal (keyMantissaBody m) ++ expBytes) := by
  unfold keyMantissaBody
  cases hds : decimalDigitList m with
  | nil =>
      exact absurd hds (Zjson.Python.DumpsLaws.S8.decimalDigitList_ne_nil m)
  | cons d rest =>
      obtain ⟨hd, hrest⟩ := decimalDigitList_cons_tail m hds
      cases rest with
      | nil =>
          simp only [List.isEmpty_nil, ite_true]
          exact NumBody.exp (intPart_single_of_digit hd) he
      | cons e es =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
          have htail : Digits (ByteString.literal (e :: es)) :=
            digits_literal_of_nonempty (e :: es) (by simp)
              (fun b hb => hrest b (by simp [hb]))
          rw [literal_cons_dot_append]
          exact NumBody.fracExp (intPart_single_of_digit hd) htail he

private theorem expPart_of_sign_digits (sign : ByteString) (ds : List UInt8)
    (hs : sign = ByteString.empty ∨
      sign = ByteString.cons 0x2B ByteString.empty ∨
      sign = ByteString.cons 0x2D ByteString.empty)
    (hd : Digits (ByteString.literal ds)) :
    ExpPart (ByteString.cons 0x65 (sign ++ ByteString.literal ds)) :=
  ExpPart.mk (e := 0x65) (sign := sign) (ds := ByteString.literal ds)
    (Or.inl rfl) hs hd

private theorem expPart_pos_digits (k : Nat) :
    ExpPart (ByteString.cons 0x65 (ByteString.literal (decimalDigitList k))) := by
  have h := expPart_of_sign_digits ByteString.empty (decimalDigitList k)
    (Or.inl rfl) (digits_decimalDigitList k)
  simpa [ByteString.empty_append] using h

private theorem expPart_neg_digits (k : Nat) :
    ExpPart (ByteString.cons 0x65
      (ByteString.cons 0x2D (ByteString.literal (decimalDigitList k)))) := by
  have h := expPart_of_sign_digits (ByteString.cons 0x2D ByteString.empty)
    (decimalDigitList k) (Or.inr (Or.inr rfl)) (digits_decimalDigitList k)
  simpa [ByteString.cons_append, ByteString.empty_append] using h

private theorem rfcNumber_zigScientificSpelling
    {neg : Bool} {m : Nat} {exp : Int} {sci : List UInt8}
    (h : ZigScientificSpelling neg m exp sci) :
    RfcNumber (ByteString.literal sci) := by
  unfold ZigScientificSpelling at h
  rw [h]
  have hexpLit :
      ByteString.literal
          ((if exp < 0 then [0x2D] else []) ++ decimalDigitList exp.natAbs) =
        if exp < 0 then
          ByteString.cons 0x2D (ByteString.literal (decimalDigitList exp.natAbs))
        else
          ByteString.literal (decimalDigitList exp.natAbs) := by
    by_cases hneg : exp < 0
    · simp only [hneg, ite_true]
      rw [show [0x2D] ++ decimalDigitList exp.natAbs =
          0x2D :: decimalDigitList exp.natAbs from rfl,
        ByteString.literal_cons]
    · simp [hneg]
  have hExp : ExpPart
      (ByteString.cons 0x65 (ByteString.literal
        ((if exp < 0 then [0x2D] else []) ++ decimalDigitList exp.natAbs))) := by
    rw [hexpLit]
    by_cases hneg : exp < 0
    · simp only [hneg, ite_true]
      exact expPart_neg_digits exp.natAbs
    · simp only [hneg, ite_false]
      exact expPart_pos_digits exp.natAbs
  have hbody := numBody_keyMantissa_append m _ hExp
  have hsciSplit :
      ByteString.literal
          (keyMantissaBytes neg m ++ 0x65 ::
            ((if exp < 0 then [0x2D] else []) ++ decimalDigitList exp.natAbs)) =
        (if neg then ByteString.cons 0x2D ByteString.empty else ByteString.empty) ++
          (ByteString.literal (keyMantissaBody m) ++
            ByteString.cons 0x65 (ByteString.literal
              ((if exp < 0 then [0x2D] else []) ++ decimalDigitList exp.natAbs))) := by
    apply ByteString.eq_of_toList_eq
    cases neg <;>
      simp [keyMantissaBytes, ByteString.toList_literal, ByteString.toList_cons,
        ByteString.toList_append, ByteString.toList_empty]
  rw [hsciSplit]
  cases neg with
  | false =>
      simp only [Bool.false_eq_true, ite_false, ByteString.empty_append]
      exact RfcNumber.pos hbody
  | true =>
      simp only [ite_true]
      exact RfcNumber.neg hbody

private theorem rfcNumber_shortFormBytes (neg : Bool) (m k : Nat) :
    RfcNumber (shortFormBytes neg m k) := by
  have hEq : ByteString.literal (shortFormBytesList neg m k) =
      shortFormBytes neg m k := by
    rw [shortFormBytesList_eq, ByteString.literal_data_toList]
  rw [← hEq]
  unfold shortFormBytesList intSpelling
  simp only [decSpelling_eq_decimalDigitList]
  let tail : List UInt8 :=
    if k = 0 then [0x30] else [0x2D] ++ decimalDigitList k
  have hTailLit :
      ByteString.literal tail =
        if k = 0 then ByteString.cons 0x30 ByteString.empty
        else ByteString.cons 0x2D (ByteString.literal (decimalDigitList k)) := by
    unfold tail
    by_cases hk : k = 0
    · simp only [hk, ite_true, ByteString.literal]
      rfl
    · simp only [hk, ite_false]
      rw [show [0x2D] ++ decimalDigitList k =
          0x2D :: decimalDigitList k from rfl, ByteString.literal_cons]
  have hExp : ExpPart (ByteString.cons 0x65 (ByteString.literal tail)) := by
    rw [hTailLit]
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      have hzero : ByteString.cons 0x30 ByteString.empty =
          ByteString.literal (decimalDigitList 0) := by
        rw [decimalDigitList_zero, ByteString.literal_cons]
        rfl
      rw [hzero]
      exact expPart_pos_digits 0
    · simp only [hk, ite_false]
      exact expPart_neg_digits k
  have hNum : NumBody
      (ByteString.literal (decimalDigitList m) ++
        ByteString.cons 0x65 (ByteString.literal tail)) :=
    NumBody.exp (intPart_decimalDigitList m) hExp
  have hBodyLit : NumBody
      (ByteString.literal (decimalDigitList m ++ [0x65] ++ tail)) := by
    have hsplit : ByteString.literal (decimalDigitList m ++ [0x65] ++ tail) =
        ByteString.literal (decimalDigitList m) ++
          ByteString.cons 0x65 (ByteString.literal tail) := by
      rw [show decimalDigitList m ++ [0x65] ++ tail =
          decimalDigitList m ++ 0x65 :: tail by simp [List.append_assoc]]
      exact literal_append_cons (decimalDigitList m) 0x65 tail
    rw [hsplit]
    exact hNum
  have hRest :
      RfcNumber (ByteString.literal
        (decimalDigitList m ++ [0x65] ++ tail)) :=
    RfcNumber.pos hBodyLit
  change RfcNumber
    (ByteString.literal
      ((if neg then [0x2D] else []) ++ decimalDigitList m ++ [0x65] ++
        (if k = 0 then [0x30] else [0x2D] ++ ([] ++ decimalDigitList k))))
  rw [show (if k = 0 then [0x30] else [0x2D] ++ ([] ++ decimalDigitList k)) = tail from by
    unfold tail
    simp]
  cases neg with
  | false =>
      simp only [Bool.false_eq_true, ite_false, List.nil_append]
      exact hRest
  | true =>
      simp only [ite_true]
      rw [show [0x2D] ++ decimalDigitList m ++ [0x65] ++ tail =
          0x2D :: (decimalDigitList m ++ [0x65] ++ tail) by
        simp [List.append_assoc],
        ByteString.literal_cons]
      exact RfcNumber.neg hBodyLit

private theorem shortSearchAux_text_form : ∀ (o : ShortObs) (k fuel : Nat)
    {bytes : List UInt8},
    shortSearchAux o k fuel = .text bytes →
      ∃ neg m k', bytes = shortFormBytesList neg m k'
  | o, k, 0, _, h => by
      simp [shortSearchAux] at h
  | o, k, fuel + 1, _, h => by
      by_cases hk : k ≤ 9
      · simp only [shortSearchAux, hk] at h
        by_cases hin : (o.candidate k).inRange = true
        · simp only [hin] at h
          by_cases hrt : (o.candidate k).roundTrips = true
          · simp only [hrt] at h
            cases h
            exact ⟨o.negative, (o.candidate k).m, k, rfl⟩
          · simp only [hrt] at h
            exact shortSearchAux_text_form o (k + 1) fuel h
        · simp only [hin] at h
          exact shortSearchAux_text_form o (k + 1) fuel h
      · simp [shortSearchAux, hk] at h

private theorem writeShortFloatSource_text_form (o : ShortObs)
    {bytes : List UInt8}
    (h : writeShortFloatSource o = .text bytes) :
    ∃ neg m k, bytes = shortFormBytesList neg m k := by
  unfold writeShortFloatSource at h
  split at h
  · cases h
    exact ⟨o.negative, 0, 0, rfl⟩
  · split at h
    · simp at h
    · split at h
      · cases h
        exact ⟨o.negative, o.integerMagnitude, 0, rfl⟩
      · exact shortSearchAux_text_form o 1 9 h

private theorem rfcNumber_zigValueText
    (t : ZigRyu64Backend) (ops : FloatPrimitiveOps)
    (c : FloatRendererSourceContract t ops
      (floatRenderersOf (zigRenderScientific t) (zigShortFormBytes ops)))
    (f : Float) (hf : Float.isFinite f = true) :
    RfcNumber (zigValueText t ops f) := by
  unfold zigValueText
  cases hshort : zigShortFormBytes ops f with
  | none =>
      obtain ⟨neg, m, exp, hspell, _⟩ := c.scientific_spec f hf
      have h := rfcNumber_zigScientificSpelling hspell
      simpa [ByteString.literal_data_toList] using h
  | some bytes =>
      obtain ⟨o, _hobs, hout⟩ := c.shortForm_observation f hf
      rw [hshort] at hout
      obtain ⟨neg, m, k, hbytes⟩ := writeShortFloatSource_text_form o hout
      have hEq : bytes = shortFormBytes neg m k := by
        calc bytes = ByteString.literal bytes.data.toList :=
              (ByteString.literal_data_toList bytes).symm
          _ = ByteString.literal (shortFormBytesList neg m k) := by rw [hbytes]
          _ = shortFormBytes neg m k := by
              rw [shortFormBytesList_eq, ByteString.literal_data_toList]
      rw [hEq]
      exact rfcNumber_shortFormBytes neg m k

/-! ## The shipped CPython `FloatText` over the pinned float source -/

/-- The CPython float-text interface over a pinned Ryu backend and primitive
record.  Its renderer is the proved source value text `zigValueText`, and its
RFC-number obligation is discharged from `FloatRendererSourceContract`. -/
def shippedFloatText (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (ops : FloatPrimitiveOps) (hx3 : FloatX3CompilerBoundary ops) :
    Zjson.CPython.FloatText :=
  { render := zigValueText t ops
    rfc := fun f hf =>
      rfcNumber_zigValueText t ops
        (zigFloatRendererSourceContract_proved t ht (ops := ops) hx3) f hf }

/-- The proved float source contract at a pinned backend and primitive
record. -/
theorem shippedFloatText_contract (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (ops : FloatPrimitiveOps) (hx3 : FloatX3CompilerBoundary ops) :
    FloatRendererSourceContract t ops
      (floatRenderersOf (zigRenderScientific t) (zigShortFormBytes ops)) :=
  zigFloatRendererSourceContract_proved t ht (ops := ops) hx3

/-- The `FloatText` renderer is exactly the `valueText` field of the proved
`floatRenderersOf` record. -/
theorem shippedFloatText_render_eq_renderer (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (ops : FloatPrimitiveOps) (hx3 : FloatX3CompilerBoundary ops)
    (f : Float) :
    (shippedFloatText t ht ops hx3).render f =
      (floatRenderersOf (zigRenderScientific t) (zigShortFormBytes ops)).valueText f :=
  rfl

/-- On finite floats the `FloatText` renderer agrees with the source value-text
function of `zigFloatSourceFunctions`. -/
theorem shippedFloatText_render_eq_sourceValueText (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (ops : FloatPrimitiveOps) (hx3 : FloatX3CompilerBoundary ops)
    (f : Float) (hf : Float.isFinite f = true) :
    (shippedFloatText t ht ops hx3).render f =
      (zigFloatSourceFunctions t ops).floatValueText f := by
  have h := (shippedFloatText_contract t ht ops hx3).valueText_composition f hf
  rw [show (shippedFloatText t ht ops hx3).render f =
      (floatRenderersOf (zigRenderScientific t) (zigShortFormBytes ops)).valueText f
      from rfl]
  rw [h]
  rfl

/-- The concrete pinned full-Ryu backend and Lean primitive record. -/
def shippedFloatBackend : ZigRyu64Backend := zigRyu64FullBackend

/-- The concrete Lean primitive record for the pinned float source. -/
def shippedFloatOps : FloatPrimitiveOps := leanFloatOps

/-- The X3 boundary for the concrete Lean primitive record. -/
theorem shippedFloatX3 : FloatX3CompilerBoundary shippedFloatOps :=
  ⟨zigCompilerLoweringAssumption_mem, zigF64OperationLowering_lean⟩

/-- The concrete shipped CPython `FloatText` over the pinned full Ryu backend
and `leanFloatOps`. -/
def cpythonShippedFloatText : Zjson.CPython.FloatText :=
  shippedFloatText shippedFloatBackend (Or.inl rfl) shippedFloatOps shippedFloatX3

/-- The renderer record over the concrete pinned backend and primitives. -/
def cpythonShippedFloatRenderers : FloatRenderers :=
  floatRenderersOf (zigRenderScientific shippedFloatBackend)
    (zigShortFormBytes shippedFloatOps)

/-- Concrete renderer equality for `floatRenderersOfText`. -/
theorem floatRenderersOfText_cpythonShippedFloatText_valueText :
    (floatRenderersOfText cpythonShippedFloatText).valueText =
      cpythonShippedFloatRenderers.valueText :=
  rfl

/-! ## The shipped compact dumps implementation -/

/-- The shipped compact dumps implementation over a CPython `FloatText`
interface and the pure compact encoder walk model. -/
def shippedCompactDumps (ft : Zjson.CPython.FloatText)
    (pv : Zjson.Python.PyValue) :
    Except Zjson.Python.Dumps.DumpsError Bytes :=
  Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
    Zjson.Python.Dumps.Options.compact pv

/-- The shipped compact dumps implementation satisfies the
`DumpsModelImplementation` obligation. -/
theorem shippedDumpsModelImplementation :
    DumpsModelImplementation shippedCompactDumps :=
  ⟨fun _ _ => rfl⟩

/-- The compact option word is the empty shipped option bit pattern. -/
theorem shippedCompactOptions_bits :
    Zjson.Python.Dumps.Options.compact =
      Zjson.Python.Dumps.Options.ofBits 0 := by
  rfl

/-- A concrete compact-dumps evaluation independent of the float renderer. -/
theorem shippedCompactDumps_bool_true (ft : Zjson.CPython.FloatText) :
    shippedCompactDumps ft (.bool true) =
      .ok (ByteString.literal [0x74, 0x72, 0x75, 0x65]) := by
  have hval : Zjson.Python.Dumps.Heap.ofValue (.bool true) =
      ((⟨[Zjson.Python.Dumps.Obj.bool true]⟩ : Zjson.Python.Dumps.Heap), 0) := by
    unfold Zjson.Python.Dumps.Heap.ofValue Zjson.Python.Dumps.Heap.addValue
    dsimp only
    unfold Zjson.Python.Dumps.Heap.push
    rfl
  have hget : (⟨[Zjson.Python.Dumps.Obj.bool true]⟩ :
      Zjson.Python.Dumps.Heap).get? 0 = some (.bool true) := rfl
  have href := Zjson.Python.DumpsLaws.o1_encodeRef_bool
    (r := floatRenderersOfText ft)
    (o := Zjson.Python.Dumps.Options.compact)
    (h := (⟨[Zjson.Python.Dumps.Obj.bool true]⟩ : Zjson.Python.Dumps.Heap))
    (anc := []) (root := 0) (b := 1024) (bb := true) hget
  simp only [shippedCompactDumps, Zjson.Python.Dumps.encodePyValue, hval]
  unfold Zjson.Python.Dumps.encodeGraph
  rw [href]
  simp [Zjson.Python.Dumps.encodeScalar, Zjson.Python.Dumps.Options.compact,
    ByteString.append_empty]

/-- The compact-dumps carrier at the explicit pure encoder term used by the
Z4 `ShippedEncoderRefinement` witness (definitionally the same function as
`shippedCompactDumps`). -/
theorem shippedDumpsModelImplementation_compact :
    DumpsModelImplementation
      (fun (ft : Zjson.CPython.FloatText) (pv : Zjson.Python.PyValue) =>
        Zjson.Python.Dumps.encodePyValue (floatRenderersOfText ft)
          Zjson.Python.Dumps.Options.compact pv) :=
  shippedDumpsModelImplementation

/-- The proved float source contract at the concrete shipped backend and
primitive record. -/
theorem cpythonShippedFloatText_source_contract :
    FloatRendererSourceContract shippedFloatBackend shippedFloatOps
      cpythonShippedFloatRenderers :=
  shippedFloatText_contract shippedFloatBackend (Or.inl rfl) shippedFloatOps
    shippedFloatX3

/-- The concrete CPython renderer satisfies the RFC-number obligation on
finite floats. -/
theorem cpythonShippedFloatText_rfc (f : Float)
    (hf : Float.isFinite f = true) :
    RfcNumber (cpythonShippedFloatText.render f) :=
  cpythonShippedFloatText.rfc f hf

/-- The concrete CPython renderer is the `floatValueText` of the pinned float
source functions. -/
theorem cpythonShippedFloatText_render_eq_sourceValueText (f : Float)
    (hf : Float.isFinite f = true) :
    cpythonShippedFloatText.render f =
      (zigFloatSourceFunctions shippedFloatBackend shippedFloatOps).floatValueText f :=
  shippedFloatText_render_eq_sourceValueText shippedFloatBackend (Or.inl rfl)
    shippedFloatOps shippedFloatX3 f hf

/-- Source pins for the float renderer underlying the CPython carrier. -/
theorem shippedFloatText_source_pins (t : ZigRyu64Backend)
    (ht : t = zigRyu64FullBackend ∨ t = zigRyu64SmallBackend)
    (ops : FloatPrimitiveOps) (hx3 : FloatX3CompilerBoundary ops) :
    zigFloatSourceVersion = "0.17.1" ∧
    zigFloatSourcePath = "lib/zig/std/fmt/float.zig" ∧
    zigFloatSourceSha256 =
      "f7b3a6f4d28eceb55a0f54bef14f3fcfe0881f108711839491fbde591f4c9a2c" ∧
    zigFloatSourceSha256.length = 64 ∧
    zigFloatSourceSlices.length = 3 ∧
    roundToIntegerSha256 =
      "d72aa6b9eed5738e033095f8f2141693b511f6d1670674f17684a298f1b3a657" ∧
    writeShortFloatSha256 =
      "d4c1300c3b13c7ea5e993d9ba3e810f24b5db856d823368a3c39b4a971769a85" ∧
    keyFloatTextSha256 =
      "9e886ddeccf1808d4415dcf664d877a73a0bdfff783ff18481a902747158bf06" ∧
    (shippedFloatText t ht ops hx3).render =
      fun f => (floatRenderersOf (zigRenderScientific t)
        (zigShortFormBytes ops)).valueText f := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · decide
  · decide

/-- Non-vacuous carrier witness at the pinned full Ryu backend and
`leanFloatOps`: renderer equality, RFC-number obligation at a concrete finite
float, the compact-dumps model obligation, and a concrete compact output. -/
theorem shippedEncoderCarrier_witness :
    (cpythonShippedFloatText.render 0.0) =
      (cpythonShippedFloatRenderers.valueText 0.0) ∧
    RfcNumber (cpythonShippedFloatText.render 0.0) ∧
    DumpsModelImplementation shippedCompactDumps ∧
    shippedCompactDumps cpythonShippedFloatText (.bool true) =
      .ok (ByteString.literal [0x74, 0x72, 0x75, 0x65]) :=
  ⟨rfl,
    cpythonShippedFloatText.rfc 0.0 (by decide),
    shippedDumpsModelImplementation,
    shippedCompactDumps_bool_true cpythonShippedFloatText⟩

#print axioms rfcNumber_zigScientificSpelling
#print axioms rfcNumber_shortFormBytes
#print axioms rfcNumber_zigValueText
#print axioms shippedFloatText_contract
#print axioms shippedFloatText_render_eq_renderer
#print axioms shippedFloatText_render_eq_sourceValueText
#print axioms shippedFloatX3
#print axioms floatRenderersOfText_cpythonShippedFloatText_valueText
#print axioms shippedDumpsModelImplementation
#print axioms shippedDumpsModelImplementation_compact
#print axioms cpythonShippedFloatText_source_contract
#print axioms cpythonShippedFloatText_rfc
#print axioms cpythonShippedFloatText_render_eq_sourceValueText
#print axioms shippedCompactOptions_bits
#print axioms shippedCompactDumps_bool_true
#print axioms shippedFloatText_source_pins
#print axioms shippedEncoderCarrier_witness

end Zjson.Integration
