/-
# The reference and entry corollaries

The single pass's document verdict agrees with the reference codec on the
accepted values, and the entry point adds only the byte-order-mark refusal in
front of it.  Every theorem here is conditional on the core contracts: the
accept-side laws of the value recursion, the reference bridge, the reference's
own bounds, the leaf fast paths and the whole-document UTF-8 recheck are taken
as hypotheses and instantiated by the assembly module.
-/
import Zjson.ParserProof.ModelFused.CoreContracts
import LeanLLVM.JSON.Correct

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-- An option that is not `none` is `some v`. -/
theorem option_some_of_ne_none {o : Option Value} (h : o ≠ none) : ∃ v, o = some v := by
  cases o with
  | none => exact absurd rfl h
  | some v => exact ⟨v, rfl⟩

/-! ## The reference link -/

/-- The single pass accepts exactly the reference's valid documents that fit the
nesting limit. -/
theorem fused_vs_reference_of (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) : fused_vs_reference := by
  intro bs v
  constructor
  · intro h
    obtain ⟨hvd, hd⟩ := hSound bs v h
    exact ⟨(hDecode bs v).mpr hvd, hd⟩
  · rintro ⟨hdec, hd⟩
    refine hComplete bs v ?_ hd
    exact (valid_iff_strict bs v).mp ((hDecode bs v).mp hdec)

/-- A document the reference decodes deeper than the limit is refused by the
depth verdict, not silently accepted. -/
theorem deep_text_depth_of (hSound : FusedSound) (hText : FusedText)
    (hDecode : DecodeIff) : deep_text_depth := by
  intro bs v hdec hdeep
  have hst : StrictText bs v :=
    (valid_iff_strict bs v).mp ((hDecode bs v).mp hdec)
  rcases hText bs v hst with hok | ⟨o, ho⟩
  · obtain ⟨-, hle⟩ := hSound bs v hok
    omega
  · exact ⟨o, ho⟩

/-! ## Refusals -/

/-- Text is never refused for syntax. -/
theorem parse_invalid_no_text_of (hText : FusedText) : parse_invalid_no_text := by
  intro bs r hinv
  rintro ⟨v, hst⟩
  rcases hText bs v hst with hok | ⟨o, ho⟩
  · rw [hinv] at hok
    cases hok
  · rw [hinv] at ho
    cases ho

/-- A depth verdict refuses only documents deeper than the limit. -/
theorem parse_depth_sound_of (hComplete : FusedComplete) : parse_depth_sound := by
  intro bs o hd v hst
  by_cases hle : Value.depth v ≤ maxDepth
  · have hok := hComplete bs v hst hle
    rw [hd] at hok
    cases hok
  · omega

/-! ## Range -/

/-- `fusedParseWith` produces neither a construction failure nor an allocator
status. -/
theorem fusedParseWith_ne_buildFailed (bs : Bytes) (fuel : Nat) (v : Value) :
    fusedParseWith bs fuel ≠ .buildFailed v := by
  intro h
  simp only [fusedParseWith] at h
  split at h
  · split at h
    · unfold resolveRefusal at h
      split at h <;> cases h
    · cases h
  · unfold resolveRefusal at h
    split at h <;> cases h
  · unfold resolveDepth at h
    split at h <;> cases h
  · cases h

theorem fusedParseWith_ne_noMemory (bs : Bytes) (fuel : Nat) :
    fusedParseWith bs fuel ≠ .noMemory := by
  intro h
  simp only [fusedParseWith] at h
  split at h
  · split at h
    · unfold resolveRefusal at h
      split at h <;> cases h
    · cases h
  · unfold resolveRefusal at h
    split at h <;> cases h
  · unfold resolveDepth at h
    split at h <;> cases h
  · cases h

theorem fused_range_of : fused_range := by
  constructor
  · intro bs v h
    exact fusedParseWith_ne_buildFailed bs (docFuel bs) v (by simpa [fusedParse] using h)
  · intro bs h
    exact fusedParseWith_ne_noMemory bs (docFuel bs) (by simpa [fusedParse] using h)

/-! ## The entry point -/

theorem entry_bom_of : entry_bom := by
  intro bs h
  simp [entry, h]

theorem entry_eq_fused_of (hExact : ExactSound) (hTiny : TinySound) :
    entry_eq_fused := by
  intro bs hbom
  unfold entry
  rw [hbom]
  split
  · simp_all
  · split
    · rename_i v hv
      exact (hExact bs v hv).symm
    · split
      · rename_i v hv
        exact (hTiny bs v hv).symm
      · rfl

/-- A byte-order-marked input has no valid document: the reference refuses the
mark before it reads a value. -/
theorem not_validDocument_of_hasBOMB {bs : Bytes} {v : Value}
    (hbom : HasBOMB bs = true) : ¬ ValidDocument bs v := by
  have hpb : parseBytes
      { maxInput := bs.length, maxDepth := bs.length, maxTokens := bs.length } bs
      = .error (.invalid .byteOrderMark) := by
    simp [parseBytes, hbom]
  intro hvd
  exact (parseRef_sound
    { maxInput := bs.length, maxDepth := bs.length, maxTokens := bs.length } bs).2
    _ hpb ⟨v, hvd⟩

theorem entry_range_of (hFuel : fuel_adequate) : entry_range := by
  have hfr := fused_range_of
  constructor
  · intro bs v h
    unfold entry at h
    by_cases hbom : HasBOMB bs = true
    · rw [hbom] at h
      cases h
    · have hb : HasBOMB bs = false := by
        cases hh : HasBOMB bs with
        | false => rfl
        | true => exact absurd hh hbom
      rw [hb] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact hfr.1 bs v h
  · constructor
    · intro bs h
      unfold entry at h
      by_cases hbom : HasBOMB bs = true
      · rw [hbom] at h
        cases h
      · have hb : HasBOMB bs = false := by
          cases hh : HasBOMB bs with
          | false => rfl
          | true => exact absurd hh hbom
        rw [hb] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact hfr.2 bs h
    · intro bs h
      unfold entry at h
      by_cases hbom : HasBOMB bs = true
      · rw [hbom] at h
        cases h
      · have hb : HasBOMB bs = false := by
          cases hh : HasBOMB bs with
          | false => rfl
          | true => exact absurd hh hbom
        rw [hb] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact hFuel bs h

theorem entry_vs_reference_of (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) (hExact : ExactSound) (hTiny : TinySound) :
    entry_vs_reference := by
  have hfr := fused_vs_reference_of hSound hComplete hDecode
  have hef := entry_eq_fused_of hExact hTiny
  intro bs v
  constructor
  · intro h
    cases hb : HasBOMB bs with
    | true =>
        rw [entry_bom_of bs hb] at h
        cases h
    | false =>
        rw [hef bs hb] at h
        exact (hfr bs v).mp h
  · rintro ⟨hdec, hd⟩
    cases hb : HasBOMB bs with
    | false =>
        rw [hef bs hb]
        exact (hfr bs v).mpr ⟨hdec, hd⟩
    | true =>
        exact absurd ((hDecode bs v).mp hdec) (not_validDocument_of_hasBOMB hb)

theorem entry_not_ok_iff_of (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) (hExact : ExactSound) (hTiny : TinySound) :
    entry_not_ok_iff := by
  have hev := entry_vs_reference_of hSound hComplete hDecode hExact hTiny
  intro bs
  constructor
  · intro H
    by_cases hnone : Zjson.JsonCodec.decode bs = none
    · exact Or.inl hnone
    · right
      obtain ⟨v, hv⟩ := option_some_of_ne_none hnone
      refine ⟨v, hv, ?_⟩
      by_cases hle : Value.depth v ≤ maxDepth
      · exact absurd ((hev bs v).mpr ⟨hv, hle⟩) (H v)
      · omega
  · rintro (h | ⟨w, hw, hdeep⟩) v hok
    · obtain ⟨hdec, -⟩ := (hev bs v).mp hok
      rw [h] at hdec
      cases hdec
    · obtain ⟨hdec, hdle⟩ := (hev bs v).mp hok
      rw [hw] at hdec
      injection hdec with hvw
      subst hvw
      omega

/-! ## Concrete witnesses -/

/-- A byte-order mark is refused by the entry point. -/
theorem witness_bom :
    entry (ByteString.literal [0xEF, 0xBB, 0xBF, 0x5B, 0x5D]) =
      .invalid ⟨.byteOrderMark, 0⟩ :=
  entry_bom_of _ (by decide +kernel)

/-- `[1]` is accepted by the fused pass and decoded by the reference. -/
theorem witness_one (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) :
    Zjson.JsonCodec.decode (ByteString.literal [0x5B, 0x31, 0x5D]) =
        some (.array [.number (ByteString.literal [0x31])]) ∧
      Value.depth (.array [.number (ByteString.literal [0x31])]) ≤ maxDepth := by
  have hf : fusedParse (ByteString.literal [0x5B, 0x31, 0x5D]) =
      .ok (.array [.number (ByteString.literal [0x31])]) := by decide +kernel
  exact (fused_vs_reference_of hSound hComplete hDecode _ _).mp hf

/-- `{"a":1}` is accepted by the fused pass and decoded by the reference. -/
theorem witness_object (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) :
    Zjson.JsonCodec.decode
        (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]) =
        some (.object [([0x61], .number (ByteString.literal [0x31]))]) ∧
      Value.depth (.object [([0x61], .number (ByteString.literal [0x31]))]) ≤
        maxDepth := by
  have hf : fusedParse
      (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]) =
      .ok (.object [([0x61], .number (ByteString.literal [0x31]))]) := by
    decide +kernel
  exact (fused_vs_reference_of hSound hComplete hDecode _ _).mp hf

/-- `true` is accepted by the fused pass and decoded by the reference. -/
theorem reference_witness_true (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) :
    Zjson.JsonCodec.decode (ByteString.literal [0x74, 0x72, 0x75, 0x65]) =
        some (.bool true) ∧
      Value.depth (.bool true) ≤ maxDepth := by
  have hf : fusedParse (ByteString.literal [0x74, 0x72, 0x75, 0x65]) =
      .ok (.bool true) := by decide +kernel
  exact (fused_vs_reference_of hSound hComplete hDecode _ _).mp hf

/-- `[]` is accepted by the fused pass and decoded by the reference. -/
theorem witness_empty (hSound : FusedSound) (hComplete : FusedComplete)
    (hDecode : DecodeIff) :
    Zjson.JsonCodec.decode (ByteString.literal [0x5B, 0x5D]) =
        some (.array []) ∧
      Value.depth (.array []) ≤ maxDepth := by
  have hf : fusedParse (ByteString.literal [0x5B, 0x5D]) =
      .ok (.array []) := by decide +kernel
  exact (fused_vs_reference_of hSound hComplete hDecode _ _).mp hf

/-- A 1025-deep document, decoded by the reference, is refused by the depth
verdict. -/
theorem witness_deep (hSound : FusedSound) (hText : FusedText)
    (hDecode : DecodeIff)
    (hdec : Zjson.JsonCodec.decode (nestedDoc 1024) = some (nestedArray 1024)) :
    ∃ o : Nat, fusedParse (nestedDoc 1024) = .depthExceeded o := by
  refine deep_text_depth_of hSound hText hDecode _ _ hdec ?_
  decide +kernel

/-- The invalid document `01` has no strict text. -/
theorem witness_invalid (hText : FusedText) :
    ¬ ∃ v : Value, StrictText (ByteString.literal [0x30, 0x31]) v := by
  refine parse_invalid_no_text_of hText (ByteString.literal [0x30, 0x31])
    ⟨.badNumber, 1⟩ ?_
  decide +kernel

/-! ## Axiom report -/

#print axioms fused_vs_reference_of
#print axioms deep_text_depth_of
#print axioms parse_invalid_no_text_of
#print axioms parse_depth_sound_of
#print axioms fused_range_of
#print axioms entry_bom_of
#print axioms entry_eq_fused_of
#print axioms entry_range_of
#print axioms entry_vs_reference_of
#print axioms entry_not_ok_iff_of
#print axioms witness_bom
#print axioms witness_one
#print axioms witness_object
#print axioms reference_witness_true
#print axioms witness_empty
#print axioms witness_deep
#print axioms witness_invalid

end Zjson.ParserProof.ModelFused
