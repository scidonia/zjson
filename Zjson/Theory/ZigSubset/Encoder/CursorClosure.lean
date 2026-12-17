/-
Remaining provable cursor/encoder slices of the shipped `zigolean_dumps.zig`
surface over the M1 model.

`putBoolUnchecked` and `putNullUnchecked` share the reserved scalar room that
`putIntUnchecked` already consumes: the former stores one little-endian 64-bit
pattern (`storeWord`) and advances by four or five bytes, writing four or three
padding zero bytes that never enter the logical cursor bytes; the latter is
`storeWord32` and advances by four bytes.  `putEscape` ensures eight writable
bytes and then expands its table row lazily, advancing by the row length while
the eight-byte table store fills the reserved span.  The proofs below model
those exact store footprints and compose `setBytes_spec` / `refill_spec`.

Pins are the existing `CursorSource` slice texts and digests; the source relation
remains a pinned transcription, not a verified compiler lowering.
-/
import Zjson.Theory.ZigSubset.Encoder.CursorSource
import Zjson.Theory.ZigSubset.Encoder.EscapeSource
import Zjson.Theory.ZigSubset.Encoder.StringSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Cursor bytes after a fixed-width store whose logical output is a prefix -/

private theorem cursorBytes_after_fixed
    {m m' : Mem} {c : CursorState} {b' : BufferState}
    {bs pre written : List UInt8}
    (hbytes : CursorBytes m c bs) (hfit : c.used ≤ c.buf.cap)
    (hlen : b'.len = c.buf.len) (hcap : b'.cap = c.buf.cap)
    (hget : ∀ i, i < pre.length → written.getD i 0 = pre.getD i 0)
    (hprelen : pre.length ≤ written.length)
    (hbyte : ∀ i, i < written.length →
      BufferByte m' b' (c.used + i) = written.getD i 0 ∧
        BufferInit m' b' (c.used + i))
    (hframeB : ∀ j, j < c.used → BufferByte m' b' j = BufferByte m c.buf j)
    (hframeI : ∀ j, j < c.used → BufferInit m c.buf j → BufferInit m' b' j) :
    CursorBytes m' { buf := b', pending := c.pending + pre.length } (bs ++ pre) := by
  constructor
  · simp only [CursorState.used, List.length_append]
    rw [hlen]
    have hb := hbytes.1
    rw [CursorState.used] at hb
    omega
  · intro k hk
    simp only [CursorState.used] at hk
    rw [hlen] at hk
    have hk' : k < c.used + pre.length := by
      rw [CursorState.used]
      have hb := hbytes.1
      rw [CursorState.used] at hb
      omega
    rcases Nat.lt_or_ge k c.used with hlt | hge
    · have hbslen : k < bs.length := by rw [hbytes.1]; exact hlt
      refine ⟨?_, hframeI k hlt (hbytes.2 k hlt).2⟩
      rw [hframeB k hlt, (hbytes.2 k hlt).1]
      exact (getD_append_left (a := bs) (b := pre) hbslen).symm
    · let i := k - c.used
      have hki : k = c.used + i := by omega
      have hi : i < pre.length := by omega
      have hiw : i < written.length := Nat.lt_of_lt_of_le hi hprelen
      have hb := hbyte i hiw
      have hgei : (bs ++ pre).getD (c.used + i) 0 = pre.getD i 0 := by
        rw [show c.used = bs.length from hbytes.1.symm]
        exact getD_append_right (a := bs) (b := pre) (k := i)
      refine ⟨?_, by rw [hki]; exact hb.2⟩
      rw [hki]
      change BufferByte m' b' (c.used + i) =
        (bs ++ pre).getD (c.used + i) 0
      rw [hb.1, hget i hi, hgei]

/-! ## `putBoolUnchecked` and `putNullUnchecked` -/

def boolStorePadding (value : Bool) : List UInt8 :=
  if value then [0, 0, 0, 0] else [0, 0, 0]

def boolStoreSpan (value : Bool) : List UInt8 :=
  boolSpelling value ++ boolStorePadding value

theorem boolStoreSpan_length (value : Bool) : (boolStoreSpan value).length = 8 := by
  cases value <;> simp [boolStoreSpan, boolSpelling, boolStorePadding]

theorem boolSpelling_length (value : Bool) :
    (boolSpelling value).length = (if value then 4 else 5) := by
  cases value <;> rfl

/-- A fixed store of `written` bytes whose logical cursor head advances by
`advance` (the bytes beyond `advance` are in-span padding). -/
def storeFixedM (m : Mem) (c : CursorState) (written : List UInt8) (advance : Nat) :
    Option (Mem × CursorState) :=
  match setBytes m c.buf c.used written with
  | none => none
  | some (m', b') => some (m', { buf := b', pending := c.pending + advance })

def putBoolUncheckedM (m : Mem) (c : CursorState) (value : Bool) :
    Option (Mem × CursorState) :=
  storeFixedM m c (boolStoreSpan value) (if value then 4 else 5)

def putNullUncheckedM (m : Mem) (c : CursorState) : Option (Mem × CursorState) :=
  putUncheckedM m c nullSpelling

theorem putBoolUnchecked_spec {m : Mem} {c : CursorState} {bs : List UInt8}
    {value : Bool} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : 8 ≤ c.room)
    (h : putBoolUncheckedM m c value = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ boolSpelling value) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap ∧
      c'.used = c.used + (if value then 4 else 5) := by
  unfold putBoolUncheckedM storeFixedM at h
  cases hs : setBytes m c.buf c.used (boolStoreSpan value) with
  | none =>
      rw [hs] at h
      cases h
  | some r =>
      obtain ⟨m1, b1⟩ := r
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hm', hc'⟩ := h
      subst hm'
      subst hc'
      have hlenSpan := boolStoreSpan_length value
      have hk : ∀ i, i < (boolStoreSpan value).length → c.used + i < c.buf.cap := by
        intro i hi
        have hroom' := hroom
        simp only [CursorState.room] at hroom'
        rw [hlenSpan] at hi
        omega
      have hspec := setBytes_spec hwf hc.buffer (bufferHeapWidth_of_writable hbw) hk hs
      obtain ⟨hwf2, hlen2, hcap2, hheap2, hwell2, hbyte2, houtB2, houtI2, _⟩ := hspec
      have hbw2 : BufferHeapWritable b1 := by
        intro p hp
        apply hbw p
        rw [← hheap2]
        exact hp
      have hget : ∀ i, i < (boolSpelling value).length →
          (boolStoreSpan value).getD i 0 = (boolSpelling value).getD i 0 := by
        intro i hi
        unfold boolStoreSpan
        exact getD_append_left (a := boolSpelling value)
          (b := boolStorePadding value) hi
      have hprelen : (boolSpelling value).length ≤ (boolStoreSpan value).length := by
        unfold boolStoreSpan
        rw [List.length_append]
        omega
      have hframeB : ∀ j, j < c.used → BufferByte m1 b1 j = BufferByte m c.buf j := by
        intro j hj
        have hjcap : j < c.buf.cap := Nat.lt_of_lt_of_le hj hc.fits
        refine houtB2 j hjcap ?_
        intro i hi
        have hi' : i < 8 := by rw [← hlenSpan]; exact hi
        omega
      have hframeI : ∀ j, j < c.used → BufferInit m c.buf j → BufferInit m1 b1 j := by
        intro j hj hbi
        have hjcap : j < c.buf.cap := Nat.lt_of_lt_of_le hj hc.fits
        have hne : ∀ i, i < (boolStoreSpan value).length → j ≠ c.used + i := by
          intro i hi
          have hi' : i < 8 := by rw [← hlenSpan]; exact hi
          omega
        exact (houtI2 j hjcap hne).mpr hbi
      have hcb := cursorBytes_after_fixed (c := c) (b' := b1) (m' := m1)
        (pre := boolSpelling value) (written := boolStoreSpan value)
        hbytes hc.fits hlen2 hcap2 hget hprelen hbyte2 hframeB hframeI
      have hlenSpell := boolSpelling_length value
      rw [hlenSpell] at hcb
      have hused : CursorState.used
          ({ buf := b1, pending := c.pending + (if value then 4 else 5) } : CursorState) =
          c.used + (if value then 4 else 5) := by
        simp only [CursorState.used, hlen2]
        have hlenb := hbytes.1
        simp only [CursorState.used] at hlenb
        omega
      have hfits : CursorState.used
          ({ buf := b1, pending := c.pending + (if value then 4 else 5) } : CursorState) ≤ b1.cap := by
        rw [hused, hcap2]
        have hroom' := hroom
        simp only [CursorState.room] at hroom'
        have hadv : (if value then 4 else 5) ≤ 8 := by cases value <;> decide
        omega
      refine ⟨hwf2, ⟨hwell2, hfits⟩, hcb, hbw2, hcap2, hused⟩

theorem putNullUnchecked_spec {m : Mem} {c : CursorState} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : 4 ≤ c.room)
    (h : putNullUncheckedM m c = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ nullSpelling) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap ∧
      c'.used = c.used + 4 := by
  have hlen : nullSpelling.length ≤ c.room := by
    have : nullSpelling.length = 4 := rfl
    omega
  have h' : putUncheckedM m c nullSpelling = some (m', c') := h
  have hs := putUnchecked_spec hwf hc hbytes hbw hlen h'
  have hcb := hs.2.2.1
  have huse : c'.used = c.used + 4 := by
    have h1 := hcb.1
    have h2 := hbytes.1
    have hns : nullSpelling.length = 4 := rfl
    simp only [List.length_append, hns] at h1
    omega
  exact ⟨hs.1, hs.2.1, hcb, hs.2.2.2.1, hs.2.2.2.2, huse⟩

/-! ## `putEscape` -/

theorem rowPrefix_length (b : UInt8) : (rowPrefix b).length = rowLen b := by
  have hrowlen8 := (escape_table_spec b).1
  have hsix := rowLen_le_six b
  unfold rowPrefix
  simp only [List.length_take]
  have hle : rowLen b ≤ (sourceEscapeRow b).length := by omega
  simp [Nat.min_eq_left hle]

theorem rowPrefix_getD (b : UInt8) {i : Nat} (hi : i < (rowPrefix b).length) :
    (rowPrefix b).getD i 0 = (sourceEscapeRow b).getD i 0 := by
  have hrowlen8 := (escape_table_spec b).1
  have hsix := rowLen_le_six b
  have hlt : i < rowLen b := by
    have := hi
    rw [rowPrefix_length] at this
    exact this
  unfold rowPrefix
  have hpre : i < ((sourceEscapeRow b).take (rowLen b)).length := by
    rw [List.length_take]
    have hle : rowLen b ≤ (sourceEscapeRow b).length := by omega
    rw [Nat.min_eq_left hle]
    exact hlt
  have htake : (sourceEscapeRow b).take (rowLen b) ++
      (sourceEscapeRow b).drop (rowLen b) = sourceEscapeRow b :=
    List.take_append_drop (rowLen b) (sourceEscapeRow b)
  have hgd := congrArg (fun l : List UInt8 => l.getD i 0) htake
  rw [getD_append_left (a := (sourceEscapeRow b).take (rowLen b))
    (b := (sourceEscapeRow b).drop (rowLen b)) (k := i) hpre] at hgd
  exact hgd

/-- `if room < 8 then refill(16); p += writeEscape(p,b)` where `writeEscape`
stores the eight-byte row and advances the head by `rowLen b`. -/
def putEscapeM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (b : UInt8) : Option (Mem × CursorState) :=
  (if c.room < 8 then refillM ensure m c 16 else some (m, c)) >>= fun p1 =>
    (setBytes p1.1 p1.2.buf p1.2.used (sourceEscapeRow b)) >>= fun p2 =>
      some (p2.1, { buf := p2.2, pending := p1.2.pending + rowLen b })

theorem putEscape_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {bs : List UInt8} {b : UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + 16 < 2 ^ 64)
    (h : putEscapeM ensure m c b = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ rowPrefix b) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + rowLen b := by
  unfold putEscapeM at h
  obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, c1⟩ := r1
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  simp only [Option.some.injEq, Prod.mk.injEq] at hfin
  obtain ⟨hm', hc'⟩ := hfin
  subst hm'
  subst hc'
  have hcommon : m1.WF ∧ CursorWellFormed m1 c1 ∧ CursorBytes m1 c1 bs ∧
      BufferHeapWritable c1.buf ∧ c1.used = c.used ∧ 8 ≤ c1.room := by
    by_cases hroom : c.room < 8
    · rw [if_pos hroom] at hr1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr1
      exact ⟨h1, h2, h3, h4, h3.1.symm.trans hbytes.1, by omega⟩
    · rw [if_neg hroom] at hr1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr1)
      exact ⟨hwf, hc, hbytes, hbw, rfl, by omega⟩
  obtain ⟨hwf1, hc1, hbytes1, hbw1, hused1, hroom8⟩ := hcommon
  have hrowlen8 := (escape_table_spec b).1
  have hsix := rowLen_le_six b
  have hk : ∀ i, i < (sourceEscapeRow b).length → c1.used + i < c1.buf.cap := by
    intro i hi
    have hroom' := hroom8
    simp only [CursorState.room] at hroom'
    rw [hrowlen8] at hi
    omega
  have hspec := setBytes_spec hwf1 hc1.buffer (bufferHeapWidth_of_writable hbw1) hk hr2
  obtain ⟨hwf2, hlen2, hcap2, hheap2, hwell2, hbyte2, houtB2, houtI2, _⟩ := hspec
  have hbw2 : BufferHeapWritable b2 := by
    intro p hp
    apply hbw1 p
    rw [← hheap2]
    exact hp
  have hprelen : (rowPrefix b).length ≤ (sourceEscapeRow b).length := by
    rw [rowPrefix_length]
    omega
  have hget : ∀ i, i < (rowPrefix b).length →
      (sourceEscapeRow b).getD i 0 = (rowPrefix b).getD i 0 :=
    fun i hi => (rowPrefix_getD b hi).symm
  have hframeB : ∀ j, j < c1.used →
      BufferByte m2 b2 j = BufferByte m1 c1.buf j := by
    intro j hj
    have hjcap : j < c1.buf.cap := Nat.lt_of_lt_of_le hj hc1.fits
    refine houtB2 j hjcap ?_
    intro i hi
    omega
  have hframeI : ∀ j, j < c1.used →
      BufferInit m1 c1.buf j → BufferInit m2 b2 j := by
    intro j hj hbi
    have hjcap : j < c1.buf.cap := Nat.lt_of_lt_of_le hj hc1.fits
    have hne : ∀ i, i < (sourceEscapeRow b).length → j ≠ c1.used + i := by
      intro i hi
      omega
    exact (houtI2 j hjcap hne).mpr hbi
  have hcb := cursorBytes_after_fixed (c := c1) (b' := b2) (m' := m2)
    (pre := rowPrefix b) (written := sourceEscapeRow b)
    hbytes1 hc1.fits hlen2 hcap2 hget hprelen hbyte2 hframeB hframeI
  rw [rowPrefix_length] at hcb
  have hused : CursorState.used
      ({ buf := b2, pending := c1.pending + rowLen b } : CursorState) =
      c.used + rowLen b := by
    simp only [CursorState.used, hlen2]
    have hlenb := hbytes1.1
    simp only [CursorState.used] at hlenb
    have hu := hused1
    simp only [CursorState.used] at hu
    omega
  have hfits : CursorState.used
      ({ buf := b2, pending := c1.pending + rowLen b } : CursorState) ≤ b2.cap := by
    rw [hused, hcap2]
    have hroom' := hroom8
    simp only [CursorState.room] at hroom'
    have hsix := rowLen_le_six b
    omega
  exact ⟨hwf2, ⟨hwell2, hfits⟩, hcb, hbw2, hused⟩

/-! ## Pin-shape facts (the digest values and source occurrences are verified
out of band by `Encoder.Checks` and the slice digests) -/

theorem putBoolUnchecked_pin_shape :
    putBoolUncheckedSourceText.length > 0 ∧ putBoolUncheckedSha256.length = 64 := by
  decide

theorem putNullUnchecked_pin_shape :
    putNullUncheckedSourceText.length > 0 ∧ putNullUncheckedSha256.length = 64 := by
  decide

theorem putEscape_pin_shape :
    putEscapeSourceText.length > 0 ∧ putEscapeSha256.length = 64 := by
  decide

/-! ## Non-vacuity witnesses -/

theorem witness_putBoolUnchecked_span :
    boolStoreSpan true = [0x74, 0x72, 0x75, 0x65, 0, 0, 0, 0] ∧
    boolStoreSpan false = [0x66, 0x61, 0x6C, 0x73, 0x65, 0, 0, 0] ∧
    boolSpelling true = [0x74, 0x72, 0x75, 0x65] ∧
    boolSpelling false = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
  decide

theorem witness_putNullUnchecked_spelling :
    nullSpelling = [0x6E, 0x75, 0x6C, 0x6C] ∧ nullSpelling.length = 4 := by
  decide

#print axioms boolStoreSpan_length
#print axioms boolSpelling_length
#print axioms putBoolUnchecked_spec
#print axioms putNullUnchecked_spec
#print axioms rowPrefix_length
#print axioms rowPrefix_getD
#print axioms putEscape_spec
#print axioms putBoolUnchecked_pin_shape
#print axioms putNullUnchecked_pin_shape
#print axioms putEscape_pin_shape
#print axioms witness_putBoolUnchecked_span
#print axioms witness_putNullUnchecked_spelling

end Zjson.Theory.ZigSubset.Encoder
