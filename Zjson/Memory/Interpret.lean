/-
Placement interpretation of source assertions as LeanLLVM claims: the explicit
pointer codec, the source views of a heap and of a target memory at a placement,
the interpretation with its target image footprint, the locality and validity
predicates a generic proof over opaque `Assertion.holds` needs, the constructor
claim-shape and holding theorems, the star agreement under separated valid
footprints, and the framed single-byte store.
-/

import Zjson.Memory.Assertion
import Zjson.Lowering.Rel.Placement
import LeanLLVM.HeapLogic

namespace Zjson.Memory

open Zjson.Core
open Zjson.Semantics.Model (Heap Alloc)
open Zjson.Lowering.Rel (Placement Placed)
open LeanLLVM (Claim bytes star Mem readByte readBytes writeByte emptyRegion)

/-- An explicit pointer codec for one target ABI: the pointer field width in
bytes and the decoder from a field's bytes to a logical pointer. `none` means the
field was not read or did not decode, `some none` is the target's designated null
encoding, and `some (some l)` is a placed pointer. -/
structure PointerCodec where
  width : Nat
  decode : List UInt8 → Option (Option Loc)

/-- The target image of a logical footprint: `base id + offset` for each
logical byte location in the footprint. -/
def imageFootprint (p : Placement) (fp : Footprint) : Nat → Prop :=
  fun a => ∃ l, l ∈ fp ∧ p.base l.alloc + l.off = a

/-- The source byte at a logical location, present only when the allocation is
live, the offset is within its extent, and the byte is initialized. -/
def sourceByte? (h : Heap) (l : Loc) : Option UInt8 :=
  match h.lookup l.alloc with
  | none => none
  | some a =>
      if l.off < a.extent then
        match a.init l.off with
        | false => none
        | true => some (a.bytes l.off)
      else none

/-- Read `n` consecutive source bytes of one allocation, failing on the first
absent, out-of-extent, or uninitialized byte. -/
def sourceReadBytes (h : Heap) : AllocId → Nat → Nat → Option (List UInt8)
  | _, _, 0 => some []
  | id, off, n + 1 =>
      match h.lookup id with
      | none => none
      | some a =>
          if off < a.extent then
            match a.init off with
            | false => none
            | true =>
                match sourceReadBytes h id (off + 1) n with
                | none => none
                | some bs => some (a.bytes off :: bs)
          else none

/-- The source memory view of a heap under a pointer codec. -/
def sourceMemOf (codec : PointerCodec) (h : Heap) : SourceMem where
  byte := fun l => sourceByte? h l
  ptr := fun l => (sourceReadBytes h l.alloc l.off codec.width).bind codec.decode

/-- The source view of a target memory at a placement: the byte read at the
placed address, and the codec's decode of the placed field's bytes. -/
def sourceMemOfMem (codec : PointerCodec) (p : Placement) (mem : Mem) : SourceMem where
  byte := fun l => readByte mem (p.base l.alloc + l.off)
  ptr := fun l => (readBytes mem (p.base l.alloc + l.off) codec.width).bind codec.decode

/-- Source holding of an assertion by a heap, through the codec-indexed source
view. -/
def ZigHolds (codec : PointerCodec) (h : Heap) (P : Assertion) : Prop :=
  P.holds (sourceMemOf codec h)

/-- Place a source assertion's hold at a placement, as a LeanLLVM claim whose
footprint is the target image of the assertion footprint. -/
def interpret (codec : PointerCodec) (p : Placement) (P : Assertion) : Claim where
  holds := fun mem => P.holds (sourceMemOfMem codec p mem)
  foot := imageFootprint p P.fp

/-- Two claims agree on holds and on footprint. -/
def ClaimAgrees (C D : Claim) : Prop :=
  (∀ mem, C.holds mem ↔ D.holds mem) ∧ (∀ a, C.foot a ↔ D.foot a)

/-- The target claim for a byte range: every byte of the placed extent is present. -/
def presentBytes (a n : Nat) : Claim where
  holds := fun mem => ∀ k, k < n → (readByte mem (a + k)).isSome
  foot := LeanLLVM.extent a n

/-- The target claim for a pointer field: the placed field's bytes are read in
full and decode to the logical pointer, so a short or failed read and a rejected
encoding both fail it. -/
def pointerClaim (codec : PointerCodec) (a : Nat) (target : Option Loc) : Claim where
  holds := fun mem => (readBytes mem a codec.width).bind codec.decode = some target
  foot := LeanLLVM.extent a codec.width

/-- The target claim for a pure fact: no memory requirement, empty footprint. -/
def pureClaim (φ : Prop) : Claim where
  holds := fun _ => φ
  foot := emptyRegion

/-- The assertion's holds depends only on the `byte` projection over `B` and the
`ptr` projection over `W`. -/
def Depends (P : Assertion) (B W : Footprint) : Prop :=
  ∀ m m' : SourceMem,
    (∀ l, l ∈ B → m.byte l = m'.byte l) →
    (∀ l, l ∈ W → m.ptr l = m'.ptr l) →
    (P.holds m ↔ P.holds m')

/-- Every logical location of the footprint is a live, in-extent byte. -/
def FootprintValid (h : Heap) (fp : Footprint) : Prop :=
  ∀ l, l ∈ fp → ∃ a, h.lookup l.alloc = some a ∧ l.off < a.extent

/-- Every logical location of `W` starts a field window inside one allocation's
extent. -/
def WindowValid (codec : PointerCodec) (h : Heap) (W : Footprint) : Prop :=
  ∀ l, l ∈ W → ∃ a, h.lookup l.alloc = some a ∧ l.off + codec.width ≤ a.extent

/-- Byte validity on `B` and window validity on `W`. -/
def SourceValid (codec : PointerCodec) (h : Heap) (B W : Footprint) : Prop :=
  FootprintValid h B ∧ WindowValid codec h W

/-- Two source footprints have disjoint target images. -/
def ImageDisjoint (p : Placement) (fp fq : Footprint) : Prop :=
  ∀ a, imageFootprint p fp a → imageFootprint p fq a → False

/-- `fp` is a sub-footprint of `fq`. -/
def SubFootprint (fp fq : Footprint) : Prop := ∀ l, l ∈ fp → l ∈ fq

/-- Each window of width `w` based at a location of `W` stays inside `fp`. -/
def WindowWithin (w : Nat) (W fp : Footprint) : Prop :=
  ∀ l, l ∈ W → ∀ k, k < w → (⟨l.alloc, l.off + k⟩ : Loc) ∈ fp

/-! ## Image-footprint lemmas -/

theorem imageFootprint_empty (p : Placement) (a : Nat) :
    ¬ imageFootprint p Footprint.empty a := by
  rintro ⟨l, hl, -⟩
  exact Footprint.mem_empty l hl

theorem imageFootprint_union (p : Placement) (fp fq : Footprint) (a : Nat) :
    imageFootprint p (fp.union fq) a ↔
      imageFootprint p fp a ∨ imageFootprint p fq a := by
  constructor
  · rintro ⟨l, hl, hbase⟩
    rcases (Footprint.mem_union fp fq l).mp hl with hin | hin
    · exact Or.inl ⟨l, hin, hbase⟩
    · exact Or.inr ⟨l, hin, hbase⟩
  · rintro (⟨l, hl, hbase⟩ | ⟨l, hl, hbase⟩)
    · exact ⟨l, (Footprint.mem_union fp fq l).mpr (Or.inl hl), hbase⟩
    · exact ⟨l, (Footprint.mem_union fp fq l).mpr (Or.inr hl), hbase⟩

theorem imageFootprint_range (p : Placement) (id : AllocId) (off len a : Nat) :
    imageFootprint p (Footprint.range id off len) a ↔
      LeanLLVM.extent (p.base id + off) len a := by
  constructor
  · rintro ⟨l, hl, hbase⟩
    obtain ⟨hlid, hloff, hlt⟩ := Footprint.mem_range_iff.mp hl
    rw [LeanLLVM.extent_iff]
    rw [hlid] at hbase
    constructor
    · calc p.base id + off ≤ p.base id + l.off := Nat.add_le_add_left hloff (p.base id)
        _ = a := hbase
    · calc a = p.base id + l.off := hbase.symm
        _ < p.base id + (off + len) := Nat.add_lt_add_left hlt (p.base id)
        _ = p.base id + off + len := (Nat.add_assoc _ _ _).symm
  · intro hext
    obtain ⟨hlo, hhi⟩ := LeanLLVM.extent_iff.mp hext
    refine ⟨⟨id, a - p.base id⟩, ?_, ?_⟩
    · rw [Footprint.mem_range_iff]
      refine ⟨rfl, ?_, ?_⟩
      · show off ≤ a - p.base id
        omega
      · show a - p.base id < off + len
        omega
    · show p.base id + (a - p.base id) = a
      exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right (p.base id) off) hlo)

/-- A member of a contiguous range is the range's base shifted by some offset below
its length. -/
private theorem eq_range_mk {id : AllocId} {off len : Nat} {l : Loc}
    (hl : l ∈ Footprint.range id off len) :
    ∃ k, k < len ∧ l = ⟨id, off + k⟩ := by
  rcases l with ⟨alloc, o⟩
  obtain ⟨hlid, hloff, hlt⟩ := Footprint.mem_range_iff.mp hl
  dsimp only at hlid hloff hlt
  have ho : o = off + (o - off) := (Nat.add_sub_of_le hloff).symm
  refine ⟨o - off, Nat.sub_lt_left_of_lt_add hloff hlt, ?_⟩
  rw [Loc.mk.injEq]
  exact ⟨hlid, ho⟩

/-! ## Source byte and read lemmas -/

/-- The successor step of the source byte reader. -/
private theorem sourceReadBytes_succ (h : Heap) (id : AllocId) (off n : Nat) :
    sourceReadBytes h id off (n + 1) =
      match h.lookup id with
      | none => none
      | some a =>
          if off < a.extent then
            match a.init off with
            | false => none
            | true =>
                match sourceReadBytes h id (off + 1) n with
                | none => none
                | some bs => some (a.bytes off :: bs)
          else none := rfl

/-- The successor step of the target byte reader. -/
private theorem readBytes_succ (mem : Mem) (addr n : Nat) :
    readBytes mem addr (n + 1) =
      match readByte mem addr with
      | none => none
      | some b =>
          match readBytes mem (addr + 1) n with
          | none => none
          | some bs => some (b :: bs) := rfl

theorem readByte_map_range (l : List Nat) (base j : Nat) (f : Nat → UInt8)
    (hnd : l.Nodup) (hjl : j ∈ l) :
    readByte (l.map (fun k => (base + k, f k))) (base + j) = some (f j) := by
  induction l with
  | nil => simp at hjl
  | cons a rest ih =>
      simp only [List.map_cons, readByte]
      rcases List.mem_cons.mp hjl with rfl | hjl'
      · simp
      · have ha : a ∉ rest := (List.nodup_cons.mp hnd).1
        have hne : base + a ≠ base + j := by
          intro hb
          have hmem : a ∈ rest := by
            rw [show j = a from (Nat.add_left_cancel hb).symm] at hjl'
            exact hjl'
          exact ha hmem
        rw [ite_eq_right hne]
        exact ih (List.nodup_cons.mp hnd).2 hjl'

theorem sourceByte?_eq_some {h : Heap} {l : Loc} {b : UInt8} :
    sourceByte? h l = some b ↔
      ∃ a, h.lookup l.alloc = some a ∧ l.off < a.extent ∧
        a.init l.off = true ∧ a.bytes l.off = b := by
  cases hlk : h.lookup l.alloc with
  | none =>
      unfold sourceByte?
      simp [hlk]
  | some a =>
      unfold sourceByte?
      simp only [hlk]
      by_cases hlt : l.off < a.extent
      · rw [ite_eq_left hlt]
        by_cases hinit : a.init l.off = true
        · rw [hinit]
          simp only [Option.some.injEq]
          constructor
          · intro hb; exact ⟨a, rfl, hlt, hinit, hb⟩
          · rintro ⟨a', ha', hlt', hinit', hb⟩
            subst ha'
            exact hb
        · have hfalse : a.init l.off = false := by
            cases hb : a.init l.off <;> simp_all
          rw [hfalse]
          constructor
          · intro hc; cases hc
          · rintro ⟨a', ha', hlt', hinit', -⟩
            simp only [Option.some.injEq] at ha'
            subst ha'
            exact False.elim (absurd hinit' hinit)
      · rw [ite_eq_right hlt]
        constructor
        · intro hc; cases hc
        · rintro ⟨a', ha', hlt', -⟩
          simp only [Option.some.injEq] at ha'
          subst ha'
          exact False.elim (absurd hlt' hlt)

theorem sourceByte?_isSome_iff {h : Heap} {l : Loc} :
    (sourceByte? h l).isSome ↔
      ∃ a, h.lookup l.alloc = some a ∧ l.off < a.extent ∧ a.init l.off = true := by
  cases hlk : h.lookup l.alloc with
  | none =>
      unfold sourceByte?
      simp [hlk]
  | some a =>
      unfold sourceByte?
      simp only [hlk]
      by_cases hlt : l.off < a.extent
      · rw [ite_eq_left hlt]
        by_cases hinit : a.init l.off = true
        · rw [hinit]
          simp only [Option.isSome_some]
          exact ⟨fun _ => ⟨a, rfl, hlt, hinit⟩, fun _ => trivial⟩
        · have hfalse : a.init l.off = false := by
            cases hb : a.init l.off <;> simp_all
          rw [hfalse]
          simp only [Option.isSome_none]
          constructor
          · intro hc; cases hc
          · rintro ⟨a', ha', hlt', hinit'⟩
            simp only [Option.some.injEq] at ha'
            subst ha'
            exact False.elim (absurd hinit' hinit)
      · rw [ite_eq_right hlt]
        simp only [Option.isSome_none]
        constructor
        · intro hc; cases hc
        · rintro ⟨a', ha', hlt', -⟩
          simp only [Option.some.injEq] at ha'
          subst ha'
          exact False.elim (absurd hlt' hlt)

theorem sourceReadBytes_eq_readBytes {h : Heap} {p : Placement} {mem : Mem}
    (hp : Placed h p mem) {id : AllocId} {a : Alloc} (ha : h.lookup id = some a)
    {off n : Nat} (hbound : off + n ≤ a.extent) :
    sourceReadBytes h id off n = readBytes mem (p.base id + off) n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
      simp only [sourceReadBytes_succ, ha]
      have hoff : off < a.extent := by omega
      rw [ite_eq_left hoff]
      have hlive : id ∈ p.live := (hp.covers id).mpr ⟨a, ha⟩
      by_cases hinit : a.init off = true
      · have htail : sourceReadBytes h id (off + 1) n =
            readBytes mem (p.base id + (off + 1)) n :=
          ih (by omega)
        rw [hinit, htail, readBytes_succ, hp.read ha hoff hinit]
        rw [show (p.base id + off) + 1 = p.base id + (off + 1) from by omega]
      · have hfalse : a.init off = false := by
          cases hb : a.init off <;> simp_all
        rw [readBytes_succ, hp.bytes id a hlive ha off hoff, hfalse]
        simp

theorem readBytes_eq_some_of_forall {mem : Mem} {a : Nat} {bs : List UInt8}
    (h : ∀ k (hk : k < bs.length),
      readByte mem (a + k) = some (bs[k]'hk)) :
    readBytes mem a bs.length = some bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      rw [List.length_cons, readBytes_succ]
      have h0 : readByte mem a = some b := by
        have := h 0 (by simp)
        simpa using this
      rw [h0]
      have htail : readBytes mem (a + 1) bs.length = some bs := by
        refine ih (a := a + 1) ?_
        intro k hk
        have hk' : k + 1 < (b :: bs).length := by simpa using Nat.succ_lt_succ hk
        have := h (k + 1) hk'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      rw [htail]

/-! ## A satisfied field claim supplies its read and decode -/

theorem pointerField_read_success {codec : PointerCodec} {h : Heap} {id : AllocId}
    {off width : Nat} {target : Option Loc}
    (hz : ZigHolds codec h (Assertion.pointerField id off width target)) :
    ∃ bs, sourceReadBytes h id off codec.width = some bs ∧ codec.decode bs = some target := by
  have hbind : (sourceReadBytes h id off codec.width).bind codec.decode = some target := by
    simpa [ZigHolds, Assertion.pointerField, sourceMemOf] using hz
  cases hb : sourceReadBytes h id off codec.width with
  | none =>
      rw [hb] at hbind
      cases hbind
  | some bs =>
      exact ⟨bs, rfl, by rw [hb] at hbind; simpa using hbind⟩

theorem pointerClaim_read_success {codec : PointerCodec} {a : Nat} {target : Option Loc}
    {mem : Mem}
    (h : (pointerClaim codec a target).holds mem) :
    ∃ bs, readBytes mem a codec.width = some bs ∧ codec.decode bs = some target := by
  have hbind : (readBytes mem a codec.width).bind codec.decode = some target := h
  cases hb : readBytes mem a codec.width with
  | none =>
      rw [hb] at hbind
      cases hbind
  | some bs =>
      exact ⟨bs, rfl, by rw [hb] at hbind; simpa using hbind⟩

/-! ## Constructor claim agreement -/

theorem interpret_byteRange_agrees (codec : PointerCodec) (p : Placement)
    (id : AllocId) (off len : Nat) :
    ClaimAgrees (interpret codec p (Assertion.byteRange id off len))
      (presentBytes (p.base id + off) len) := by
  constructor
  · intro mem
    change (∀ k, k < len → (readByte mem (p.base id + (off + k))).isSome) ↔
      (∀ k, k < len → (readByte mem (p.base id + off + k)).isSome)
    constructor
    · intro h k hk
      have := h k hk
      rwa [show p.base id + (off + k) = p.base id + off + k from by omega] at this
    · intro h k hk
      have := h k hk
      rwa [show p.base id + off + k = p.base id + (off + k) from by omega] at this
  · intro a
    change imageFootprint p (Footprint.range id off len) a ↔
      LeanLLVM.extent (p.base id + off) len a
    exact imageFootprint_range p id off len a

theorem interpret_scalarField_agrees (codec : PointerCodec) (p : Placement)
    (id : AllocId) (off : Nat) (bs : List UInt8) :
    ClaimAgrees (interpret codec p (Assertion.scalarField id off bs))
      (bytes (p.base id + off) bs) := by
  constructor
  · intro mem
    change (∀ k (hk : k < bs.length),
        readByte mem (p.base id + (off + k)) = some (bs[k]'hk)) ↔
      (readBytes mem (p.base id + off) bs.length = some bs)
    constructor
    · intro h
      refine readBytes_eq_some_of_forall ?_
      intro k hk
      have := h k hk
      rwa [show p.base id + (off + k) = p.base id + off + k from by omega] at this
    · intro h k hk
      have hread := LeanLLVM.readByte_of_readBytes h hk
      have hgd : bs.getD k 0 = bs[k]'hk := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        rfl
      rw [hgd] at hread
      rwa [show p.base id + off + k = p.base id + (off + k) from by omega] at hread
  · intro a
    change imageFootprint p (Footprint.range id off bs.length) a ↔
      LeanLLVM.extent (p.base id + off) bs.length a
    exact imageFootprint_range p id off bs.length a

theorem interpret_pointerField_agrees (codec : PointerCodec) (p : Placement)
    (id : AllocId) (off width : Nat) (target : Option Loc)
    (hwidth : width = codec.width) :
    ClaimAgrees (interpret codec p (Assertion.pointerField id off width target))
      (pointerClaim codec (p.base id + off) target) := by
  constructor
  · intro mem
    rfl
  · intro a
    change imageFootprint p (Footprint.range id off width) a ↔
      LeanLLVM.extent (p.base id + off) codec.width a
    rw [hwidth]
    exact imageFootprint_range p id off codec.width a

theorem interpret_pure_agrees (codec : PointerCodec) (p : Placement) (φ : Prop) :
    ClaimAgrees (interpret codec p (Assertion.pure φ)) (pureClaim φ) := by
  constructor
  · intro mem
    rfl
  · intro a
    change imageFootprint p Footprint.empty a ↔ emptyRegion a
    rw [show emptyRegion a = False from rfl]
    constructor
    · intro h
      exact imageFootprint_empty p a h
    · intro h
      exact False.elim h

theorem interpret_star_agrees (codec : PointerCodec) (p : Placement)
    (P Q : Assertion) (hsrc : P.fp.Disjoint Q.fp)
    (himg : ImageDisjoint p P.fp Q.fp) :
    ClaimAgrees (interpret codec p (Assertion.star P Q))
      (LeanLLVM.star (interpret codec p P) (interpret codec p Q)) := by
  constructor
  · intro mem
    change (P.holds (sourceMemOfMem codec p mem) ∧ Q.holds (sourceMemOfMem codec p mem) ∧
        P.fp.Disjoint Q.fp) ↔
      (ImageDisjoint p P.fp Q.fp ∧
        P.holds (sourceMemOfMem codec p mem) ∧ Q.holds (sourceMemOfMem codec p mem))
    constructor
    · rintro ⟨hP, hQ, -⟩
      exact ⟨himg, hP, hQ⟩
    · rintro ⟨-, hP, hQ⟩
      exact ⟨hP, hQ, hsrc⟩
  · intro a
    change imageFootprint p (P.fp.union Q.fp) a ↔
      (imageFootprint p P.fp a ∨ imageFootprint p Q.fp a)
    exact imageFootprint_union p P.fp Q.fp a

/-! ## Locality of the supported constructors -/

theorem depends_byteRange (id : AllocId) (off len : Nat) :
    Depends (Assertion.byteRange id off len)
      (Footprint.range id off len) Footprint.empty := by
  intro m m' hb _
  unfold Assertion.byteRange
  constructor
  · intro h k hk
    have hin : (⟨id, off + k⟩ : Loc) ∈ Footprint.range id off len := by
      rw [Footprint.mem_range_iff]
      refine ⟨rfl, Nat.le_add_right off k, ?_⟩
      show off + k < off + len
      omega
    rw [← hb _ hin]
    exact h k hk
  · intro h k hk
    have hin : (⟨id, off + k⟩ : Loc) ∈ Footprint.range id off len := by
      rw [Footprint.mem_range_iff]
      refine ⟨rfl, Nat.le_add_right off k, ?_⟩
      show off + k < off + len
      omega
    rw [hb _ hin]
    exact h k hk

theorem depends_scalarField (id : AllocId) (off : Nat) (bs : List UInt8) :
    Depends (Assertion.scalarField id off bs)
      (Footprint.range id off bs.length) Footprint.empty := by
  intro m m' hb _
  unfold Assertion.scalarField
  constructor
  · intro h k hk
    have hin : (⟨id, off + k⟩ : Loc) ∈ Footprint.range id off bs.length := by
      rw [Footprint.mem_range_iff]
      refine ⟨rfl, Nat.le_add_right off k, ?_⟩
      show off + k < off + bs.length
      omega
    rw [← hb _ hin]
    exact h k hk
  · intro h k hk
    have hin : (⟨id, off + k⟩ : Loc) ∈ Footprint.range id off bs.length := by
      rw [Footprint.mem_range_iff]
      refine ⟨rfl, Nat.le_add_right off k, ?_⟩
      show off + k < off + bs.length
      omega
    rw [hb _ hin]
    exact h k hk

theorem depends_pointerField (id : AllocId) (off width : Nat) (target : Option Loc) :
    Depends (Assertion.pointerField id off width target)
      Footprint.empty (Footprint.range id off 1) := by
  intro m m' _ hw
  change m.ptr ⟨id, off⟩ = some target ↔ m'.ptr ⟨id, off⟩ = some target
  constructor
  · intro h
    have hin : (⟨id, off⟩ : Loc) ∈ Footprint.range id off 1 := by
      rw [Footprint.mem_range_iff]
      refine ⟨rfl, Nat.le_refl off, ?_⟩
      show off < off + 1
      omega
    rw [← hw _ hin]
    exact h
  · intro h
    have hin : (⟨id, off⟩ : Loc) ∈ Footprint.range id off 1 := by
      rw [Footprint.mem_range_iff]
      refine ⟨rfl, Nat.le_refl off, ?_⟩
      show off < off + 1
      omega
    rw [hw _ hin]
    exact h

theorem depends_pure (φ : Prop) :
    Depends (Assertion.pure φ) Footprint.empty Footprint.empty := by
  intro m m' _ _
  unfold Assertion.pure
  exact Iff.rfl

theorem depends_star {P Q : Assertion} {Bp Wp Bq Wq : Footprint}
    (hp : Depends P Bp Wp) (hq : Depends Q Bq Wq) :
    Depends (Assertion.star P Q) (Bp.union Bq) (Wp.union Wq) := by
  intro m m' hb hw
  unfold Assertion.star
  constructor
  · rintro ⟨hP, hQ, hd⟩
    refine ⟨?_, ?_, hd⟩
    · exact (hp m m' (fun l hl => hb l ((Footprint.mem_union Bp Bq l).mpr (Or.inl hl)))
        (fun l hl => hw l ((Footprint.mem_union Wp Wq l).mpr (Or.inl hl)))).mp hP
    · exact (hq m m' (fun l hl => hb l ((Footprint.mem_union Bp Bq l).mpr (Or.inr hl)))
        (fun l hl => hw l ((Footprint.mem_union Wp Wq l).mpr (Or.inr hl)))).mp hQ
  · rintro ⟨hP, hQ, hd⟩
    refine ⟨?_, ?_, hd⟩
    · exact (hp m m' (fun l hl => hb l ((Footprint.mem_union Bp Bq l).mpr (Or.inl hl)))
        (fun l hl => hw l ((Footprint.mem_union Wp Wq l).mpr (Or.inl hl)))).mpr hP
    · exact (hq m m' (fun l hl => hb l ((Footprint.mem_union Bp Bq l).mpr (Or.inr hl)))
        (fun l hl => hw l ((Footprint.mem_union Wp Wq l).mpr (Or.inr hl)))).mpr hQ

/-! ## Placed and ZigHolds imply the interpreted claim holds -/

theorem interpret_holds {codec : PointerCodec} {p : Placement} {h : Heap} {mem : Mem}
    {P : Assertion} {B W : Footprint}
    (hp : Placed h p mem) (hz : ZigHolds codec h P)
    (hd : Depends P B W) (hv : SourceValid codec h B W) :
    (interpret codec p P).holds mem := by
  have hbyte : ∀ l, l ∈ B →
      (sourceMemOf codec h).byte l = (sourceMemOfMem codec p mem).byte l := by
    intro l hl
    obtain ⟨a, ha, hlt⟩ := hv.1 l hl
    have hlive : l.alloc ∈ p.live := (hp.covers l.alloc).mpr ⟨a, ha⟩
    have hb := hp.bytes l.alloc a hlive ha l.off hlt
    unfold sourceMemOf sourceMemOfMem
    dsimp only
    unfold sourceByte?
    simp only [ha]
    rw [ite_eq_left hlt, hb]
    cases a.init l.off <;> rfl
  have hptr : ∀ l, l ∈ W →
      (sourceMemOf codec h).ptr l = (sourceMemOfMem codec p mem).ptr l := by
    intro l hl
    obtain ⟨a, ha, hbound⟩ := hv.2 l hl
    unfold sourceMemOf sourceMemOfMem
    dsimp only
    exact congrArg (fun o => o.bind codec.decode) (sourceReadBytes_eq_readBytes hp ha hbound)
  show P.holds (sourceMemOfMem codec p mem)
  exact (hd (sourceMemOf codec h) (sourceMemOfMem codec p mem) hbyte hptr).mp hz

theorem interpret_holds_byteRange {codec : PointerCodec} {p : Placement}
    {h : Heap} {mem : Mem} {id : AllocId} {off len : Nat}
    (hp : Placed h p mem) (hz : ZigHolds codec h (Assertion.byteRange id off len)) :
    (interpret codec p (Assertion.byteRange id off len)).holds mem := by
  have hfv : FootprintValid h (Footprint.range id off len) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := eq_range_mk hl
    have his : (sourceByte? h ⟨id, off + k⟩).isSome := hz k hk
    obtain ⟨a, ha, hlt, -⟩ := sourceByte?_isSome_iff.mp his
    exact ⟨a, ha, hlt⟩
  have hwv : WindowValid codec h Footprint.empty := by
    intro l hl
    exact absurd hl (Footprint.mem_empty l)
  exact interpret_holds hp hz (depends_byteRange id off len) ⟨hfv, hwv⟩

theorem interpret_holds_scalarField {codec : PointerCodec} {p : Placement}
    {h : Heap} {mem : Mem} {id : AllocId} {off : Nat} {bs : List UInt8}
    (hp : Placed h p mem) (hz : ZigHolds codec h (Assertion.scalarField id off bs)) :
    (interpret codec p (Assertion.scalarField id off bs)).holds mem := by
  have hfv : FootprintValid h (Footprint.range id off bs.length) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := eq_range_mk hl
    have hb := hz k hk
    have hb' : sourceByte? h ⟨id, off + k⟩ = some (bs[k]'hk) := hb
    obtain ⟨a, ha, hlt, -⟩ := sourceByte?_eq_some.mp hb'
    exact ⟨a, ha, hlt⟩
  have hwv : WindowValid codec h Footprint.empty := by
    intro l hl
    exact absurd hl (Footprint.mem_empty l)
  exact interpret_holds hp hz (depends_scalarField id off bs) ⟨hfv, hwv⟩

theorem interpret_holds_pointerField {codec : PointerCodec} {p : Placement}
    {h : Heap} {mem : Mem} {id : AllocId} {off width : Nat} {target : Option Loc}
    (hp : Placed h p mem) (hwidth : width = codec.width)
    (hwin : ∃ a, h.lookup id = some a ∧ off + codec.width ≤ a.extent)
    (hz : ZigHolds codec h (Assertion.pointerField id off width target)) :
    (interpret codec p (Assertion.pointerField id off width target)).holds mem := by
  have hfv : FootprintValid h Footprint.empty := by
    intro l hl
    exact absurd hl (Footprint.mem_empty l)
  have hwv : WindowValid codec h (Footprint.range id off 1) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := eq_range_mk hl
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨a, ha, hb⟩ := hwin
    exact ⟨a, by simpa using ha, by simpa using hb⟩
  have hz' : ZigHolds codec h (Assertion.pointerField id off codec.width target) := by
    simpa only [← hwidth] using hz
  have hmain := interpret_holds hp hz'
    (depends_pointerField id off codec.width target) ⟨hfv, hwv⟩
  simpa only [hwidth] using hmain

theorem interpret_holds_pure {codec : PointerCodec} {p : Placement} {h : Heap} {mem : Mem}
    {φ : Prop} (hz : ZigHolds codec h (Assertion.pure φ)) :
    (interpret codec p (Assertion.pure φ)).holds mem := by
  simpa [interpret, Assertion.pure, ZigHolds, sourceMemOfMem] using hz

theorem interpret_holds_star {codec : PointerCodec} {p : Placement} {h : Heap} {mem : Mem}
    {P Q : Assertion} {Bp Wp Bq Wq : Footprint}
    (hp : Placed h p mem) (hz : ZigHolds codec h (Assertion.star P Q))
    (hdP : Depends P Bp Wp) (hdQ : Depends Q Bq Wq)
    (hvP : SourceValid codec h Bp Wp) (hvQ : SourceValid codec h Bq Wq) :
    (interpret codec p (Assertion.star P Q)).holds mem := by
  have hfv : FootprintValid h (Bp.union Bq) := by
    intro l hl
    rcases (Footprint.mem_union Bp Bq l).mp hl with h | h
    · exact hvP.1 l h
    · exact hvQ.1 l h
  have hwv : WindowValid codec h (Wp.union Wq) := by
    intro l hl
    rcases (Footprint.mem_union Wp Wq l).mp hl with h | h
    · exact hvP.2 l h
    · exact hvQ.2 l h
  exact interpret_holds hp hz (depends_star hdP hdQ) ⟨hfv, hwv⟩

/-! ## Separation preservation and star agreement -/

theorem imageDisjoint_of_separated {h : Heap} {p : Placement} {mem : Mem}
    (hp : Placed h p mem) {P Q : Assertion}
    (hP : FootprintValid h P.fp) (hQ : FootprintValid h Q.fp)
    (hd : P.fp.Disjoint Q.fp) :
    ImageDisjoint p P.fp Q.fp := by
  intro a ha hb
  obtain ⟨l, hl, hla⟩ := ha
  obtain ⟨l', hl', hlb⟩ := hb
  obtain ⟨a1, hla1, hlt1⟩ := hP l hl
  obtain ⟨a2, hla2, hlt2⟩ := hQ l' hl'
  by_cases heq : l.alloc = l'.alloc
  · have hbase : p.base l.alloc + l.off = p.base l'.alloc + l'.off := hla.trans hlb.symm
    rw [heq] at hbase
    have hoff : l.off = l'.off := Nat.add_left_cancel hbase
    have hloc : l = l' := by
      cases l
      cases l'
      simp_all
    have hmemQ : l ∈ Q.fp := by
      rwa [hloc]
    exact hd l hl hmemQ
  · have hsep := hp.separated l.alloc l'.alloc a1 a2
      ((hp.covers l.alloc).mpr ⟨a1, hla1⟩)
      ((hp.covers l'.alloc).mpr ⟨a2, hla2⟩)
      heq hla1 hla2 l.off hlt1 l'.off hlt2
    exact hsep (hla.trans hlb.symm)

theorem interpret_star_of_separated {codec : PointerCodec} {h : Heap} {p : Placement}
    {mem : Mem} {P Q : Assertion}
    (hp : Placed h p mem) (hP : FootprintValid h P.fp) (hQ : FootprintValid h Q.fp)
    (hsrc : P.fp.Disjoint Q.fp) :
    ClaimAgrees (interpret codec p (Assertion.star P Q))
      (LeanLLVM.star (interpret codec p P) (interpret codec p Q)) :=
  interpret_star_agrees codec p P Q hsrc (imageDisjoint_of_separated hp hP hQ hsrc)

/-! ## Framed stores preserve the interpretation -/

theorem interpret_frame_writeByte {codec : PointerCodec} {p : Placement} {P : Assertion}
    {B W : Footprint} {mem : Mem} {c : Nat} {v : UInt8}
    (hd : Depends P B W)
    (hb : ∀ l, l ∈ B → p.base l.alloc + l.off ≠ c)
    (hw : ∀ l, l ∈ W → ∀ k, k < codec.width → p.base l.alloc + l.off + k ≠ c)
    (h : (interpret codec p P).holds mem) :
    (interpret codec p P).holds (writeByte mem c v) := by
  have hbyte : ∀ l, l ∈ B →
      (sourceMemOfMem codec p (writeByte mem c v)).byte l =
        (sourceMemOfMem codec p mem).byte l := by
    intro l hl
    unfold sourceMemOfMem
    dsimp only
    exact LeanLLVM.readByte_writeByte_other mem v (Ne.symm (hb l hl))
  have hptr : ∀ l, l ∈ W →
      (sourceMemOfMem codec p (writeByte mem c v)).ptr l =
        (sourceMemOfMem codec p mem).ptr l := by
    intro l hl
    unfold sourceMemOfMem
    dsimp only
    have hagree : readBytes (writeByte mem c v) (p.base l.alloc + l.off) codec.width =
        readBytes mem (p.base l.alloc + l.off) codec.width := by
      refine LeanLLVM.readBytes_eq_of_agree mem (writeByte mem c v) (p.base l.alloc + l.off)
        codec.width ?_
      intro k hk
      exact LeanLLVM.readByte_writeByte_other mem v (Ne.symm (hw l hl k hk))
    exact congrArg (fun o => o.bind codec.decode) hagree
  show P.holds (sourceMemOfMem codec p (writeByte mem c v))
  exact (hd (sourceMemOfMem codec p (writeByte mem c v)) (sourceMemOfMem codec p mem)
    hbyte hptr).mpr h

theorem windowWithin_pointerField (codec : PointerCodec) (id : AllocId) (off width : Nat)
    (hwidth : width = codec.width) (hpos : 0 < width) :
    WindowWithin codec.width (Footprint.range id off 1) (Footprint.range id off width) := by
  intro l hl k hk
  obtain ⟨j, hj, rfl⟩ := eq_range_mk hl
  have hj0 : j = 0 := by omega
  subst hj0
  rcases k with _ | k
  · rw [Footprint.mem_range_iff]
    refine ⟨rfl, ?_, ?_⟩
    · show off ≤ off + 0 + 0
      omega
    · show off + 0 + 0 < off + width
      omega
  · rw [Footprint.mem_range_iff]
    refine ⟨rfl, ?_, ?_⟩
    · show off ≤ off + 0 + (k + 1)
      omega
    · show off + 0 + (k + 1) < off + width
      omega

theorem subFootprint_range_one (id : AllocId) (off width : Nat) (hpos : 0 < width) :
    SubFootprint (Footprint.range id off 1) (Footprint.range id off width) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := eq_range_mk hl
  have hk0 : k = 0 := by omega
  subst hk0
  rw [Footprint.mem_range_iff]
  refine ⟨rfl, ?_, ?_⟩
  · show off ≤ off + 0
    omega
  · show off + 0 < off + width
    omega

theorem interpret_frame_disjoint {codec : PointerCodec} {p : Placement}
    {P Q : Assertion} {B W : Footprint} {mem : Mem} {q : Loc} {v : UInt8}
    (hd : Depends P B W) (hB : SubFootprint B P.fp) (hW : SubFootprint W P.fp)
    (hwin : WindowWithin codec.width W P.fp)
    (himg : ImageDisjoint p P.fp Q.fp) (hq : q ∈ Q.fp)
    (h : (interpret codec p P).holds mem) :
    (interpret codec p P).holds (writeByte mem (p.base q.alloc + q.off) v) := by
  refine interpret_frame_writeByte hd ?_ ?_ h
  · intro l hl heq
    exact himg (p.base l.alloc + l.off) ⟨l, hB l hl, rfl⟩ ⟨q, hq, heq.symm⟩
  · intro l hl k hk heq
    rcases k with _ | k
    · exact himg (p.base l.alloc + l.off + 0)
        ⟨l, hW l hl, by omega⟩ ⟨q, hq, heq.symm⟩
    · exact himg (p.base l.alloc + l.off + (k + 1))
        ⟨⟨l.alloc, l.off + (k + 1)⟩, hwin l hl (k + 1) hk, (Nat.add_assoc _ _ _).symm⟩
        ⟨q, hq, heq.symm⟩

theorem interpret_frame_disjoint_of_placed {codec : PointerCodec} {p : Placement}
    {h : Heap} {mem : Mem} {P Q : Assertion} {B W : Footprint} {q : Loc} {v : UInt8}
    (hp : Placed h p mem) (hP : FootprintValid h P.fp) (hQ : FootprintValid h Q.fp)
    (hsrc : P.fp.Disjoint Q.fp)
    (hd : Depends P B W) (hB : SubFootprint B P.fp) (hW : SubFootprint W P.fp)
    (hwin : WindowWithin codec.width W P.fp)
    (hq : q ∈ Q.fp) (h : (interpret codec p P).holds mem) :
    (interpret codec p P).holds (writeByte mem (p.base q.alloc + q.off) v) :=
  interpret_frame_disjoint hd hB hW hwin
    (imageDisjoint_of_separated hp hP hQ hsrc) hq h

/-! ## Non-triviality witnesses -/

private def wAlloc : Alloc :=
  ⟨16,
    (fun i => if i = 0 then 42 else if i = 8 then 1 else 0),
    (fun _ => true)⟩

private def wHeap : Heap :=
  Zjson.Semantics.Model.Heap.setAlloc
    Zjson.Semantics.Model.Heap.empty 0 wAlloc

private def wPlacement : Placement := ⟨fun _ => 100, [0]⟩

private def wMem : Mem :=
  (List.range 16).map
    (fun k => (100 + k, if k = 0 then 42 else if k = 8 then 1 else 0))

private def wZeroMem : Mem := (List.range 8).map (fun k => (108 + k, 0))

private def wCodec : PointerCodec where
  width := 8
  decode := fun bs =>
    match bs with
    | [0, 0, 0, 0, 0, 0, 0, 0] => some none
    | [1, 0, 0, 0, 0, 0, 0, 0] => some (some ⟨1, 0⟩)
    | _ => none

private theorem wHeap_lookup_zero : wHeap.lookup 0 = some wAlloc := by
  simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
    Zjson.Semantics.Model.Heap.setAlloc]

private theorem wMem_bytes :
    ∀ i, i < 16 → readByte wMem (100 + i) = some (wAlloc.bytes i) := by
  decide

private theorem wPlaced : Placed wHeap wPlacement wMem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [wPlacement] using hid
      subst hid0
      exact ⟨wAlloc, wHeap_lookup_zero⟩
    · rintro ⟨a, ha⟩
      by_cases hid : id = 0
      · subst hid
        simp [wPlacement]
      · have hnone : wHeap.lookup id = none := by
          simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
            Zjson.Semantics.Model.Heap.setAlloc,
            Zjson.Semantics.Model.Heap.empty, hid]
        rw [hnone] at ha
        cases ha
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have hid0 : id = 0 := by simpa [wPlacement] using hid
    have hid'0 : id' = 0 := by simpa [wPlacement] using hid'
    exact absurd (hid0.trans hid'0.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [wPlacement] using hlive
    subst hid0
    have ha' : a = wAlloc := by
      rw [wHeap_lookup_zero] at ha
      exact (Option.some.inj ha).symm
    subst ha'
    have hb := wMem_bytes i (by simpa [wAlloc] using hi)
    simpa [wPlacement, wAlloc] using hb

private theorem wZigByte : ZigHolds wCodec wHeap (Assertion.byteRange 0 0 4) := by
  intro k hk
  have hlt : 0 + k < 16 := by omega
  have hsome : sourceByte? wHeap ⟨0, 0 + k⟩ = some (wAlloc.bytes (0 + k)) := by
    unfold sourceByte?
    simp only [wHeap_lookup_zero]
    rw [ite_eq_left (by simpa [wAlloc] using hlt)]
    simp [wAlloc]
  show (sourceByte? wHeap ⟨0, 0 + k⟩).isSome
  rw [hsome]
  simp

private theorem wZigByte8 : ZigHolds wCodec wHeap (Assertion.byteRange 0 8 4) := by
  intro k hk
  have hlt : 8 + k < 16 := by omega
  have hsome : sourceByte? wHeap ⟨0, 8 + k⟩ = some (wAlloc.bytes (8 + k)) := by
    unfold sourceByte?
    simp only [wHeap_lookup_zero]
    rw [ite_eq_left (by simpa [wAlloc] using hlt)]
    simp [wAlloc]
  show (sourceByte? wHeap ⟨0, 8 + k⟩).isSome
  rw [hsome]
  simp

private theorem wZigScalar :
    ZigHolds wCodec wHeap (Assertion.scalarField 0 0 [42, 0, 0, 0]) := by
  intro k hk
  have hk4 : k < 4 := by simpa using hk
  have hlt : 0 + k < 16 := by omega
  have hsome : sourceByte? wHeap ⟨0, 0 + k⟩ = some (wAlloc.bytes (0 + k)) := by
    unfold sourceByte?
    simp only [wHeap_lookup_zero]
    rw [ite_eq_left (by simpa [wAlloc] using hlt)]
    simp [wAlloc]
  show sourceByte? wHeap ⟨0, 0 + k⟩ = some ([42, 0, 0, 0][k]'hk)
  rw [hsome]
  have hbyte : ∀ k (hk : k < 4), wAlloc.bytes (0 + k) = [42, 0, 0, 0][k]'hk := by
    decide
  show some (wAlloc.bytes (0 + k)) = some ([42, 0, 0, 0][k]'hk)
  rw [hbyte k hk4]

private theorem wZigPointer :
    ZigHolds wCodec wHeap (Assertion.pointerField 0 8 8 (some ⟨1, 0⟩)) := by
  show (sourceReadBytes wHeap 0 8 wCodec.width).bind wCodec.decode = some (some ⟨1, 0⟩)
  rw [show wCodec.width = 8 from rfl]
  have hread : sourceReadBytes wHeap 0 8 8 = some [1, 0, 0, 0, 0, 0, 0, 0] := by
    decide
  rw [hread]
  rfl

example : wCodec.decode [0, 0, 0, 0, 0, 0, 0, 0] = some none := by
  decide

example : wCodec.decode [1, 0, 0, 0, 0, 0, 0, 0] = some (some ⟨1, 0⟩) := by
  decide

example : wCodec.decode [2, 0, 0, 0, 0, 0, 0, 0] = none := by
  decide

example : (sourceMemOf wCodec wHeap).ptr ⟨0, 8⟩ = some (some ⟨1, 0⟩) := by
  show (sourceReadBytes wHeap 0 8 wCodec.width).bind wCodec.decode = some (some ⟨1, 0⟩)
  rw [show wCodec.width = 8 from rfl]
  have hread : sourceReadBytes wHeap 0 8 8 = some [1, 0, 0, 0, 0, 0, 0, 0] := by
    decide
  rw [hread]
  rfl

example : (sourceMemOfMem wCodec wPlacement wZeroMem).ptr ⟨0, 8⟩ = some none := by
  show (readBytes wZeroMem (100 + 8) wCodec.width).bind wCodec.decode = some none
  decide

example : (pointerClaim wCodec 108 (some ⟨1, 0⟩)).holds wMem := by
  show (readBytes wMem 108 wCodec.width).bind wCodec.decode = some (some ⟨1, 0⟩)
  decide

example : ¬ (pointerClaim wCodec 108 none).holds wMem := by
  show (readBytes wMem 108 wCodec.width).bind wCodec.decode ≠ some none
  decide

example : (pointerClaim wCodec 108 none).holds wZeroMem := by
  show (readBytes wZeroMem 108 wCodec.width).bind wCodec.decode = some none
  decide

example : ¬ (pointerClaim wCodec 108 (some ⟨1, 0⟩)).holds wZeroMem := by
  show (readBytes wZeroMem 108 wCodec.width).bind wCodec.decode ≠ some (some ⟨1, 0⟩)
  decide

example : ∃ bs, sourceReadBytes wHeap 0 8 8 = some bs ∧
    wCodec.decode bs = some (some ⟨1, 0⟩) :=
  pointerField_read_success wZigPointer

example : ∃ bs, readBytes wMem 108 wCodec.width = some bs ∧
    wCodec.decode bs = some (some ⟨1, 0⟩) :=
  pointerClaim_read_success (a := 108) (target := some ⟨1, 0⟩) (mem := wMem) (by
    show (readBytes wMem 108 wCodec.width).bind wCodec.decode = some (some ⟨1, 0⟩)
    decide)

private theorem wZigPure : ZigHolds wCodec wHeap (Assertion.pure True) := by
  trivial

private theorem wFootValid4 : FootprintValid wHeap (Footprint.range 0 0 4) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := eq_range_mk hl
  refine ⟨wAlloc, wHeap_lookup_zero, ?_⟩
  show 0 + k < 16
  omega

private theorem wFootValid8 : FootprintValid wHeap (Footprint.range 0 8 4) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := eq_range_mk hl
  refine ⟨wAlloc, wHeap_lookup_zero, ?_⟩
  show 8 + k < 16
  omega

private theorem wSubRange4 :
    SubFootprint (Footprint.range 0 0 4) (Footprint.range 0 0 4) :=
  fun _ h => h

private theorem wSubEmpty4 : SubFootprint Footprint.empty (Footprint.range 0 0 4) :=
  fun _ h => absurd h (Footprint.mem_empty _)

private theorem wWinEmpty4 :
    WindowWithin wCodec.width Footprint.empty (Footprint.range 0 0 4) :=
  fun _ h => absurd h (Footprint.mem_empty _)

private theorem wWinValidEmpty : WindowValid wCodec wHeap Footprint.empty :=
  fun _ h => absurd h (Footprint.mem_empty _)

private theorem wQinRange4 : (⟨0, 0⟩ : Loc) ∈ Footprint.range 0 0 4 := by
  rw [Footprint.mem_range_iff]
  refine ⟨rfl, ?_, ?_⟩
  · show 0 ≤ 0
    decide
  · show 0 < 0 + 4
    decide

private theorem wQ8inRange8 : (⟨0, 8⟩ : Loc) ∈ Footprint.range 0 8 8 := by
  rw [Footprint.mem_range_iff]
  refine ⟨rfl, ?_, ?_⟩
  · show 8 ≤ 8
    decide
  · show 8 < 8 + 8
    decide

private theorem wImgDisjoint44 :
    ImageDisjoint wPlacement (Footprint.range 0 0 4) (Footprint.range 0 8 8) := by
  intro a ⟨l, hl, hla⟩ ⟨l', hl', hlb⟩
  obtain ⟨i, hi, rfl⟩ := eq_range_mk hl
  obtain ⟨j, hj, rfl⟩ := eq_range_mk hl'
  dsimp only at hla hlb
  simp [wPlacement] at hla hlb
  omega

private theorem wImgDisjoint84 :
    ImageDisjoint wPlacement (Footprint.range 0 8 8) (Footprint.range 0 0 4) := by
  intro a ⟨l, hl, hla⟩ ⟨l', hl', hlb⟩
  obtain ⟨i, hi, rfl⟩ := eq_range_mk hl
  obtain ⟨j, hj, rfl⟩ := eq_range_mk hl'
  dsimp only at hla hlb
  simp [wPlacement] at hla hlb
  omega

example : ZigHolds wCodec wHeap (Assertion.byteRange 0 0 4) :=
  wZigByte

example : (interpret wCodec wPlacement (Assertion.byteRange 0 0 4)).holds wMem :=
  interpret_holds_byteRange wPlaced wZigByte

example : (interpret wCodec wPlacement (Assertion.scalarField 0 0 [42, 0, 0, 0])).holds wMem :=
  interpret_holds_scalarField wPlaced wZigScalar

example : (interpret wCodec wPlacement
    (Assertion.pointerField 0 8 8 (some ⟨1, 0⟩))).holds wMem :=
  interpret_holds_pointerField wPlaced rfl
    ⟨wAlloc, wHeap_lookup_zero, by decide⟩ wZigPointer

example : (interpret wCodec wPlacement (Assertion.pure True)).holds wMem :=
  interpret_holds_pure wZigPure

example :
    ClaimAgrees
      (interpret wCodec wPlacement
        (Assertion.star (Assertion.byteRange 0 0 4) (Assertion.byteRange 0 8 4)))
      (LeanLLVM.star
        (interpret wCodec wPlacement (Assertion.byteRange 0 0 4))
        (interpret wCodec wPlacement (Assertion.byteRange 0 8 4))) :=
  interpret_star_of_separated wPlaced wFootValid4 wFootValid8 (by decide)

example : (interpret wCodec wPlacement
    (Assertion.scalarField 0 0 [42, 0, 0, 0])).holds (writeByte wMem 108 0) :=
  interpret_frame_disjoint
    (P := Assertion.scalarField 0 0 [42, 0, 0, 0])
    (Q := Assertion.pointerField 0 8 8 (some ⟨1, 0⟩))
    (q := ⟨0, 8⟩) (v := 0)
    (depends_scalarField 0 0 [42, 0, 0, 0])
    wSubRange4
    wSubEmpty4
    wWinEmpty4
    wImgDisjoint44
    wQ8inRange8
    (interpret_holds_scalarField wPlaced wZigScalar)

example : (interpret wCodec wPlacement
    (Assertion.pointerField 0 8 8 (some ⟨1, 0⟩))).holds (writeByte wMem 100 0) :=
  interpret_frame_disjoint
    (P := Assertion.pointerField 0 8 8 (some ⟨1, 0⟩))
    (Q := Assertion.scalarField 0 0 [42, 0, 0, 0])
    (q := ⟨0, 0⟩) (v := 0)
    (depends_pointerField 0 8 8 (some ⟨1, 0⟩))
    (fun _ h => absurd h (Footprint.mem_empty _))
    (subFootprint_range_one 0 8 8 (by decide))
    (windowWithin_pointerField wCodec 0 8 8 rfl (by decide))
    wImgDisjoint84
    wQinRange4
    (interpret_holds_pointerField wPlaced rfl
      ⟨wAlloc, wHeap_lookup_zero, by decide⟩ wZigPointer)

example : (interpret wCodec wPlacement
    (Assertion.pointerField 0 8 8 (some ⟨1, 0⟩))).holds (writeByte wMem 100 0) :=
  interpret_frame_writeByte
    (P := Assertion.pointerField 0 8 8 (some ⟨1, 0⟩))
    (B := Footprint.empty) (W := Footprint.range 0 8 1) (c := 100) (v := 0)
    (depends_pointerField 0 8 8 (some ⟨1, 0⟩))
    (fun _ h => absurd h (Footprint.mem_empty _))
    (fun l hl k hk => by
      obtain ⟨j, hj, rfl⟩ := eq_range_mk hl
      have hj0 : j = 0 := by omega
      subst hj0
      show 100 + 8 + k ≠ 100
      omega)
    (interpret_holds_pointerField wPlaced rfl
      ⟨wAlloc, wHeap_lookup_zero, by decide⟩ wZigPointer)

example : ClaimAgrees (interpret wCodec wPlacement (Assertion.byteRange 0 0 4))
    (presentBytes (wPlacement.base 0 + 0) 4) :=
  interpret_byteRange_agrees wCodec wPlacement 0 0 4

example : ClaimAgrees (interpret wCodec wPlacement (Assertion.scalarField 0 0 [42, 0, 0, 0]))
    (bytes (wPlacement.base 0 + 0) [42, 0, 0, 0]) :=
  interpret_scalarField_agrees wCodec wPlacement 0 0 [42, 0, 0, 0]

example : ClaimAgrees (interpret wCodec wPlacement
    (Assertion.pointerField 0 8 8 (some ⟨1, 0⟩)))
    (pointerClaim wCodec (wPlacement.base 0 + 8) (some ⟨1, 0⟩)) :=
  interpret_pointerField_agrees wCodec wPlacement 0 8 8 (some ⟨1, 0⟩) rfl

example : ClaimAgrees (interpret wCodec wPlacement (Assertion.pure True))
    (pureClaim True) :=
  interpret_pure_agrees wCodec wPlacement True

example : (interpret wCodec wPlacement
    (Assertion.star (Assertion.byteRange 0 0 4) (Assertion.byteRange 0 8 4))).holds wMem :=
  interpret_holds_star
    (P := Assertion.byteRange 0 0 4) (Q := Assertion.byteRange 0 8 4)
    (Bp := Footprint.range 0 0 4) (Wp := Footprint.empty)
    (Bq := Footprint.range 0 8 4) (Wq := Footprint.empty)
    wPlaced
    ⟨wZigByte, wZigByte8, by decide⟩
    (depends_byteRange 0 0 4)
    (depends_byteRange 0 8 4)
    ⟨wFootValid4, wWinValidEmpty⟩
    ⟨wFootValid8, wWinValidEmpty⟩

#print axioms PointerCodec
#print axioms imageFootprint
#print axioms sourceByte?
#print axioms sourceReadBytes
#print axioms sourceMemOf
#print axioms sourceMemOfMem
#print axioms ZigHolds
#print axioms interpret
#print axioms ClaimAgrees
#print axioms presentBytes
#print axioms pointerClaim
#print axioms pureClaim
#print axioms Depends
#print axioms FootprintValid
#print axioms WindowValid
#print axioms SourceValid
#print axioms ImageDisjoint
#print axioms SubFootprint
#print axioms WindowWithin
#print axioms imageFootprint_empty
#print axioms imageFootprint_union
#print axioms imageFootprint_range
#print axioms sourceByte?_eq_some
#print axioms sourceByte?_isSome_iff
#print axioms sourceReadBytes_eq_readBytes
#print axioms readBytes_eq_some_of_forall
#print axioms pointerField_read_success
#print axioms pointerClaim_read_success
#print axioms interpret_byteRange_agrees
#print axioms interpret_scalarField_agrees
#print axioms interpret_pointerField_agrees
#print axioms interpret_pure_agrees
#print axioms interpret_star_agrees
#print axioms depends_byteRange
#print axioms depends_scalarField
#print axioms depends_pointerField
#print axioms depends_pure
#print axioms depends_star
#print axioms interpret_holds
#print axioms interpret_holds_byteRange
#print axioms interpret_holds_scalarField
#print axioms interpret_holds_pointerField
#print axioms interpret_holds_pure
#print axioms interpret_holds_star
#print axioms imageDisjoint_of_separated
#print axioms interpret_star_of_separated
#print axioms interpret_frame_writeByte
#print axioms windowWithin_pointerField
#print axioms subFootprint_range_one
#print axioms interpret_frame_disjoint
#print axioms interpret_frame_disjoint_of_placed
#print axioms wZeroMem
#print axioms wCodec
#print axioms wPlaced
#print axioms readByte_map_range

end Zjson.Memory
