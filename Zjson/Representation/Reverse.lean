/-
The in-place reversal contract over the exclusive list representation.

`ListRep` names a pointer chain by its payloads and its ghost node sequence.
Reversal rewrites each node's `next` field to its predecessor, so this module
gives the source-level field write, the final relinked heap, the memory frame
outside the written link fields, the contract, and the loop invariant the
emitted body maintains. The emitted body and its execution proof live in
`Zjson.Lowering.Reverse.Basic`.
-/

import Zjson.Representation.List
import Zjson.Memory.Interpret
import Zjson.Lowering.Load.Basic
import Zjson.Lowering.Rel.Sim
import LeanLLVM.Memory

namespace Zjson.Representation

open Zjson.Core
open Zjson.Memory
open Zjson.Semantics.Model (Heap Alloc)
open Zjson.Lowering.Rel (Placement Placed Justified)
open Zjson.Lowering.Load (targetAddress AdmittedEncoding)
open LeanLLVM (Mem readByte readBytes writeByte writeBytes natToBytes bytesToNat)
open LeanLLVM.Refinement (MemContract)
open LeanLLVM (Value lookupName State Outcome)
open Zjson.Surface.Record

/-! ## Head, address, and fuel vocabulary -/

/-- The first node of a ghost node sequence. -/
def optHead : List Loc → Option Loc
  | [] => none
  | n :: _ => some n

/-- The target address of a node's `next` field. -/
def nextAddr (p : Placement) (n : Loc) : Nat :=
  p.base n.alloc + n.off + nextOffset

/-- The little-endian target encoding of a link target. -/
def reverseBytes (p : Placement) (next : Option Loc) : List UInt8 :=
  natToBytes (targetAddress p next) nextSize

/-- The codec recognises the reserved null encoding and every node's placed
address. -/
def CodecPlacesOn (codec : PointerCodec) (p : Placement) (ns : List Loc) : Prop :=
  codec.width = nextSize ∧
    codec.decode (natToBytes nullAddress nextSize) = some none ∧
    ∀ n, n ∈ ns → codec.decode (natToBytes (p.base n.alloc + n.off) nextSize) = some (some n)

/-- No node sits at the reserved null address. -/
def PlacedNonzero (p : Placement) (ns : List Loc) : Prop :=
  ∀ n, n ∈ ns → p.base n.alloc + n.off ≠ nullAddress

/-- The codec's target-round-trip at one link target. -/
theorem CodecPlacesOn_target {codec : PointerCodec} {p : Placement} {ns : List Loc}
    {next : Option Loc} (h : CodecPlacesOn codec p ns)
    (hmem : ∀ n, next = some n → n ∈ ns) :
    codec.decode (reverseBytes p next) = some next := by
  cases next with
  | none => simpa [reverseBytes, targetAddress] using h.2.1
  | some n => simpa [reverseBytes, targetAddress] using h.2.2 n (hmem n rfl)

/-! ## The source-level link write and the relinked heap -/

/-- Write a byte sequence at an offset and mark its bytes initialized. -/
def allocSetBytes (a : Alloc) (off : Nat) (bs : List UInt8) : Alloc where
  extent := a.extent
  bytes := fun i => if off ≤ i ∧ i < off + bs.length then bs.getD (i - off) 0 else a.bytes i
  init := fun i => if off ≤ i ∧ i < off + bs.length then true else a.init i

/-- Write through an allocation identity; a missing allocation is unchanged. -/
def heapSetBytes (h : Heap) (id : AllocId) (off : Nat) (bs : List UInt8) : Heap :=
  match h.lookup id with
  | none => h
  | some a => h.setAlloc id (allocSetBytes a off bs)

/-- Rewrite one node's link field to the target encoding of `next`. -/
def nextWrite (p : Placement) (h : Heap) (n : Loc) (next : Option Loc) : Heap :=
  heapSetBytes h n.alloc (n.off + nextOffset) (reverseBytes p next)

/-- Relink a list's nodes in place, one node at a time. -/
def reverseHeapAux (p : Placement) (h : Heap) : Option Loc → List Loc → Heap
  | _, [] => h
  | prev, n :: ns => reverseHeapAux p (nextWrite p h n prev) (some n) ns

/-- The heap a completed reversal leaves: every node points to its predecessor,
the first to the reserved null encoding. -/
def reverseHeap (p : Placement) (h : Heap) (ns : List Loc) : Heap :=
  reverseHeapAux p h none ns

/-- The link target a fold has reached: the last node written, or the initial
predecessor when nothing has been written. -/
def lastOpt (prev : Option Loc) (ns : List Loc) : Option Loc :=
  match ns.reverse with
  | [] => prev
  | m :: _ => some m

theorem lastOpt_none_reverse (ns : List Loc) :
    lastOpt none ns.reverse = optHead ns := by
  cases ns with
  | nil => rfl
  | cons n ns => simp only [lastOpt, optHead, List.reverse_reverse]

/-! ## Preservation vocabulary -/

/-- The final heap keeps every allocation identity and extent. -/
def AllocPreserved (h h' : Heap) : Prop :=
  ∀ id a, h.lookup id = some a → ∃ a', h'.lookup id = some a' ∧ a'.extent = a.extent

/-- Two heaps agree on one allocation's byte and initialization state. -/
def BytesPreservedAt (h h' : Heap) (id : AllocId) (i : Nat) : Prop :=
  ∀ a a', h.lookup id = some a → h'.lookup id = some a' →
    a'.bytes i = a.bytes i ∧ a'.init i = a.init i

/-- Every payload byte and its initialization state survive reversal. -/
def PayloadPreserved (h h' : Heap) (ns : List Loc) : Prop :=
  ∀ n, n ∈ ns → ∀ j, j < payloadSize →
    BytesPreservedAt h h' n.alloc (n.off + payloadOffset + j)

/-- Every byte outside the written link fields survives reversal. -/
def OutsideLinksPreserved (h h' : Heap) (ns : List Loc) : Prop :=
  ∀ id i, (∀ n, n ∈ ns →
      ¬ (n.alloc = id ∧ n.off + nextOffset ≤ i ∧ i < n.off + nextOffset + nextSize)) →
    BytesPreservedAt h h' id i

/-- The caller's memory outside the written link fields is unchanged. -/
def LinkFrame (p : Placement) (ns : List Loc) (mem mem' : Mem) : Prop :=
  ∀ a, (∀ n, n ∈ ns → ¬ (nextAddr p n ≤ a ∧ a < nextAddr p n + nextSize)) →
    readByte mem' a = readByte mem a

/-! ## Byte-window and heap-write plumbing -/

private theorem allocSetBytes_extent (a : Alloc) (off : Nat) (bs : List UInt8) :
    (allocSetBytes a off bs).extent = a.extent := rfl

private theorem allocSetBytes_bytes_at (a : Alloc) (off : Nat) (bs : List UInt8) (i : Nat)
    (h : off ≤ i ∧ i < off + bs.length) :
    (allocSetBytes a off bs).bytes i = bs.getD (i - off) 0 := by
  show (if off ≤ i ∧ i < off + bs.length then bs.getD (i - off) 0 else a.bytes i) = _
  rw [if_pos h]

private theorem allocSetBytes_init_at (a : Alloc) (off : Nat) (bs : List UInt8) (i : Nat)
    (h : off ≤ i ∧ i < off + bs.length) :
    (allocSetBytes a off bs).init i = true := by
  show (if off ≤ i ∧ i < off + bs.length then true else a.init i) = _
  rw [if_pos h]

private theorem allocSetBytes_bytes_of_not (a : Alloc) (off : Nat) (bs : List UInt8) (i : Nat)
    (h : ¬ (off ≤ i ∧ i < off + bs.length)) :
    (allocSetBytes a off bs).bytes i = a.bytes i := by
  show (if off ≤ i ∧ i < off + bs.length then bs.getD (i - off) 0 else a.bytes i) = _
  rw [if_neg h]

private theorem allocSetBytes_init_of_not (a : Alloc) (off : Nat) (bs : List UInt8) (i : Nat)
    (h : ¬ (off ≤ i ∧ i < off + bs.length)) :
    (allocSetBytes a off bs).init i = a.init i := by
  show (if off ≤ i ∧ i < off + bs.length then true else a.init i) = _
  rw [if_neg h]

private theorem heapSetBytes_lookup_self {h : Heap} {id : AllocId} {off : Nat}
    {bs : List UInt8} {a : Alloc} (ha : h.lookup id = some a) :
    (heapSetBytes h id off bs).lookup id = some (allocSetBytes a off bs) := by
  unfold heapSetBytes
  rw [ha]
  show (if id = id then some (allocSetBytes a off bs) else h.allocs id) =
    some (allocSetBytes a off bs)
  rw [if_pos rfl]

private theorem heapSetBytes_lookup_other {h : Heap} {id id' : AllocId} {off : Nat}
    {bs : List UInt8} (hne : id' ≠ id) :
    (heapSetBytes h id off bs).lookup id' = h.lookup id' := by
  unfold heapSetBytes
  cases hk : h.lookup id with
  | none => rfl
  | some a =>
      show (if id' = id then some (allocSetBytes a off bs) else h.allocs id') = h.allocs id'
      rw [if_neg hne]

private theorem heapSetBytes_lookup_exists {h : Heap} {id id' : AllocId} {off : Nat}
    {bs : List UInt8} {a : Alloc} (ha : h.lookup id' = some a) :
    ∃ a', (heapSetBytes h id off bs).lookup id' = some a' := by
  by_cases hne : id' = id
  · subst hne
    exact ⟨allocSetBytes a off bs, heapSetBytes_lookup_self ha⟩
  · exact ⟨a, by rw [heapSetBytes_lookup_other hne]; exact ha⟩

private theorem heapSetBytes_bytesPreservedAt_of_outside {h : Heap} {id : AllocId} {off : Nat}
    {bs : List UInt8} {len : Nat} (hlen : bs.length = len) {w : AllocId} {i : Nat}
    (hout : ¬ (id = w ∧ off ≤ i ∧ i < off + len)) :
    BytesPreservedAt h (heapSetBytes h id off bs) w i := by
  intro a a' ha ha'
  by_cases hid : w = id
  · have ha1 : h.lookup id = some a := by rw [hid] at ha; exact ha
    have ha2 : (heapSetBytes h id off bs).lookup id = some a' := by
      rw [hid] at ha'
      exact ha'
    rw [heapSetBytes_lookup_self ha1] at ha2
    have hae : allocSetBytes a off bs = a' := Option.some.inj ha2
    subst hae
    have hnot : ¬ (off ≤ i ∧ i < off + bs.length) := by
      rintro ⟨h1, h2⟩
      have h2' : i < off + len := by rw [hlen] at h2; exact h2
      exact hout ⟨hid.symm, h1, h2'⟩
    exact ⟨allocSetBytes_bytes_of_not a off bs i hnot,
      allocSetBytes_init_of_not a off bs i hnot⟩
  · have ha2 : (heapSetBytes h id off bs).lookup w = some a' := ha'
    rw [heapSetBytes_lookup_other hid] at ha2
    have hae : a = a' := by rw [ha] at ha2; exact Option.some.inj ha2
    subst hae
    exact ⟨rfl, rfl⟩

private theorem BytesPreservedAt.trans {h₁ h₂ h₃ : Heap} {id : AllocId} {i : Nat}
    (h₁₂ : BytesPreservedAt h₁ h₂ id i) (h₂₃ : BytesPreservedAt h₂ h₃ id i)
    (hex : ∀ ⦃a : Alloc⦄, h₁.lookup id = some a → ∃ a₂, h₂.lookup id = some a₂) :
    BytesPreservedAt h₁ h₃ id i := by
  intro a a₃ ha ha₃
  obtain ⟨a₂, ha₂⟩ := hex ha
  obtain ⟨hb₁, hi₁⟩ := h₁₂ a a₂ ha ha₂
  obtain ⟨hb₂, hi₂⟩ := h₂₃ a₂ a₃ ha₂ ha₃
  exact ⟨hb₂.trans hb₁, hi₂.trans hi₁⟩

private theorem nextWrite_outside {p : Placement} {h : Heap} {m : Loc} {prev : Option Loc}
    {w : AllocId} {i : Nat}
    (hout : ¬ (m.alloc = w ∧ m.off + nextOffset ≤ i ∧ i < m.off + nextOffset + nextSize)) :
    BytesPreservedAt h (nextWrite p h m prev) w i := by
  have hlen : (reverseBytes p prev).length = nextSize := LeanLLVM.natToBytes_length _ _
  exact heapSetBytes_bytesPreservedAt_of_outside (len := nextSize) hlen hout

private theorem nextWrite_lookup_exists {p : Placement} {h : Heap} {m : Loc} {prev : Option Loc}
    {w : AllocId} {a : Alloc} (ha : h.lookup w = some a) :
    ∃ a', (nextWrite p h m prev).lookup w = some a' :=
  heapSetBytes_lookup_exists (id := m.alloc) (off := m.off + nextOffset)
    (bs := reverseBytes p prev) ha

private theorem reverseHeapAux_nil (p : Placement) (h : Heap) (prev : Option Loc) :
    reverseHeapAux p h prev [] = h := by
  simp only [reverseHeapAux]

private theorem AllocPreserved.trans {h₁ h₂ h₃ : Heap} (h₁₂ : AllocPreserved h₁ h₂)
    (h₂₃ : AllocPreserved h₂ h₃) : AllocPreserved h₁ h₃ := by
  intro id a ha
  obtain ⟨a₂, ha₂, he₂⟩ := h₁₂ id a ha
  obtain ⟨a₃, ha₃, he₃⟩ := h₂₃ id a₂ ha₂
  exact ⟨a₃, ha₃, he₃.trans he₂⟩

private theorem heapSetBytes_allocPreserved {h : Heap} {id : AllocId} {off : Nat}
    {bs : List UInt8} : AllocPreserved h (heapSetBytes h id off bs) := by
  intro id' a ha
  by_cases hid : id' = id
  · subst hid
    exact ⟨allocSetBytes a off bs, heapSetBytes_lookup_self ha,
      allocSetBytes_extent a off bs⟩
  · exact ⟨a, by rw [heapSetBytes_lookup_other hid]; exact ha, rfl⟩

private theorem nextWrite_allocPreserved {p : Placement} {h : Heap} {m : Loc}
    {prev : Option Loc} : AllocPreserved h (nextWrite p h m prev) :=
  heapSetBytes_allocPreserved

private theorem reverseHeapAux_cons (p : Placement) (h : Heap) (prev : Option Loc)
    (n : Loc) (ns : List Loc) :
    reverseHeapAux p h prev (n :: ns) =
      reverseHeapAux p (nextWrite p h n prev) (some n) ns := by
  simp only [reverseHeapAux]

private theorem reverseHeapAux_outsideRanges (p : Placement) :
    ∀ (h : Heap) (prev : Option Loc) (ns : List Loc),
      OutsideLinksPreserved h (reverseHeapAux p h prev ns) ns := by
  intro h prev ns
  induction ns generalizing h prev with
  | nil =>
      intro id i _ a a' ha ha'
      rw [reverseHeapAux_nil] at ha'
      have ha2 : h.lookup id = some a' := ha'
      have hae : a = a' := by rw [ha] at ha2; exact Option.some.inj ha2
      subst hae
      exact ⟨rfl, rfl⟩
  | cons m ms ih =>
      intro id i hout
      have hstep : BytesPreservedAt h (nextWrite p h m prev) id i :=
        nextWrite_outside (by
          intro hcon
          exact hout m List.mem_cons_self hcon)
      have hout' : ∀ n, n ∈ ms →
          ¬ (n.alloc = id ∧ n.off + nextOffset ≤ i ∧ i < n.off + nextOffset + nextSize) :=
        fun n hn => hout n (List.mem_cons_of_mem m hn)
      have htail : BytesPreservedAt (nextWrite p h m prev)
          (reverseHeapAux p (nextWrite p h m prev) (some m) ms) id i :=
        ih (nextWrite p h m prev) (some m) id i hout'
      rw [reverseHeapAux_cons]
      exact BytesPreservedAt.trans hstep htail (fun {a} ha => nextWrite_lookup_exists ha)

private theorem nodeRanges_disjoint {ns : List Loc}
    (hpw : ∀ m, m ∈ ns → ∀ n, n ∈ ns → m ≠ n →
      (nodeFootprint m).Disjoint (nodeFootprint n)) :
    ∀ m, m ∈ ns → ∀ n, n ∈ ns →
      (Footprint.range m.alloc (m.off + nextOffset) nextSize).Disjoint
        (Footprint.range n.alloc (n.off + payloadOffset) payloadSize) := by
  intro m hm n hn l hl hq
  by_cases hmn : m = n
  · rw [hmn] at hl
    exact ((Footprint.disjoint_comm _ _).mpr (nodeFootprint_disjoint n)) l hl hq
  · exact hpw m hm n hn hmn l (by
      rw [show nodeFootprint m =
        (Footprint.range m.alloc (m.off + payloadOffset) payloadSize).union
          (Footprint.range m.alloc (m.off + nextOffset) nextSize) from rfl,
        Footprint.mem_union]
      exact Or.inr hl) (by
      rw [show nodeFootprint n =
        (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
          (Footprint.range n.alloc (n.off + nextOffset) nextSize) from rfl,
        Footprint.mem_union]
      exact Or.inl hq)

private theorem lastOpt_cons (prev : Option Loc) (m : Loc) (ms : List Loc) :
    lastOpt prev (m :: ms) = lastOpt (some m) ms := by
  cases h : ms.reverse with
  | nil =>
      have hms : ms = [] := by simpa using h
      subst hms
      rfl
  | cons x xs =>
      unfold lastOpt
      rw [List.reverse_cons, h]
      rfl

private theorem Placed_heapSetBytes {h : Heap} {p : Placement} {mem : Mem}
    {id : AllocId} {a : Alloc} {k : Nat} {bs : List UInt8}
    (hp : Placed h p mem) (ha : h.lookup id = some a)
    (hk : k + bs.length ≤ a.extent) :
    Placed (heapSetBytes h id k bs) p (writeBytes mem (p.base id + k) bs) := by
  have hlive : id ∈ p.live := (hp.covers id).mpr ⟨a, ha⟩
  have hself : (heapSetBytes h id k bs).lookup id = some (allocSetBytes a k bs) :=
    heapSetBytes_lookup_self ha
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a0, ha0⟩ := (hp.covers x).mp hx
      by_cases hxid : x = id
      · rw [hxid]
        exact ⟨allocSetBytes a k bs, hself⟩
      · exact ⟨a0, by rw [heapSetBytes_lookup_other hxid]; exact ha0⟩
    · rintro ⟨a0, ha0⟩
      by_cases hxid : x = id
      · rw [hxid]; exact hlive
      · exact (hp.covers x).mpr ⟨a0, by rw [heapSetBytes_lookup_other hxid] at ha0; exact ha0⟩
  · intro id' id'' a' a'' hid' hid'' hne hla hlb i hi j hj
    have hc1 : (id' = id ∧ a' = allocSetBytes a k bs) ∨ (id' ≠ id ∧ h.lookup id' = some a') := by
      by_cases h : id' = id
      · left
        refine ⟨h, ?_⟩
        rw [h, hself] at hla
        exact (Option.some.inj hla).symm
      · right
        exact ⟨h, by rw [heapSetBytes_lookup_other h] at hla; exact hla⟩
    have hc2 : (id'' = id ∧ a'' = allocSetBytes a k bs) ∨ (id'' ≠ id ∧ h.lookup id'' = some a'') := by
      by_cases h : id'' = id
      · left
        refine ⟨h, ?_⟩
        rw [h, hself] at hlb
        exact (Option.some.inj hlb).symm
      · right
        exact ⟨h, by rw [heapSetBytes_lookup_other h] at hlb; exact hlb⟩
    rcases hc1 with ⟨h1, rfl⟩ | ⟨h1, hl1⟩
    · rcases hc2 with ⟨h2, rfl⟩ | ⟨h2, hl2⟩
      · exact absurd (h1.trans h2.symm) hne
      · have hgoal : p.base id + i ≠ p.base id'' + j :=
          hp.separated id id'' a a'' hlive ((hp.covers id'').mpr ⟨a'', hl2⟩)
            (fun heq => h2 heq.symm) ha hl2 i
            (by rwa [allocSetBytes_extent] at hi) j hj
        rwa [← h1] at hgoal
    · rcases hc2 with ⟨h2, rfl⟩ | ⟨h2, hl2⟩
      · have hgoal : p.base id' + i ≠ p.base id + j :=
          hp.separated id' id a' a ((hp.covers id').mpr ⟨a', hl1⟩) hlive h1
            hl1 ha i hi j (by rwa [allocSetBytes_extent] at hj)
        rwa [← h2] at hgoal
      · exact hp.separated id' id'' a' a'' ((hp.covers id').mpr ⟨a', hl1⟩)
          ((hp.covers id'').mpr ⟨a'', hl2⟩) hne hl1 hl2 i hi j hj
  · intro id' a' hid' ha' j hj
    by_cases hid'eq : id' = id
    · rw [hid'eq] at ha' ⊢
      rw [hself] at ha'
      have ha'e : allocSetBytes a k bs = a' := Option.some.inj ha'
      subst ha'e
      by_cases hwin : k ≤ j ∧ j < k + bs.length
      · have hlt : j - k < bs.length := by omega
        have haddr : p.base id + j = p.base id + k + (j - k) := by omega
        rw [haddr, LeanLLVM.readByte_writeBytes_at mem bs (p.base id + k) (j - k) hlt,
          allocSetBytes_init_at a k bs j hwin, allocSetBytes_bytes_at a k bs j hwin]
        rfl
      · by_cases hlow : j < k
        · have haddr : p.base id + j < p.base id + k := by omega
          rw [LeanLLVM.readByte_writeBytes_outside mem bs (Or.inl haddr),
            allocSetBytes_init_of_not a k bs j hwin, allocSetBytes_bytes_of_not a k bs j hwin]
          exact hp.bytes id a hlive ha j (by rwa [allocSetBytes_extent] at hj)
        · have haddr : p.base id + k + bs.length ≤ p.base id + j := by omega
          rw [LeanLLVM.readByte_writeBytes_outside mem bs (Or.inr haddr),
            allocSetBytes_init_of_not a k bs j hwin, allocSetBytes_bytes_of_not a k bs j hwin]
          exact hp.bytes id a hlive ha j (by rwa [allocSetBytes_extent] at hj)
    · rw [heapSetBytes_lookup_other hid'eq] at ha'
      have hmem' : id' ∈ p.live := (hp.covers id').mpr ⟨a', ha'⟩
      have hout : p.base id' + j < p.base id + k ∨
          p.base id + k + bs.length ≤ p.base id' + j := by
        by_cases hlow : p.base id' + j < p.base id + k
        · exact Or.inl hlow
        · refine Or.inr ?_
          have hge : p.base id + k ≤ p.base id' + j := Nat.le_of_not_lt hlow
          have h2 : ¬ (p.base id' + j < p.base id + k + bs.length) := by
            intro hcon
            have ht : p.base id' + j - (p.base id + k) < bs.length := by omega
            have hilt : k + (p.base id' + j - (p.base id + k)) < a.extent := by omega
            have hsep := hp.separated id id' a a' hlive hmem' (Ne.symm hid'eq) ha ha'
              (k + (p.base id' + j - (p.base id + k))) hilt j hj
            exact hsep (by omega)
          exact Nat.le_of_not_lt h2
      rw [LeanLLVM.readByte_writeBytes_outside mem bs hout]
      exact hp.bytes id' a' hmem' ha' j hj

private theorem listRep_pairwise :
    ∀ (head : Option Loc) (xs : List UInt32) (ns : List Loc) (m : SourceMem),
      (ListRep head xs ns).holds m →
      ∀ n, n ∈ ns → ∀ n', n' ∈ ns → n ≠ n' →
        (nodeFootprint n).Disjoint (nodeFootprint n') := by
  intro head xs ns
  induction ns generalizing head xs with
  | nil => intro m h n hn; exact absurd hn (by simp)
  | cons a as ih =>
      intro m h n hn n' hn' hne
      rcases head with _ | hd
      · simp only [ListRep, listHolds] at h
      · rcases xs with _ | ⟨x, xs⟩
        · simp only [ListRep, listHolds] at h
        · rw [ListRep_cons_unfold] at h
          obtain ⟨hid, q, hnf, htail, hdisj⟩ := h
          rw [nodeFields_fp] at hdisj
          have hn_or : n = a ∨ n ∈ as := List.mem_cons.mp hn
          have hn'_or : n' = a ∨ n' ∈ as := List.mem_cons.mp hn'
          rcases hn_or with hn0 | hn_t
          · rcases hn'_or with hn0' | hn'_t
            · exact absurd (hn0.trans hn0'.symm) hne
            · subst hn0
              intro l hl hl'
              exact hdisj l hl (mem_listFootprint.mpr ⟨n', hn'_t, hl'⟩)
          · rcases hn'_or with hn0' | hn'_t
            · subst hn0'
              intro l hl hl'
              exact hdisj l hl' (mem_listFootprint.mpr ⟨n, hn_t, hl⟩)
            · exact ih q xs m htail n hn_t n' hn'_t hne

/-! ## The encoding-aware list representation -/

/-- `ListRep`, plus the numeric encoding of every next field and the semantic
successor it decodes to. The emitted load reads those bytes, so the load rule
consumes this predicate rather than the representation alone. -/
def ListEnc (codec : PointerCodec) (p : Placement) :
    Option Loc → List UInt32 → List Loc → Mem → Prop
  | none, [], [], _ => True
  | some head, x :: xs, n :: ns, mem =>
      head = n ∧ ∃ (bs : List UInt8) (q : Option Loc),
        readBytes mem (nextAddr p n) codec.width = some bs ∧
        AdmittedEncoding codec p bs q ∧
        (NodeFields n x q).holds (sourceMemOfMem codec p mem) ∧
        ListEnc codec p q xs ns mem ∧
        (NodeFields n x q).fp.Disjoint (listFootprint ns)
  | _, _, _, _ => False
termination_by _ _ ns _ => ns.length

private theorem mem_nodeFootprint_payload {n : Loc} {k : Nat} (hk : k < payloadSize) :
    (⟨n.alloc, n.off + payloadOffset + k⟩ : Loc) ∈ nodeFootprint n :=
  (Footprint.mem_union _ _ _).mpr (Or.inl (Footprint.mem_range_iff.mpr
    ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩))

private theorem mem_nodeFootprint_next {n : Loc} {k : Nat} (hk : k < nextSize) :
    (⟨n.alloc, n.off + nextOffset + k⟩ : Loc) ∈ nodeFootprint n :=
  (Footprint.mem_union _ _ _).mpr (Or.inr (Footprint.mem_range_iff.mpr
    ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩))

private theorem mem_nodeFootprint_next_base {n : Loc} :
    (⟨n.alloc, n.off + nextOffset⟩ : Loc) ∈ nodeFootprint n :=
  (Footprint.mem_union _ _ _).mpr (Or.inr (Footprint.mem_range_iff.mpr
    ⟨rfl, Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩))

private theorem sourceMemOfMem_byte_frame {codec : PointerCodec} {p : Placement} {mem : Mem}
    {addr : Nat} {ws : List UInt8} {fp : Footprint}
    (hsep : ∀ a, imageFootprint p fp a → ¬ (addr ≤ a ∧ a < addr + ws.length))
    {l : Loc} (hl : l ∈ fp) :
    (sourceMemOfMem codec p (writeBytes mem addr ws)).byte l =
      (sourceMemOfMem codec p mem).byte l := by
  show readByte (writeBytes mem addr ws) (p.base l.alloc + l.off) =
    readByte mem (p.base l.alloc + l.off)
  have hout : p.base l.alloc + l.off < addr ∨
      addr + ws.length ≤ p.base l.alloc + l.off := by
    by_cases hlt : p.base l.alloc + l.off < addr
    · exact Or.inl hlt
    · refine Or.inr ?_
      have hge : addr ≤ p.base l.alloc + l.off := Nat.le_of_not_lt hlt
      have h2 : ¬ (p.base l.alloc + l.off < addr + ws.length) := by
        intro hcon
        exact hsep (p.base l.alloc + l.off) ⟨l, hl, rfl⟩ ⟨hge, hcon⟩
      exact Nat.le_of_not_lt h2
  exact LeanLLVM.readByte_writeBytes_outside mem ws hout

private theorem sourceMemOfMem_ptr_frame {codec : PointerCodec} {p : Placement} {mem : Mem}
    {addr : Nat} {ws : List UInt8} {fp : Footprint}
    (hsep : ∀ a, imageFootprint p fp a → ¬ (addr ≤ a ∧ a < addr + ws.length))
    {l : Loc} (hl : l ∈ fp)
    (hwin : ∀ k, k < codec.width → (⟨l.alloc, l.off + k⟩ : Loc) ∈ fp) :
    (sourceMemOfMem codec p (writeBytes mem addr ws)).ptr l =
      (sourceMemOfMem codec p mem).ptr l := by
  show (readBytes (writeBytes mem addr ws) (p.base l.alloc + l.off) codec.width).bind codec.decode =
    (readBytes mem (p.base l.alloc + l.off) codec.width).bind codec.decode
  have hagree : readBytes (writeBytes mem addr ws) (p.base l.alloc + l.off) codec.width =
      readBytes mem (p.base l.alloc + l.off) codec.width := by
    refine LeanLLVM.readBytes_eq_of_agree mem (writeBytes mem addr ws)
      (p.base l.alloc + l.off) codec.width ?_
    intro k hk
    have hb := sourceMemOfMem_byte_frame (codec := codec) (p := p) (mem := mem)
      (addr := addr) (ws := ws) (fp := fp) hsep (hwin k hk)
    have heq : p.base l.alloc + l.off + k = p.base l.alloc + (l.off + k) := by omega
    rw [heq]
    exact hb
  rw [hagree]

private theorem nodeFields_frame {codec : PointerCodec} {p : Placement} {mem : Mem}
    {n : Loc} {x : UInt32} {q : Option Loc} {addr : Nat} {ws : List UInt8} {fp : Footprint}
    (hlen : nextSize = codec.width)
    (hsep : ∀ a, imageFootprint p fp a → ¬ (addr ≤ a ∧ a < addr + ws.length))
    (hsub : ∀ l, l ∈ nodeFootprint n → l ∈ fp)
    (h : (NodeFields n x q).holds (sourceMemOfMem codec p mem)) :
    (NodeFields n x q).holds (sourceMemOfMem codec p (writeBytes mem addr ws)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hk' : k < payloadSize := by
      have h := hk
      rw [u32Bytes_length] at h
      exact h
    have hl : (⟨n.alloc, n.off + payloadOffset + k⟩ : Loc) ∈ fp :=
      hsub _ (mem_nodeFootprint_payload hk')
    have hb := sourceMemOfMem_byte_frame (codec := codec) (p := p) (mem := mem)
      (addr := addr) (ws := ws) (fp := fp) hsep hl
    rw [hb]
    exact h.1 k hk
  · have hl : (⟨n.alloc, n.off + nextOffset⟩ : Loc) ∈ fp :=
      hsub _ mem_nodeFootprint_next_base
    have hwin : ∀ k, k < codec.width → (⟨n.alloc, (n.off + nextOffset) + k⟩ : Loc) ∈ fp := by
      intro k hk
      have hk' : k < nextSize := by omega
      exact hsub _ (mem_nodeFootprint_next hk')
    have hptr := sourceMemOfMem_ptr_frame (codec := codec) (p := p) (mem := mem)
      (addr := addr) (ws := ws) (fp := fp) hsep hl hwin
    show (sourceMemOfMem codec p (writeBytes mem addr ws)).ptr
      ⟨n.alloc, n.off + nextOffset⟩ = some q
    rw [hptr]
    exact h.2.1
  · exact h.2.2

private theorem ListEnc_listRep_aux (codec : PointerCodec) (p : Placement) :
    ∀ (ns : List Loc) (head : Option Loc) (xs : List UInt32) (mem : Mem),
      ListEnc codec p head xs ns mem →
      (ListRep head xs ns).holds (sourceMemOfMem codec p mem) := by
  intro ns
  induction ns with
  | nil =>
      intro head xs mem h
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListRep, listHolds]
        · simp [ListEnc] at h
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
  | cons n ns ih =>
      intro head xs mem h
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListEnc] at h
        · rw [ListEnc] at h
          obtain ⟨hid, bs, q, hread, henc, hnf, htail, hdisj⟩ := h
          exact ListRep_cons_fold hid ⟨hnf, ih q xs mem htail, hdisj⟩

private theorem ListEnc_head_aux (codec : PointerCodec) (p : Placement) :
    ∀ (ns : List Loc) (head : Option Loc) (xs : List UInt32) (mem : Mem),
      ListEnc codec p head xs ns mem → head = optHead ns := by
  intro ns
  induction ns with
  | nil =>
      intro head xs mem h
      rcases head with _ | hd
      · rfl
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
  | cons n ns ih =>
      intro head xs mem h
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListEnc] at h
        · rw [ListEnc] at h
          obtain ⟨hid, -⟩ := h
          simp [optHead, hid]

private theorem ListEnc_pairwise_aux (codec : PointerCodec) (p : Placement) :
    ∀ (ns : List Loc) (head : Option Loc) (xs : List UInt32) (mem : Mem),
      ListEnc codec p head xs ns mem →
      ∀ n, n ∈ ns → ∀ m, m ∈ ns → n ≠ m →
        (nodeFootprint n).Disjoint (nodeFootprint m) := by
  intro ns
  induction ns with
  | nil => intro head xs mem h n hn; exact absurd hn (by simp)
  | cons n₀ ns ih =>
      intro head xs mem h n hn m hm hne
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListEnc] at h
        · rw [ListEnc] at h
          obtain ⟨hid, bs, q, hread, henc, hnf, htail, hdisj⟩ := h
          rw [nodeFields_fp] at hdisj
          have hn_or : n = n₀ ∨ n ∈ ns := List.mem_cons.mp hn
          have hm_or : m = n₀ ∨ m ∈ ns := List.mem_cons.mp hm
          rcases hn_or with hn0 | hn'
          · rcases hm_or with hm0 | hm'
            · exact absurd (hn0.trans hm0.symm) hne
            · subst hn0
              intro l hl hlm
              exact hdisj l hl (mem_listFootprint.mpr ⟨m, hm', hlm⟩)
          · rcases hm_or with hm0 | hm'
            · subst hm0
              intro l hl hlm
              exact hdisj l hlm (mem_listFootprint.mpr ⟨n, hn', hl⟩)
            · exact ih q xs mem htail n hn' m hm' hne

/-- `ListEnc` entails the representation. -/
theorem ListEnc_listRep {codec : PointerCodec} {p : Placement} {head : Option Loc}
    {xs : List UInt32} {ns : List Loc} {mem : Mem}
    (h : ListEnc codec p head xs ns mem) :
    (ListRep head xs ns).holds (sourceMemOfMem codec p mem) :=
  ListEnc_listRep_aux codec p ns head xs mem h

/-- `ListEnc` determines the head from the node sequence. -/
theorem ListEnc_head {codec : PointerCodec} {p : Placement} {head : Option Loc}
    {xs : List UInt32} {ns : List Loc} {mem : Mem}
    (h : ListEnc codec p head xs ns mem) : head = optHead ns :=
  ListEnc_head_aux codec p ns head xs mem h

/-- Two distinct nodes of an encoded list have disjoint node footprints. -/
theorem ListEnc_pairwise {codec : PointerCodec} {p : Placement} {head : Option Loc}
    {xs : List UInt32} {ns : List Loc} {mem : Mem}
    (h : ListEnc codec p head xs ns mem) :
    ∀ n, n ∈ ns → ∀ m, m ∈ ns → n ≠ m → (nodeFootprint n).Disjoint (nodeFootprint m) :=
  ListEnc_pairwise_aux codec p ns head xs mem h

/-- The encoding unfolds at a cons: the head is the first node, and its link
bytes, decoded successor, fields, tail encoding, and footprint separation are
all available. -/
theorem ListEnc_cons_split {codec : PointerCodec} {p : Placement} {head : Loc}
    {x : UInt32} {xs : List UInt32} {n : Loc} {ns : List Loc} {mem : Mem}
    (h : ListEnc codec p (some head) (x :: xs) (n :: ns) mem) :
    head = n ∧ ∃ (bs : List UInt8) (q : Option Loc),
      readBytes mem (nextAddr p n) codec.width = some bs ∧
      AdmittedEncoding codec p bs q ∧
      (NodeFields n x q).holds (sourceMemOfMem codec p mem) ∧
      ListEnc codec p q xs ns mem ∧
      (NodeFields n x q).fp.Disjoint (listFootprint ns) := by
  rw [ListEnc] at h
  exact h

/-- The encoding folds at a cons, from exactly the pieces the split exposes. -/
theorem ListEnc_cons_fold {codec : PointerCodec} {p : Placement} {head : Loc}
    {x : UInt32} {xs : List UInt32} {n : Loc} {ns : List Loc} {mem : Mem}
    {bs : List UInt8} {q : Option Loc} (hid : head = n)
    (hread : readBytes mem (nextAddr p n) codec.width = some bs)
    (henc : AdmittedEncoding codec p bs q)
    (hnf : (NodeFields n x q).holds (sourceMemOfMem codec p mem))
    (htail : ListEnc codec p q xs ns mem)
    (hdisj : (NodeFields n x q).fp.Disjoint (listFootprint ns)) :
    ListEnc codec p (some head) (x :: xs) (n :: ns) mem := by
  rw [ListEnc]
  exact ⟨hid, bs, q, hread, henc, hnf, htail, hdisj⟩

/-! ## Contract premises and guarantee -/

/-- What the caller promises a reversal: the placed head pointer, the encoding-
aware representation, node validity, the reserved-null exclusion, and the codec's
target round trip for the list's nodes. -/
def ReversalPre (codec : PointerCodec) (p : Placement) (h : Heap) (head : Loc)
    (xs : List UInt32) (ns : List Loc) : List LeanLLVM.Value → Mem → Nat → Prop :=
  fun args mem _ =>
    args = [.ptr (p.base head.alloc + head.off)] ∧
      Placed h p mem ∧
      ListEnc codec p (some head) xs ns mem ∧
      NodeValid h ns ∧
      PlacedNonzero p ns ∧
      CodecPlacesOn codec p ns

/-- What a completed reversal guarantees: the returned pointer is the placed
reversed head, the representation holds at the reversed payload and node
sequences, the relinked heap is placed, allocation identities and payloads are
preserved, and the caller's memory outside the link fields is unchanged. -/
def ReversalPost (codec : PointerCodec) (p : Placement) (h : Heap)
    (xs : List UInt32) (ns : List Loc) : List LeanLLVM.Value → Mem → Nat → Outcome → Prop :=
  fun _ mem _ o =>
    match o with
    | .ret (some (.ptr r)) m =>
        ∃ prev : Option Loc,
          r = targetAddress p prev ∧
            (ListRep prev xs.reverse ns.reverse).holds (sourceMemOfMem codec p m) ∧
            Placed (reverseHeap p h ns) p m ∧
            AllocPreserved h (reverseHeap p h ns) ∧
            PayloadPreserved h (reverseHeap p h ns) ns ∧
            OutsideLinksPreserved h (reverseHeap p h ns) ns ∧
            LinkFrame p ns mem m
    | _ => False

/-- The reversal boundary record. The budget is two control steps per remaining
node plus the preheader, first header, empty header, and exit. -/
def reversalContract (codec : PointerCodec) (p : Placement) (h : Heap) (head : Loc)
    (xs : List UInt32) (ns : List Loc) : MemContract where
  budget := fun _ _ => 2 * ns.length + 3
  pre := ReversalPre codec p h head xs ns
  post := fun args mem next o => ReversalPost codec p h xs ns args mem next o

/-! ## The loop invariant -/

/-- The state after the emitted header block: both link registers hold the
placed predecessors, the guard bit records whether the remaining chain is
nonempty, the done chain is a reversed prefix, and the todo chain is the
remaining suffix. -/
structure ReverseHead (codec : PointerCodec) (p : Placement) (h0 : Heap) (mem0 : Mem)
    (xs : List UInt32) (ns : List Loc) (donePayloads : List UInt32)
    (doneNodes : List Loc) (todoPayloads : List UInt32) (todoNodes : List Loc)
    (hcur : Heap) (s : State) : Prop where
  pc : s.pc = if todoNodes = [] then "bb3" else "bb2"
  pre : s.pre = some "bb1"
  prev_reg : lookupName s.env "%r0" = some (.ptr (targetAddress p (optHead doneNodes)))
  curr_reg : lookupName s.env "%r1" = some (.ptr (targetAddress p (optHead todoNodes)))
  guard : lookupName s.env "%r2" =
    some (.int 1 (BitVec.ofBool (targetAddress p (optHead todoNodes) ≠ nullAddress)))
  placed : Placed hcur p s.mem
  heap_eq : hcur = reverseHeapAux p h0 none doneNodes.reverse
  node_valid : NodeValid hcur ns
  codec_places : CodecPlacesOn codec p ns
  done_holds : (ListRep (optHead doneNodes) donePayloads doneNodes).holds
    (sourceMemOfMem codec p s.mem)
  todo_enc : ListEnc codec p (optHead todoNodes) todoPayloads todoNodes s.mem
  disjoint : (listFootprint doneNodes).Disjoint (listFootprint todoNodes)
  payload_split : donePayloads.reverse ++ todoPayloads = xs
  node_split : doneNodes.reverse ++ todoNodes = ns
  frame : LinkFrame p ns mem0 s.mem

/-! ## Link-write and fold lemmas

The field write keeps node validity, allocation identities, payloads, and the
memory outside the written link fields, transfers placement, and appends one
node to the fold; the two frame lemmas carry the encoding and the
representation past a write that misses the whole list footprint.
-/

theorem NodeValid_nextWrite {p : Placement} {h : Heap} {ns : List Loc} {n : Loc}
    (hvalid : NodeValid h ns) (next : Option Loc) :
    NodeValid (nextWrite p h n next) ns := by
  intro m hm l hl
  obtain ⟨a, ha, hlt⟩ := hvalid m hm l hl
  by_cases hid : l.alloc = n.alloc
  · have ha' : h.lookup n.alloc = some a := by rwa [hid] at ha
    refine ⟨allocSetBytes a (n.off + nextOffset) (reverseBytes p next), ?_, ?_⟩
    · rw [nextWrite, hid]
      exact heapSetBytes_lookup_self ha'
    · rw [allocSetBytes_extent]; exact hlt
  · refine ⟨a, ?_, hlt⟩
    · rw [nextWrite]
      rw [heapSetBytes_lookup_other (id := n.alloc) (id' := l.alloc) hid]
      exact ha

theorem reverseHeapAux_allocPreserved (p : Placement) (h : Heap) :
    ∀ (prev : Option Loc) (ns : List Loc),
      AllocPreserved h (reverseHeapAux p h prev ns) := by
  intro prev ns
  induction ns generalizing h prev with
  | nil => intro id a ha; exact ⟨a, ha, rfl⟩
  | cons m ms ih =>
      rw [reverseHeapAux_cons]
      exact AllocPreserved.trans nextWrite_allocPreserved
        (ih (nextWrite p h m prev) (some m))

theorem reverseHeapAux_payloadPreserved (p : Placement) (h : Heap) :
    ∀ (prev : Option Loc) (ns : List Loc),
      (∀ m, m ∈ ns → ∀ n, n ∈ ns →
        (Footprint.range m.alloc (m.off + nextOffset) nextSize).Disjoint
          (Footprint.range n.alloc (n.off + payloadOffset) payloadSize)) →
      PayloadPreserved h (reverseHeapAux p h prev ns) ns := by
  intro prev ns hsep n hn j hj
  refine reverseHeapAux_outsideRanges p h prev ns n.alloc
    (n.off + payloadOffset + j) ?_
  intro m hm hcon
  obtain ⟨halloc, hle, hlt⟩ := hcon
  have hmem1 : (⟨n.alloc, n.off + payloadOffset + j⟩ : Loc) ∈
      Footprint.range m.alloc (m.off + nextOffset) nextSize := by
    rw [Footprint.mem_range_iff]
    exact ⟨halloc.symm, hle, hlt⟩
  have hmem2 : (⟨n.alloc, n.off + payloadOffset + j⟩ : Loc) ∈
      Footprint.range n.alloc (n.off + payloadOffset) payloadSize := by
    rw [Footprint.mem_range_iff]
    exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  exact hsep m hm n hn ⟨n.alloc, n.off + payloadOffset + j⟩ hmem1 hmem2

theorem reverseHeapAux_outsideLinks (p : Placement) (h : Heap) :
    ∀ (prev : Option Loc) (ns : List Loc),
      OutsideLinksPreserved h (reverseHeapAux p h prev ns) ns :=
  reverseHeapAux_outsideRanges p h

theorem reverseHeapAux_placed {p : Placement} {h : Heap} {mem : Mem} {n : Loc}
    (hp : Placed h p mem) (hvalid : NodeValid h [n])
    (hjust : Justified h p (nextAddr p n) nextSize) (next : Option Loc) :
    Placed (nextWrite p h n next) p (writeBytes mem (nextAddr p n) (reverseBytes p next)) := by
  obtain ⟨id, a, k, hidlive, ha, hk, haddr⟩ := hjust
  obtain ⟨a₀, ha₀, hb₀⟩ := hvalid n (by simp) ⟨n.alloc, n.off⟩ (mem_nodeFootprint_self n)
  obtain ⟨a₁, ha₁, hb₁⟩ := hvalid n (by simp) ⟨n.alloc, n.off + nextOffset⟩
    mem_nodeFootprint_next_base
  have ha₁e : a₁ = a₀ := by
    rw [ha₀] at ha₁
    exact (Option.some.inj ha₁).symm
  have hid_eq : id = n.alloc := by
    by_cases hne : id = n.alloc
    · exact hne
    · exfalso
      have hlive_n : n.alloc ∈ p.live := (hp.covers n.alloc).mpr ⟨a₀, ha₀⟩
      have hb₁' : n.off + nextOffset < a₀.extent := by rw [← ha₁e]; exact hb₁
      have hpos : 0 < nextSize := by decide
      have hsep := hp.separated id n.alloc a a₀ hidlive hlive_n hne ha ha₀ k (by omega)
        (n.off + nextOffset) hb₁'
      refine hsep ?_
      rw [← haddr]
      unfold nextAddr
      omega
  subst hid_eq
  have hk_eq : (n.off + nextOffset) = k := by
    have h2 : p.base n.alloc + (n.off + nextOffset) = p.base n.alloc + k := by
      rw [← haddr]; unfold nextAddr; omega
    exact Nat.add_left_cancel h2
  have hbound : (n.off + nextOffset) + (reverseBytes p next).length ≤ a.extent := by
    rw [show (reverseBytes p next).length = nextSize from
      LeanLLVM.natToBytes_length _ _]
    rw [hk_eq]
    exact hk
  have hmain := Placed_heapSetBytes (p := p) (h := h) (mem := mem) (id := n.alloc)
    (a := a) (k := n.off + nextOffset) (bs := reverseBytes p next) hp ha hbound
  simpa only [nextWrite, nextAddr, Nat.add_assoc] using hmain

theorem reverseHeapAux_append_single (p : Placement) (h : Heap) (prev : Option Loc)
    (ns : List Loc) (n : Loc) :
    reverseHeapAux p h prev (ns ++ [n]) =
      nextWrite p (reverseHeapAux p h prev ns) n (lastOpt prev ns) := by
  induction ns generalizing h prev with
  | nil =>
      show reverseHeapAux p h prev [n] = nextWrite p h n (lastOpt prev [])
      rw [reverseHeapAux_cons, reverseHeapAux_nil]
      rfl
  | cons m ms ih =>
      rw [lastOpt_cons prev m ms]
      rw [show (m :: ms) ++ [n] = m :: (ms ++ [n]) from rfl]
      rw [reverseHeapAux_cons]
      exact ih (nextWrite p h m prev) (some m)

private theorem ListEnc_frame_aux (codec : PointerCodec) (p : Placement) :
    ∀ (ns : List Loc) (head : Option Loc) (xs : List UInt32) (mem : Mem)
      (addr : Nat) (ws : List UInt8),
      ListEnc codec p head xs ns mem → nextSize = codec.width →
      (∀ a, imageFootprint p (listFootprint ns) a → ¬ (addr ≤ a ∧ a < addr + ws.length)) →
      ListEnc codec p head xs ns (writeBytes mem addr ws) := by
  intro ns
  induction ns with
  | nil =>
      intro head xs mem addr ws h hlen hsep
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListEnc]
        · simp [ListEnc] at h
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
  | cons n ns ih =>
      intro head xs mem addr ws h hlen hsep
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListEnc] at h
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListEnc] at h
        · rw [ListEnc] at h
          obtain ⟨hid, bsN, q, hread, henc, hnf, htail, hdisj⟩ := h
          have hsep' : ∀ a, imageFootprint p (listFootprint ns) a →
              ¬ (addr ≤ a ∧ a < addr + ws.length) := by
            intro a ha
            exact hsep a (by
              rw [listFootprint_cons, imageFootprint_union]
              exact Or.inr ha)
          have hread' : readBytes (writeBytes mem addr ws) (nextAddr p n) codec.width =
              some bsN := by
            have hagree : readBytes (writeBytes mem addr ws) (nextAddr p n) codec.width =
                readBytes mem (nextAddr p n) codec.width := by
              refine LeanLLVM.readBytes_eq_of_agree mem (writeBytes mem addr ws)
                (nextAddr p n) codec.width ?_
              intro k hk
              have hk' : k < nextSize := by omega
              have hlmem : (⟨n.alloc, n.off + nextOffset + k⟩ : Loc) ∈
                  listFootprint (n :: ns) :=
                mem_listFootprint.mpr ⟨n, List.mem_cons_self, mem_nodeFootprint_next hk'⟩
              have hb := sourceMemOfMem_byte_frame (codec := codec) (p := p) (mem := mem)
                (addr := addr) (ws := ws) (fp := listFootprint (n :: ns)) hsep hlmem
              have heq : nextAddr p n + k = p.base n.alloc + (n.off + nextOffset + k) := by
                unfold nextAddr; omega
              rw [heq]
              exact hb
            rw [hagree]
            exact hread
          have hsub : ∀ l, l ∈ nodeFootprint n → l ∈ listFootprint (n :: ns) :=
            fun l hl => mem_listFootprint.mpr ⟨n, List.mem_cons_self, hl⟩
          have hnf' := nodeFields_frame (n := n) (x := x) (q := q) (addr := addr) (ws := ws)
            (fp := listFootprint (n :: ns)) hlen hsep hsub hnf
          exact ListEnc_cons_fold (bs := bsN) (q := q) hid hread' henc hnf'
            (ih q xs mem addr ws htail hlen hsep') hdisj

private theorem ListRep_frame_aux (codec : PointerCodec) (p : Placement) :
    ∀ (ns : List Loc) (head : Option Loc) (xs : List UInt32) (mem : Mem)
      (addr : Nat) (ws : List UInt8),
      (ListRep head xs ns).holds (sourceMemOfMem codec p mem) → nextSize = codec.width →
      (∀ a, imageFootprint p (listFootprint ns) a → ¬ (addr ≤ a ∧ a < addr + ws.length)) →
      (ListRep head xs ns).holds (sourceMemOfMem codec p (writeBytes mem addr ws)) := by
  intro ns
  induction ns with
  | nil =>
      intro head xs mem addr ws h hlen hsep
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListRep, listHolds]
        · simp [ListRep, listHolds] at h
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListRep, listHolds] at h
  | cons n ns ih =>
      intro head xs mem addr ws h hlen hsep
      rcases head with _ | hd
      · rcases xs with _ | ⟨x, xs⟩ <;> simp [ListRep, listHolds] at h
      · rcases xs with _ | ⟨x, xs⟩
        · simp [ListRep, listHolds] at h
        · rw [ListRep_cons_unfold] at h
          obtain ⟨hid, q, hnf, htail, hdisj⟩ := h
          have hsep' : ∀ a, imageFootprint p (listFootprint ns) a →
              ¬ (addr ≤ a ∧ a < addr + ws.length) := by
            intro a ha
            exact hsep a (by
              rw [listFootprint_cons, imageFootprint_union]
              exact Or.inr ha)
          have hsub : ∀ l, l ∈ nodeFootprint n → l ∈ listFootprint (n :: ns) :=
            fun l hl => mem_listFootprint.mpr ⟨n, List.mem_cons_self, hl⟩
          have hnf' := nodeFields_frame (n := n) (x := x) (q := q) (addr := addr) (ws := ws)
            (fp := listFootprint (n :: ns)) hlen hsep hsub hnf
          exact ListRep_cons_fold hid ⟨hnf', ih q xs mem addr ws htail hlen hsep', hdisj⟩

theorem ListEnc_frame {codec : PointerCodec} {p : Placement} {head : Option Loc}
    {xs : List UInt32} {ns : List Loc} {mem mem' : Mem} {addr : Nat} {bs : List UInt8}
    (h : ListEnc codec p head xs ns mem) (hlen : nextSize = codec.width)
    (hsep : ∀ a, imageFootprint p (listFootprint ns) a →
      ¬ (addr ≤ a ∧ a < addr + bs.length))
    (hmem : mem' = writeBytes mem addr bs) :
    ListEnc codec p head xs ns mem' := by
  rw [hmem]
  exact ListEnc_frame_aux codec p ns head xs mem addr bs h hlen hsep

theorem ListRep_frame_writeBytes {codec : PointerCodec} {p : Placement}
    {head : Option Loc} {xs : List UInt32} {ns : List Loc} {mem : Mem}
    (h : (ListRep head xs ns).holds (sourceMemOfMem codec p mem))
    (hlen : nextSize = codec.width) {addr : Nat} {bs : List UInt8}
    (hsep : ∀ a, imageFootprint p (listFootprint ns) a →
      ¬ (addr ≤ a ∧ a < addr + bs.length)) :
    (ListRep head xs ns).holds
      (sourceMemOfMem codec p (writeBytes mem addr bs)) :=
  ListRep_frame_aux codec p ns head xs mem addr bs h hlen hsep

/-- The reversal contract's guarantee at the loop exit. -/
theorem ReverseHead_exit {codec : PointerCodec} {p : Placement} {h0 : Heap} {mem0 : Mem}
    {xs : List UInt32} {ns : List Loc} {donePayloads : List UInt32} {doneNodes : List Loc}
    {hcur : Heap} {s : State}
    (hinv : ReverseHead codec p h0 mem0 xs ns donePayloads doneNodes [] [] hcur s) :
    ReversalPost codec p h0 xs ns [] mem0 0
      (.ret (some (.ptr (targetAddress p (optHead doneNodes)))) s.mem) := by
  have hnodesrev : doneNodes.reverse = ns := by simpa using hinv.node_split
  have hnodes : doneNodes = ns.reverse := by
    rw [← hnodesrev, List.reverse_reverse]
  have hpayloads : donePayloads = xs.reverse := by
    have h' : donePayloads.reverse = xs := by simpa using hinv.payload_split
    rw [← h', List.reverse_reverse]
  have hPlaced : Placed (reverseHeap p h0 ns) p s.mem := by
    show Placed (reverseHeapAux p h0 none ns) p s.mem
    rw [← hnodesrev, ← hinv.heap_eq]
    exact hinv.placed
  have hAlloc : AllocPreserved h0 (reverseHeap p h0 ns) :=
    reverseHeapAux_allocPreserved p h0 none ns
  have hOutside : OutsideLinksPreserved h0 (reverseHeap p h0 ns) ns :=
    reverseHeapAux_outsideLinks p h0 none ns
  have hpw_done : ∀ n, n ∈ doneNodes → ∀ n', n' ∈ doneNodes → n ≠ n' →
      (nodeFootprint n).Disjoint (nodeFootprint n') :=
    listRep_pairwise (optHead doneNodes) donePayloads doneNodes _ hinv.done_holds
  have hpw : ∀ n, n ∈ ns → ∀ n', n' ∈ ns → n ≠ n' →
      (nodeFootprint n).Disjoint (nodeFootprint n') := by
    intro n hn n' hn' hne
    have hn1 : n ∈ doneNodes := by rw [hnodes]; exact List.mem_reverse.mpr hn
    have hn1' : n' ∈ doneNodes := by rw [hnodes]; exact List.mem_reverse.mpr hn'
    exact hpw_done n hn1 n' hn1' hne
  have hPayload : PayloadPreserved h0 (reverseHeap p h0 ns) ns :=
    reverseHeapAux_payloadPreserved p h0 none ns (nodeRanges_disjoint hpw)
  have hRep : (ListRep (optHead doneNodes) xs.reverse ns.reverse).holds
      (sourceMemOfMem codec p s.mem) := by
    have h := hinv.done_holds
    rw [hpayloads] at h
    rw [← hnodes]
    exact h
  simp only [ReversalPost]
  exact ⟨optHead doneNodes, rfl, hRep, hPlaced, hAlloc, hPayload, hOutside, hinv.frame⟩

/-! ## Non-triviality witness: a two-node chain at base 1000 -/

/-- The witness placement's base address. -/
def revBase : Nat := 1000

/-- The witness allocation's extent. -/
def revExtent : Nat := 128

/-- One allocation holding both nodes' payloads and links. -/
def revAlloc : Alloc where
  extent := revExtent
  bytes := fun i =>
    if i < 4 then [7, 0, 0, 0].getD i 0
    else if i < 8 then 0
    else if i < 16 then (natToBytes (revBase + 64) nextSize).getD (i - 8) 0
    else if i < 64 then 0
    else if i < 68 then [9, 0, 0, 0].getD (i - 64) 0
    else 0
  init := fun _ => true

/-- The witness heap: one live allocation at identity 0. -/
def revHeap : Heap := Heap.setAlloc Heap.empty 0 revAlloc

/-- The witness placement: identity 0 at `revBase`. -/
def revPlacement : Placement := ⟨fun _ => revBase, [0]⟩

/-- The witness memory: every byte of the allocation at its placed address. -/
def revMem : Mem := (List.range revExtent).map (fun i => (revBase + i, revAlloc.bytes i))

/-- The witness ghost chain: the head node and its successor. -/
def revNodes : List Loc := [⟨0, 0⟩, ⟨0, 64⟩]

/-- The witness codec: it decodes the null encoding and both placed addresses. -/
def revCodec : PointerCodec where
  width := nextSize
  decode := fun bs =>
    if bytesToNat bs = targetAddress revPlacement none then some none
    else if bytesToNat bs = targetAddress revPlacement (some ⟨0, 64⟩) then some (some ⟨0, 64⟩)
    else if bytesToNat bs = targetAddress revPlacement (some ⟨0, 0⟩) then some (some ⟨0, 0⟩)
    else none

/-- The witness memory after both link writes. -/
def revFinalMem : Mem :=
  writeBytes (writeBytes revMem (revBase + nextOffset) (reverseBytes revPlacement none))
    (revBase + 64 + nextOffset) (reverseBytes revPlacement (some ⟨0, 0⟩))

private theorem readByte_revMem {j : Nat} (hj : j < revExtent) :
    readByte revMem (revBase + j) = some (revAlloc.bytes j) :=
  readByte_map_range (List.range revExtent) revBase j revAlloc.bytes
    List.nodup_range (List.mem_range.mpr hj)

private theorem u8_get_eq_getD {l : List UInt8} {k : Nat} (hk : k < l.length) :
    l[k]'hk = l.getD k 0 := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a rest ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih (by simpa using hk)

theorem revPlaced : Placed revHeap revPlacement revMem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [revPlacement] using hid
      refine ⟨revAlloc, ?_⟩
      rw [hid0]
      simp [revHeap, Heap.lookup, Heap.setAlloc]
    · rintro ⟨a, ha⟩
      have hid0 : id = 0 := by
        by_cases hne : id = 0
        · exact hne
        · exfalso
          have hnone : revHeap.lookup id = none := by
            simp [revHeap, Heap.lookup, Heap.setAlloc, Heap.empty, hne]
          rw [hnone] at ha
          cases ha
      rw [hid0]
      simp [revPlacement]
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [revPlacement] using hid
    have h0' : id' = 0 := by simpa [revPlacement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [revPlacement] using hlive
    have ha' : a = revAlloc := by
      have h := ha
      rw [hid0] at h
      have h2 : revAlloc = a := by simpa [revHeap, Heap.lookup, Heap.setAlloc] using h
      exact h2.symm
    rw [ha'] at hi ⊢
    rw [hid0]
    show readByte revMem (revBase + i) =
      if revAlloc.init i = true then some (revAlloc.bytes i) else none
    have hi128 : i < revExtent := hi
    rw [readByte_revMem hi128]
    simp [revAlloc]

theorem revNodeValid : NodeValid revHeap revNodes := by
  intro n hn
  have hcases : n = ⟨0, 0⟩ ∨ n = ⟨0, 64⟩ := by simpa [revNodes] using hn
  intro l hl
  have hlmem : l ∈ nodeFootprint n := hl
  have hlalloc : l.alloc = n.alloc := by
    simp only [nodeFootprint, Footprint.mem_union, Footprint.mem_range_iff] at hlmem
    rcases hlmem with hh | hh
    · exact hh.1
    · exact hh.1
  have hlbound := nodeFootprint_within_record n hl
  have hlook : revHeap.lookup l.alloc = some revAlloc := by
    have hz : l.alloc = 0 := by
      rw [hlalloc]
      rcases hcases with rfl | rfl <;> rfl
    rw [hz]
    simp [revHeap, Heap.lookup, Heap.setAlloc]
  refine ⟨revAlloc, hlook, ?_⟩
  show l.off < revExtent
  have hlt : l.off < n.off + size := hlbound.2
  have hle : n.off + size ≤ revExtent := by
    rcases hcases with rfl | rfl <;> decide
  exact Nat.lt_of_lt_of_le hlt hle

theorem revPlacedNonzero : PlacedNonzero revPlacement revNodes := by
  intro n hn
  have hcases : n = ⟨0, 0⟩ ∨ n = ⟨0, 64⟩ := by simpa [revNodes] using hn
  rcases hcases with rfl | rfl <;> decide

theorem revCodecPlacesOn : CodecPlacesOn revCodec revPlacement revNodes := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · intro n hn
    have hcases : n = ⟨0, 0⟩ ∨ n = ⟨0, 64⟩ := by simpa [revNodes] using hn
    rcases hcases with rfl | rfl <;> decide

theorem revListEnc : ListEnc revCodec revPlacement (some ⟨0, 0⟩) [7, 9] revNodes revMem := by
  have htail : ListEnc revCodec revPlacement (some ⟨0, 64⟩) [9] [⟨0, 64⟩] revMem := by
    refine ListEnc_cons_fold (bs := [0, 0, 0, 0, 0, 0, 0, 0]) (q := none) rfl ?_ ?_ ?_ ?_ ?_
    · decide
    · refine ⟨?_, ?_⟩ <;> decide
    · refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rw [show (u32Bytes 9)[k]'hk = (u32Bytes 9).getD k 0 from u8_get_eq_getD hk]
        have hk4 : k < 4 := by
          have hlen : (u32Bytes 9).length = 4 := by decide
          rw [hlen] at hk
          exact hk
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      · show (readBytes revMem (revPlacement.base 0 + (64 + nextOffset))
          revCodec.width).bind revCodec.decode = some none
        decide
      · decide
    · simp [ListEnc]
    · decide
  refine ListEnc_cons_fold (bs := [40, 4, 0, 0, 0, 0, 0, 0]) (q := some ⟨0, 64⟩)
    rfl ?_ ?_ ?_ htail ?_
  · decide
  · refine ⟨?_, ?_⟩ <;> decide
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [show (u32Bytes 7)[k]'hk = (u32Bytes 7).getD k 0 from u8_get_eq_getD hk]
      have hk4 : k < 4 := by
        have hlen : (u32Bytes 7).length = 4 := by decide
        rw [hlen] at hk
        exact hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · show (readBytes revMem (revPlacement.base 0 + (0 + nextOffset))
        revCodec.width).bind revCodec.decode = some (some ⟨0, 64⟩)
      decide
    · decide
  · decide

/-! ## Axiom report -/

#print axioms optHead
#print axioms nextAddr
#print axioms reverseBytes
#print axioms CodecPlacesOn
#print axioms PlacedNonzero
#print axioms CodecPlacesOn_target
#print axioms allocSetBytes
#print axioms heapSetBytes
#print axioms nextWrite
#print axioms reverseHeapAux
#print axioms reverseHeap
#print axioms lastOpt
#print axioms lastOpt_none_reverse
#print axioms AllocPreserved
#print axioms BytesPreservedAt
#print axioms PayloadPreserved
#print axioms OutsideLinksPreserved
#print axioms LinkFrame
#print axioms ListEnc
#print axioms ListEnc_listRep
#print axioms ListEnc_head
#print axioms ListEnc_pairwise
#print axioms ListEnc_cons_split
#print axioms ListEnc_cons_fold
#print axioms ReversalPre
#print axioms ReversalPost
#print axioms reversalContract
#print axioms ReverseHead
#print axioms NodeValid_nextWrite
#print axioms reverseHeapAux_allocPreserved
#print axioms reverseHeapAux_payloadPreserved
#print axioms reverseHeapAux_outsideLinks
#print axioms reverseHeapAux_placed
#print axioms reverseHeapAux_append_single
#print axioms ListEnc_frame
#print axioms ListRep_frame_writeBytes
#print axioms ReverseHead_exit
#print axioms revBase
#print axioms revExtent
#print axioms revAlloc
#print axioms revHeap
#print axioms revPlacement
#print axioms revMem
#print axioms revNodes
#print axioms revCodec
#print axioms revFinalMem
#print axioms revPlaced
#print axioms revNodeValid
#print axioms revPlacedNonzero
#print axioms revCodecPlacesOn
/-- The two-node witness heap, in the fold's own vocabulary: the fold writes
node 0's link to null and then node 1's link to node 0. -/
theorem revFinalHeap :
    reverseHeap revPlacement revHeap revNodes =
      nextWrite revPlacement
        (nextWrite revPlacement revHeap ⟨0, 0⟩ none) ⟨0, 64⟩ (some ⟨0, 0⟩) := by
  show reverseHeapAux revPlacement revHeap none [⟨0, 0⟩, ⟨0, 64⟩] = _
  rw [reverseHeapAux_cons, reverseHeapAux_cons, reverseHeapAux_nil]

#print axioms revListEnc
#print axioms revFinalHeap

end Zjson.Representation
