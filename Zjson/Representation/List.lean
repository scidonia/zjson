/-
The exclusive list representation over the pinned node record.

A node is `extern struct { payload: u32, next: ?*Node }`, laid out at the pinned
offsets. This module gives the target's total little-endian payload encoding,
the per-node and whole-sequence footprints that a ghost node sequence fixes, the
node field assertion and the list representation predicate built from it, and
the target-level node and list claims. It also states the rules that unfold,
fold, and classify the representation, that exclude a repeated node through the
separating conjunction, and that interpret the representation as the target
claim over the same abstract list and ghost sequence.
-/

import Zjson.Memory.Assertion
import Zjson.Memory.Interpret
import Zjson.Surface.Record

namespace Zjson.Representation

open Zjson.Core
open Zjson.Memory
open Zjson.Semantics.Model (Heap Alloc)
open Zjson.Lowering.Rel (Placement Placed)
open LeanLLVM (Claim bytes star Mem readByte readBytes emptyRegion)
open Zjson.Surface.Record

/-! ## Payload encoding and footprints -/

def u32Bytes (x : UInt32) : List UInt8 :=
  LeanLLVM.natToBytes x.toNat payloadSize

def nodeFootprint (n : Loc) : Footprint :=
  (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
    (Footprint.range n.alloc (n.off + nextOffset) nextSize)

def listFootprint : List Loc → Footprint
  | [] => Footprint.empty
  | n :: ns => (nodeFootprint n).union (listFootprint ns)

/-! ## Node fields, the list representation, and node validity -/

def NodeFields (n : Loc) (x : UInt32) (next : Option Loc) : Assertion :=
  Assertion.star
    (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x))
    (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next)

def listHolds : Option Loc → List UInt32 → List Loc → SourceMem → Prop
  | none, [], [] => fun _ => True
  | some head, x :: xs, n :: ns => fun m =>
      head = n ∧ ∃ q : Option Loc,
        (NodeFields n x q).holds m ∧ listHolds q xs ns m ∧
          (NodeFields n x q).fp.Disjoint (listFootprint ns)
  | _, _, _ => fun _ => False
termination_by _ _ ns => ns.length

def ListRep (head : Option Loc) (xs : List UInt32) (ns : List Loc) : Assertion where
  fp := listFootprint ns
  holds := listHolds head xs ns

def NodeValid (h : Heap) (ns : List Loc) : Prop :=
  ∀ n, n ∈ ns → FootprintValid h (nodeFootprint n)

/-! ## Target node and list claims -/

def nodeClaim (codec : PointerCodec) (p : Placement) (n : Loc) (x : UInt32)
    (next : Option Loc) : Claim :=
  star (bytes (p.base n.alloc + n.off + payloadOffset) (u32Bytes x))
    (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next)

def ListClaim (codec : PointerCodec) (p : Placement) :
    Option Loc → List UInt32 → List Loc → Claim
  | none, [], [] => pureClaim True
  | some head, x :: xs, n :: ns =>
      { holds := fun mem => head = n ∧ ∃ q : Option Loc,
          (star (nodeClaim codec p n x q) (ListClaim codec p q xs ns)).holds mem
        foot := imageFootprint p (listFootprint (n :: ns)) }
  | _, _, ns => { holds := fun _ => False, foot := imageFootprint p (listFootprint ns) }
termination_by _ _ ns => ns.length

/-! ## Encoding width and node-footprint arithmetic -/

theorem u32Bytes_length (x : UInt32) : (u32Bytes x).length = payloadSize :=
  LeanLLVM.natToBytes_length x.toNat payloadSize

theorem u32Bytes_zero : u32Bytes 0 = [0, 0, 0, 0] := by
  decide

theorem nodeFootprint_extent (n : Loc) : (nodeFootprint n).extent = payloadSize + nextSize := by
  show ((Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
      (Footprint.range n.alloc (n.off + nextOffset) nextSize)).extent = payloadSize + nextSize
  rw [Footprint.extent_union, Footprint.range_extent, Footprint.range_extent]

theorem nodeFootprint_within_record (n : Loc) {l : Loc} (h : l ∈ nodeFootprint n) :
    n.off ≤ l.off ∧ l.off < n.off + size := by
  have hle : n.off + payloadOffset + payloadSize ≤ n.off + nextOffset :=
    calc n.off + payloadOffset + payloadSize = n.off + (payloadOffset + payloadSize) :=
          Nat.add_assoc n.off payloadOffset payloadSize
      _ ≤ n.off + nextOffset := Nat.add_le_add_left payload_fits_before_next n.off
  have hsize : n.off + nextOffset + nextSize = n.off + size := by
    rw [size_eq, Nat.add_assoc]
  show n.off ≤ l.off ∧ l.off < n.off + size
  rw [show nodeFootprint n =
    (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
      (Footprint.range n.alloc (n.off + nextOffset) nextSize) from rfl,
    Footprint.mem_union] at h
  rcases h with h | h
  · obtain ⟨-, h1, h2⟩ := Footprint.mem_range_iff.mp h
    constructor
    · exact Nat.le_trans (Nat.le_add_right n.off payloadOffset) h1
    · refine Nat.lt_of_lt_of_le h2 ?_
      rw [← hsize]
      exact Nat.le_trans hle (Nat.le_add_right (n.off + nextOffset) nextSize)
  · obtain ⟨-, h1, h2⟩ := Footprint.mem_range_iff.mp h
    constructor
    · exact Nat.le_trans (Nat.le_add_right n.off nextOffset) h1
    · exact Nat.lt_of_lt_of_le h2 (Nat.le_of_eq hsize)

theorem nodeFootprint_disjoint (n : Loc) :
    (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).Disjoint
      (Footprint.range n.alloc (n.off + nextOffset) nextSize) := by
  intro l hl hq
  obtain ⟨-, h1, h2⟩ := Footprint.mem_range_iff.mp hl
  obtain ⟨-, h3, h4⟩ := Footprint.mem_range_iff.mp hq
  have h : n.off + payloadOffset + payloadSize ≤ n.off + nextOffset :=
    calc n.off + payloadOffset + payloadSize = n.off + (payloadOffset + payloadSize) :=
          Nat.add_assoc n.off payloadOffset payloadSize
      _ ≤ n.off + nextOffset := Nat.add_le_add_left payload_fits_before_next n.off
  exact Nat.lt_irrefl l.off (Nat.lt_of_lt_of_le h2 (Nat.le_trans h h3))

theorem mem_nodeFootprint_self (n : Loc) : n ∈ nodeFootprint n := by
  rw [show nodeFootprint n =
    (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
      (Footprint.range n.alloc (n.off + nextOffset) nextSize) from rfl,
    Footprint.mem_union, Footprint.mem_range_iff]
  refine Or.inl ⟨rfl, ?_, ?_⟩
  · simp [payloadOffset_eq]
  · show n.off < n.off + payloadOffset + payloadSize
    have h := Nat.add_lt_add_left (show 0 < payloadOffset + payloadSize by decide) n.off
    simpa only [Nat.add_zero, Nat.add_assoc] using h

/-! ## Node field footprints, independence, and holding -/

theorem nodeFields_fp (n : Loc) (x : UInt32) (next : Option Loc) :
    (NodeFields n x next).fp = nodeFootprint n := by
  show (Assertion.star (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x))
      (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next)).fp = nodeFootprint n
  rw [Assertion.star_fp, Assertion.scalarField_fp, Assertion.pointerField_fp, u32Bytes_length]
  rfl

theorem nodeFields_payload_fp (n : Loc) (x : UInt32) :
    (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x)).fp =
      Footprint.range n.alloc (n.off + payloadOffset) payloadSize := by
  rw [Assertion.scalarField_fp, u32Bytes_length]

theorem nodeFields_next_fp (n : Loc) (next : Option Loc) :
    (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next).fp =
      Footprint.range n.alloc (n.off + nextOffset) nextSize := by
  rw [Assertion.pointerField_fp]

theorem nodeFields_fp_independent (n : Loc) (x x' : UInt32) (next next' : Option Loc) :
    (NodeFields n x next).fp = (NodeFields n x' next').fp := by
  rw [nodeFields_fp, nodeFields_fp]

theorem nodeFields_disjoint (n : Loc) (x : UInt32) (next : Option Loc) :
    (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x)).fp.Disjoint
      (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next).fp := by
  rw [Assertion.scalarField_fp, Assertion.pointerField_fp, u32Bytes_length]
  exact nodeFootprint_disjoint n

theorem nodeFields_holds_iff (n : Loc) (x : UInt32) (next : Option Loc) (m : SourceMem) :
    (NodeFields n x next).holds m ↔
      (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x)).holds m ∧
      (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next).holds m ∧
      (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x)).fp.Disjoint
        (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next).fp := by
  simp only [NodeFields, Assertion.star]

/-! ## List-footprint membership and validity -/

theorem listFootprint_nil : listFootprint [] = Footprint.empty := rfl

theorem listFootprint_cons (n : Loc) (ns : List Loc) :
    listFootprint (n :: ns) = (nodeFootprint n).union (listFootprint ns) := rfl

theorem mem_listFootprint {l : Loc} {ns : List Loc} :
    l ∈ listFootprint ns ↔ ∃ n, n ∈ ns ∧ l ∈ nodeFootprint n := by
  induction ns with
  | nil =>
    rw [listFootprint_nil]
    constructor
    · intro h; exact absurd h (Footprint.mem_empty l)
    · rintro ⟨n, hn, -⟩; exact absurd hn (by simp)
  | cons n ns ih =>
    rw [listFootprint_cons, Footprint.mem_union, ih]
    constructor
    · rintro (h | ⟨m, hm, hm'⟩)
      · exact ⟨n, List.mem_cons_self, h⟩
      · exact ⟨m, List.mem_cons_of_mem n hm, hm'⟩
    · rintro ⟨m, hm, hm'⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl hm'
      · exact Or.inr ⟨m, hm, hm'⟩

theorem mem_listFootprint_of_mem {n : Loc} {ns : List Loc} (h : n ∈ ns) :
    n ∈ listFootprint ns :=
  mem_listFootprint.mpr ⟨n, h, mem_nodeFootprint_self n⟩

theorem disjoint_empty (fp : Footprint) : fp.Disjoint Footprint.empty := by
  intro l _ hl
  exact Footprint.mem_empty l hl

theorem footprintValid_listFootprint {h : Heap} {ns : List Loc}
    (hv : NodeValid h ns) : FootprintValid h (listFootprint ns) := by
  intro l hl
  obtain ⟨n, hn, hln⟩ := mem_listFootprint.mp hl
  exact hv n hn l hln

/-! ## Empty, singleton, and two-node unfold and fold rules -/

theorem ListRep_nil : ListRep none [] [] = Assertion.pure True := by
  simp [ListRep, listHolds, Assertion.pure, listFootprint_nil]

theorem ListRep_fp (head : Option Loc) (xs : List UInt32) (ns : List Loc) :
    (ListRep head xs ns).fp = listFootprint ns := rfl

theorem ListRep_nil_holds (m : SourceMem) : (ListRep none [] []).holds m ↔ True := by
  rw [ListRep_nil]
  simp [Assertion.pure]

theorem ListRep_cons_unfold {head : Loc} {x : UInt32} {xs : List UInt32} {n : Loc} {ns : List Loc} {m : SourceMem} :
    (ListRep (some head) (x :: xs) (n :: ns)).holds m ↔ head = n ∧ ∃ q : Option Loc,
      (Assertion.star (NodeFields n x q) (ListRep q xs ns)).holds m := by
  simp [ListRep, listHolds, Assertion.star_holds_iff]

theorem ListRep_cons_fold {head : Loc} {x : UInt32} {xs : List UInt32} {n : Loc} {ns : List Loc} {m : SourceMem} {q : Option Loc}
    (hid : head = n) (hstar : (Assertion.star (NodeFields n x q) (ListRep q xs ns)).holds m) :
    (ListRep (some head) (x :: xs) (n :: ns)).holds m := by
  exact ListRep_cons_unfold.mpr ⟨hid, q, hstar⟩

theorem ListRep_cons_head_eq {head : Loc} {x : UInt32} {xs : List UInt32} {n : Loc} {ns : List Loc} {m : SourceMem}
    (h : (ListRep (some head) (x :: xs) (n :: ns)).holds m) : head = n := by
  exact (ListRep_cons_unfold.mp h).1

theorem ListRep_cons_succ {head : Loc} {x : UInt32} {xs : List UInt32} {n : Loc} {ns : List Loc} {m : SourceMem}
    (h : (ListRep (some head) (x :: xs) (n :: ns)).holds m) :
    ∃ q : Option Loc, (Assertion.star (NodeFields n x q) (ListRep q xs ns)).holds m := by
  exact (ListRep_cons_unfold.mp h).2

theorem ListRep_cons_fp (head : Loc) (x : UInt32) (xs : List UInt32) (n : Loc) (ns : List Loc) (q : Option Loc) :
    (ListRep (some head) (x :: xs) (n :: ns)).fp = (NodeFields n x q).fp.union (ListRep q xs ns).fp := by
  rw [ListRep_fp, ListRep_fp, nodeFields_fp]
  rfl

theorem ListRep_nil_tail {q : Option Loc} {m : SourceMem} :
    (ListRep q [] []).holds m ↔ q = none := by
  cases q with
  | none => simp [ListRep, listHolds]
  | some z => simp [ListRep, listHolds]

theorem ListRep_singleton_unfold {head : Loc} {x : UInt32} {n : Loc} {m : SourceMem} :
    (ListRep (some head) [x] [n]).holds m ↔ head = n ∧ (NodeFields n x none).holds m := by
  rw [ListRep_cons_unfold]
  constructor
  · rintro ⟨hid, q, hNF, htail, -⟩
    have hq : q = none := ListRep_nil_tail.mp htail
    subst q
    exact ⟨hid, hNF⟩
  · rintro ⟨hid, hNF⟩
    exact ⟨hid, none, hNF, (ListRep_nil_holds m).mpr trivial, disjoint_empty _⟩

theorem ListRep_singleton_fold {head : Loc} {x : UInt32} {n : Loc} {m : SourceMem} (hid : head = n)
    (hn : (NodeFields n x none).holds m) : (ListRep (some head) [x] [n]).holds m := by
  exact ListRep_singleton_unfold.mpr ⟨hid, hn⟩

theorem ListRep_two_unfold {head : Loc} {x y : UInt32} {n₁ n₂ : Loc} {m : SourceMem} :
    (ListRep (some head) [x, y] [n₁, n₂]).holds m ↔ head = n₁ ∧ ∃ q : Option Loc,
      (Assertion.star (NodeFields n₁ x q) (ListRep q [y] [n₂])).holds m := by
  exact ListRep_cons_unfold

theorem ListRep_two_fold {head : Loc} {x y : UInt32} {n₁ n₂ : Loc} {m : SourceMem} {q : Option Loc} (hid : head = n₁)
    (hstar : (Assertion.star (NodeFields n₁ x q) (ListRep q [y] [n₂])).holds m) :
    (ListRep (some head) [x, y] [n₁, n₂]).holds m := by
  exact ListRep_two_unfold.mpr ⟨hid, q, hstar⟩

/-! ## Shape classification and duplicate exclusion -/

theorem ListRep_inhabited_shape {head : Option Loc} {xs : List UInt32} {ns : List Loc} {m : SourceMem}
    (h : (ListRep head xs ns).holds m) : (head = none ∧ xs = [] ∧ ns = []) ∨
      ∃ (h₀ : Loc) (x : UInt32) (xs₀ : List UInt32) (n : Loc) (ns₀ : List Loc),
        head = some h₀ ∧ xs = x :: xs₀ ∧ ns = n :: ns₀ := by
  rcases head with _ | h₀ <;> rcases xs with _ | ⟨x, xs₀⟩ <;> rcases ns with _ | ⟨n, ns₀⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp only [ListRep, listHolds] at h
  · simp only [ListRep, listHolds] at h
  · simp only [ListRep, listHolds] at h
  · simp only [ListRep, listHolds] at h
  · simp only [ListRep, listHolds] at h
  · simp only [ListRep, listHolds] at h
  · exact Or.inr ⟨h₀, x, xs₀, n, ns₀, rfl, rfl, rfl⟩

theorem ListRep_other_holds_false {head : Option Loc} {xs : List UInt32} {ns : List Loc} {m : SourceMem}
    (hnot : ¬ ((head = none ∧ xs = [] ∧ ns = []) ∨
      ∃ (h₀ : Loc) (x : UInt32) (xs₀ : List UInt32) (n : Loc) (ns₀ : List Loc),
        head = some h₀ ∧ xs = x :: xs₀ ∧ ns = n :: ns₀)) : ¬ (ListRep head xs ns).holds m := by
  intro h
  exact hnot (ListRep_inhabited_shape h)

theorem ListRep_nodup {head : Option Loc} {xs : List UInt32} {ns : List Loc} {m : SourceMem}
    (h : (ListRep head xs ns).holds m) : ns.Nodup := by
  induction ns generalizing head xs with
  | nil => exact List.nodup_nil
  | cons n ns ih =>
      rw [List.nodup_cons]
      rcases head with _ | h₀
      · simp only [ListRep, listHolds] at h
      · rcases xs with _ | ⟨x, xs₀⟩
        · simp only [ListRep, listHolds] at h
        · rw [ListRep_cons_unfold] at h
          obtain ⟨-, q, hNF, htail, hdisj⟩ := h
          rw [nodeFields_fp] at hdisj
          rw [ListRep_fp] at hdisj
          refine ⟨?_, ih (head := q) (xs := xs₀) htail⟩
          intro hn
          exact hdisj n (mem_nodeFootprint_self n) (mem_listFootprint_of_mem hn)

theorem ListRep_holds_false_of_not_nodup {head : Option Loc} {xs : List UInt32} {ns : List Loc} {m : SourceMem}
    (h : ¬ ns.Nodup) : ¬ (ListRep head xs ns).holds m := by
  intro hh
  exact h (ListRep_nodup hh)

/-! ## Node claims and their interpretation -/

theorem nodeClaim_fields_disjoint {codec : PointerCodec} {p : Placement} {n : Loc}
    {x : UInt32} {next : Option Loc} (hwidth : nextSize = codec.width) :
    ∀ a, (bytes (p.base n.alloc + n.off + payloadOffset) (u32Bytes x)).foot a →
      (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next).foot a → False := by
  have _hwidth : nextSize = codec.width := hwidth
  intro a ha hb
  change LeanLLVM.extent (p.base n.alloc + n.off + payloadOffset) (u32Bytes x).length a at ha
  change LeanLLVM.extent (p.base n.alloc + n.off + nextOffset) codec.width a at hb
  rw [LeanLLVM.extent_iff] at ha hb
  obtain ⟨-, ha2⟩ := ha
  obtain ⟨hb1, -⟩ := hb
  rw [u32Bytes_length] at ha2
  have hle : p.base n.alloc + n.off + payloadOffset + payloadSize ≤
      p.base n.alloc + n.off + nextOffset :=
    calc p.base n.alloc + n.off + payloadOffset + payloadSize
        = p.base n.alloc + n.off + (payloadOffset + payloadSize) :=
          Nat.add_assoc (p.base n.alloc + n.off) payloadOffset payloadSize
      _ ≤ p.base n.alloc + n.off + nextOffset :=
          Nat.add_le_add_left payload_fits_before_next (p.base n.alloc + n.off)
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha2 (Nat.le_trans hle hb1))

theorem nodeClaim_foot_iff {codec : PointerCodec} {p : Placement} {n : Loc} {x : UInt32}
    {next : Option Loc} (hwidth : nextSize = codec.width) (a : Nat) :
    (nodeClaim codec p n x next).foot a ↔ imageFootprint p (nodeFootprint n) a := by
  rw [show nodeFootprint n =
    (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
      (Footprint.range n.alloc (n.off + nextOffset) nextSize) from rfl,
    imageFootprint_union, imageFootprint_range, imageFootprint_range]
  simp only [nodeClaim, LeanLLVM.star, bytes, pointerClaim, LeanLLVM.atomExtent,
    u32Bytes_length, hwidth, Nat.add_assoc]

theorem bytes_holds_present {a : Nat} {bs : List UInt8} {mem : Mem}
    (h : (bytes a bs).holds mem) : (presentBytes a bs.length).holds mem := by
  intro k hk
  have hr : readBytes mem a bs.length = some bs := h
  rw [LeanLLVM.readByte_of_readBytes hr hk]
  exact Option.isSome_some

theorem nodeFields_interpret_agrees (codec : PointerCodec) (p : Placement) (n : Loc)
    (x : UInt32) (next : Option Loc) (hwidth : nextSize = codec.width) :
    ClaimAgrees (interpret codec p (NodeFields n x next)) (nodeClaim codec p n x next) := by
  constructor
  · intro mem
    show (NodeFields n x next).holds (sourceMemOfMem codec p mem) ↔
      (nodeClaim codec p n x next).holds mem
    rw [show NodeFields n x next =
        Assertion.star (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x))
          (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next) from rfl,
      Assertion.star_holds_iff]
    show ((Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x)).holds
          (sourceMemOfMem codec p mem) ∧
        (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next).holds
          (sourceMemOfMem codec p mem) ∧
        (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x)).fp.Disjoint
          (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next).fp) ↔
      (LeanLLVM.Disjoint
          (bytes (p.base n.alloc + n.off + payloadOffset) (u32Bytes x)).foot
          (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next).foot ∧
        (bytes (p.base n.alloc + n.off + payloadOffset) (u32Bytes x)).holds mem ∧
        (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next).holds mem)
    constructor
    · rintro ⟨hs, hp, _⟩
      exact ⟨nodeClaim_fields_disjoint hwidth,
        ((interpret_scalarField_agrees codec p n.alloc (n.off + payloadOffset) (u32Bytes x)).1 mem).mp hs,
        ((interpret_pointerField_agrees codec p n.alloc (n.off + nextOffset) nextSize next hwidth).1 mem).mp hp⟩
    · rintro ⟨_, hb, hpb⟩
      exact ⟨((interpret_scalarField_agrees codec p n.alloc (n.off + payloadOffset) (u32Bytes x)).1 mem).mpr hb,
        ((interpret_pointerField_agrees codec p n.alloc (n.off + nextOffset) nextSize next hwidth).1 mem).mpr hpb,
        nodeFields_disjoint n x next⟩
  · intro a
    show imageFootprint p (NodeFields n x next).fp a ↔ (nodeClaim codec p n x next).foot a
    rw [show NodeFields n x next =
        Assertion.star (Assertion.scalarField n.alloc (n.off + payloadOffset) (u32Bytes x))
          (Assertion.pointerField n.alloc (n.off + nextOffset) nextSize next) from rfl,
      Assertion.star_fp, Assertion.scalarField_fp, Assertion.pointerField_fp,
      u32Bytes_length, nodeClaim_foot_iff hwidth]
    rfl

theorem nodeFields_payload_present {codec : PointerCodec} {p : Placement} {n : Loc} {x : UInt32} {next : Option Loc} {mem : Mem}
    (h : (nodeClaim codec p n x next).holds mem) :
    (presentBytes (p.base n.alloc + n.off + payloadOffset) payloadSize).holds mem := by
  have hstar : LeanLLVM.Disjoint
      (bytes (p.base n.alloc + n.off + payloadOffset) (u32Bytes x)).foot
      (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next).foot ∧
      (bytes (p.base n.alloc + n.off + payloadOffset) (u32Bytes x)).holds mem ∧
      (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next).holds mem := h
  have hb := bytes_holds_present (a := p.base n.alloc + n.off + payloadOffset)
    (bs := u32Bytes x) (mem := mem) hstar.2.1
  rwa [u32Bytes_length] at hb

/-! ## List claim footprint and whole-list interpretation -/

theorem imageFootprint_empty_iff (p : Placement) (a : Nat) :
    imageFootprint p Footprint.empty a ↔ emptyRegion a := by
  rw [show emptyRegion a = False from rfl]
  exact ⟨fun h => imageFootprint_empty p a h, fun h => False.elim h⟩

theorem ListClaim_foot_iff (codec : PointerCodec) (p : Placement)
    (head : Option Loc) (xs : List UInt32) (ns : List Loc) (a : Nat) :
    (ListClaim codec p head xs ns).foot a ↔ imageFootprint p (listFootprint ns) a := by
  cases ns with
  | nil => cases head <;> cases xs <;> simp [ListClaim, pureClaim, listFootprint_nil, imageFootprint_empty_iff]
  | cons n ns =>
    cases head with
    | none => simp [ListClaim]
    | some h => cases xs with
      | nil => simp [ListClaim]
      | cons x xs => simp [ListClaim]

theorem sourceDisjoint_of_imageDisjoint {p : Placement} {fp fq : Footprint}
    (h : ImageDisjoint p fp fq) : fp.Disjoint fq := by
  intro l hl hq
  exact h (p.base l.alloc + l.off) ⟨l, hl, rfl⟩ ⟨l, hq, rfl⟩

theorem interpret_listRep_agrees {codec : PointerCodec} {p : Placement} {h : Heap}
    {mem : Mem} {head : Option Loc} {xs : List UInt32} {ns : List Loc}
    (hp : Placed h p mem) (hwidth : nextSize = codec.width) (hvalid : NodeValid h ns) :
    ClaimAgrees (interpret codec p (ListRep head xs ns)) (ListClaim codec p head xs ns) := by
  induction ns generalizing head xs with
  | nil =>
    cases head with
    | none =>
      cases xs with
      | nil =>
        simp only [ListClaim]
        rw [ListRep_nil]
        exact interpret_pure_agrees codec p True
      | cons x xs => refine ⟨fun m => ?_, fun a => ?_⟩ <;> simp [ListRep, listHolds, ListClaim, interpret]
    | some z =>
      cases xs with
      | nil =>
        refine ⟨fun m => ?_, fun a => ?_⟩ <;>
          simp [ListRep, listHolds, ListClaim, interpret]
      | cons x xs => refine ⟨fun m => ?_, fun a => ?_⟩ <;> simp [ListRep, listHolds, ListClaim, interpret]
  | cons n ns ih =>
    cases head with
    | none =>
      cases xs with
      | nil => refine ⟨fun m => ?_, fun a => ?_⟩ <;> simp [ListRep, listHolds, ListClaim, interpret]
      | cons x xs => refine ⟨fun m => ?_, fun a => ?_⟩ <;> simp [ListRep, listHolds, ListClaim, interpret]
    | some hd =>
      cases xs with
      | nil => refine ⟨fun m => ?_, fun a => ?_⟩ <;> simp [ListRep, listHolds, ListClaim, interpret]
      | cons x xs =>
        have htail : NodeValid h ns := fun m hm => hvalid m (List.mem_cons_of_mem n hm)
        refine ⟨?_, ?_⟩
        · intro m
          change (ListRep (some hd) (x :: xs) (n :: ns)).holds
            (sourceMemOfMem codec p m) ↔
            (ListClaim codec p (some hd) (x :: xs) (n :: ns)).holds m
          rw [ListRep_cons_unfold]
          simp only [ListClaim]
          change (hd = n ∧ ∃ q : Option Loc,
              (NodeFields n x q).holds (sourceMemOfMem codec p m) ∧
              (ListRep q xs ns).holds (sourceMemOfMem codec p m) ∧
              (NodeFields n x q).fp.Disjoint (listFootprint ns)) ↔
            (hd = n ∧ ∃ q : Option Loc,
              (LeanLLVM.Disjoint (nodeClaim codec p n x q).foot (ListClaim codec p q xs ns).foot ∧
               (nodeClaim codec p n x q).holds m ∧ (ListClaim codec p q xs ns).holds m))
          constructor
          · rintro ⟨hid, q, hnf, hlr, hdisj⟩
            refine ⟨hid, q, ?_,
              ((nodeFields_interpret_agrees codec p n x q hwidth).1 m).mp hnf,
              ((ih (head := q) (xs := xs) htail).1 m).mp hlr⟩
            intro a h1 h2
            have hf : imageFootprint p (NodeFields n x q).fp a := by
              rw [nodeFields_fp]
              exact (nodeClaim_foot_iff hwidth a).mp h1
            have hg : imageFootprint p (listFootprint ns) a :=
              (ListClaim_foot_iff codec p q xs ns a).mp h2
            have hhead : FootprintValid h (NodeFields n x q).fp := by
              rw [nodeFields_fp]
              exact hvalid n List.mem_cons_self
            have htf : FootprintValid h (listFootprint ns) :=
              footprintValid_listFootprint htail
            exact imageDisjoint_of_separated (P := NodeFields n x q)
              (Q := ListRep q xs ns) hp hhead htf hdisj a hf hg
          · rintro ⟨hid, q, htgt, hnc, hlc⟩
            refine ⟨hid, q,
              ((nodeFields_interpret_agrees codec p n x q hwidth).1 m).mpr hnc,
              ((ih (head := q) (xs := xs) htail).1 m).mpr hlc, ?_⟩
            refine sourceDisjoint_of_imageDisjoint (p := p) ?_
            intro a hf hg
            exact htgt a (by rw [nodeFields_fp] at hf; exact (nodeClaim_foot_iff hwidth a).mpr hf)
              ((ListClaim_foot_iff codec p q xs ns a).mpr hg)
        · intro a
          change imageFootprint p (ListRep (some hd) (x :: xs) (n :: ns)).fp a ↔
            (ListClaim codec p (some hd) (x :: xs) (n :: ns)).foot a
          rw [ListRep_fp]
          exact (ListClaim_foot_iff codec p (some hd) (x :: xs) (n :: ns) a).symm

/-! ## Non-triviality witness -/

private def wAlloc : Alloc :=
  ⟨80,
    (fun i => if i = 0 then 7 else if i = 8 then 64 else if i = 64 then 7 else 0),
    (fun _ => true)⟩

private def wHeap : Heap :=
  Zjson.Semantics.Model.Heap.setAlloc
    Zjson.Semantics.Model.Heap.empty 0 wAlloc

private def wPlacement : Placement := ⟨fun _ => 1000, [0]⟩

private def wMem : Mem :=
  (List.range 80).map (fun k => (1000 + k, wAlloc.bytes k))

private def wCodec : PointerCodec where
  width := 8
  decode := fun bs =>
    match bs with
    | [0, 0, 0, 0, 0, 0, 0, 0] => some none
    | [64, 0, 0, 0, 0, 0, 0, 0] => some (some ⟨0, 64⟩)
    | _ => none

private theorem readByte_wMem {j : Nat} (hj : j < 80) :
    readByte wMem (1000 + j) = some (wAlloc.bytes j) := by
  exact readByte_map_range (List.range 80) 1000 j wAlloc.bytes List.nodup_range
    (List.mem_range.mpr hj)

private theorem wPlaced : Placed wHeap wPlacement wMem := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [wPlacement] using hid
      refine ⟨wAlloc, ?_⟩
      rw [hid0]
      simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
        Zjson.Semantics.Model.Heap.setAlloc]
    · rintro ⟨a, ha⟩
      have hid0 : id = 0 := by
        by_cases hne : id = 0
        · exact hne
        · exfalso
          have hnone : wHeap.lookup id = none := by
            simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
              Zjson.Semantics.Model.Heap.setAlloc,
              Zjson.Semantics.Model.Heap.empty, hne]
          rw [hnone] at ha
          cases ha
      rw [hid0]
      simp [wPlacement]
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [wPlacement] using hid
    have h0' : id' = 0 := by simpa [wPlacement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [wPlacement] using hlive
    have ha' : a = wAlloc := by
      have h := ha
      rw [hid0] at h
      have h2 : wAlloc = a := by
        simpa [wHeap, Zjson.Semantics.Model.Heap.lookup,
          Zjson.Semantics.Model.Heap.setAlloc] using h
      exact h2.symm
    rw [ha'] at hi
    rw [hid0, ha']
    change readByte wMem (1000 + i) = if wAlloc.init i = true then some (wAlloc.bytes i) else none
    have hi80 : i < 80 := by simpa [wAlloc] using hi
    rw [readByte_wMem hi80]
    simp [wAlloc]

private theorem wNodeValid : NodeValid wHeap [⟨0, 0⟩, ⟨0, 64⟩] := by
  intro n hn
  have hcases : n = ⟨0, 0⟩ ∨ n = ⟨0, 64⟩ := by
    simpa using hn
  intro l hl
  have hlmem : l ∈ nodeFootprint n := hl
  have hlalloc : l.alloc = n.alloc := by
    simp only [nodeFootprint, Footprint.mem_union, Footprint.mem_range_iff] at hlmem
    rcases hlmem with hh | hh
    · exact hh.1
    · exact hh.1
  have hlbound := nodeFootprint_within_record n hl
  have hlook : wHeap.lookup l.alloc = some wAlloc := by
    have hz : l.alloc = 0 := by
      rw [hlalloc]
      rcases hcases with rfl | rfl <;> rfl
    rw [hz]
    simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
      Zjson.Semantics.Model.Heap.setAlloc]
  refine ⟨wAlloc, hlook, ?_⟩
  show l.off < 80
  have hn_off : n.off ≤ 64 := by
    rcases hcases with rfl | rfl <;> simp
  have hlt : l.off < n.off + size := hlbound.2
  have hle : n.off + size ≤ 80 :=
    Nat.le_trans (Nat.add_le_add_right hn_off size) (by simp [size])
  exact Nat.lt_of_lt_of_le hlt hle

private theorem wZigNode0 :
    (NodeFields ⟨0, 0⟩ 7 (some ⟨0, 64⟩)).holds (sourceMemOf wCodec wHeap) := by
  have hlk : wHeap.lookup 0 = some wAlloc := by
    simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
      Zjson.Semantics.Model.Heap.setAlloc]
  refine ⟨?_, ?_, nodeFields_disjoint _ _ _⟩
  · intro k hk
    have hbytes : u32Bytes 7 = [7, 0, 0, 0] := by decide
    simp only [hbytes] at hk ⊢
    have hk4 : k < 4 := hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp [sourceMemOf, sourceByte?, hlk, wAlloc, payloadOffset]
  · show (sourceReadBytes wHeap 0 8 wCodec.width).bind wCodec.decode = some (some ⟨0, 64⟩)
    rw [show wCodec.width = 8 from rfl]
    decide

private theorem wZigNode64 :
    (NodeFields ⟨0, 64⟩ 7 none).holds (sourceMemOf wCodec wHeap) := by
  have hlk : wHeap.lookup 0 = some wAlloc := by
    simp [wHeap, Zjson.Semantics.Model.Heap.lookup,
      Zjson.Semantics.Model.Heap.setAlloc]
  refine ⟨?_, ?_, nodeFields_disjoint _ _ _⟩
  · intro k hk
    have hbytes : u32Bytes 7 = [7, 0, 0, 0] := by decide
    simp only [hbytes] at hk ⊢
    have hk4 : k < 4 := hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp [sourceMemOf, sourceByte?, hlk, wAlloc, payloadOffset]
  · show (sourceReadBytes wHeap 0 72 wCodec.width).bind wCodec.decode = some none
    rw [show wCodec.width = 8 from rfl]
    decide

private theorem wZigList :
    (ListRep (some ⟨0, 0⟩) [7, 7] [⟨0, 0⟩, ⟨0, 64⟩]).holds
      (sourceMemOf wCodec wHeap) := by
  refine ListRep_two_fold (q := some ⟨0, 64⟩) rfl ?_
  refine ⟨wZigNode0, ?_, ?_⟩
  · exact ListRep_singleton_fold rfl wZigNode64
  · rw [nodeFields_fp, ListRep_fp]
    decide

example : u32Bytes 7 = [7, 0, 0, 0] := by decide

example : u32Bytes 0x01020304 = [4, 3, 2, 1] := by decide

example : (ListRep none [] []).holds (sourceMemOf wCodec wHeap) := by
  rw [ListRep_nil]
  trivial

example : (ListRep (some ⟨0, 64⟩) [7] [⟨0, 64⟩]).holds (sourceMemOf wCodec wHeap) :=
  ListRep_singleton_fold rfl wZigNode64

example : (ListRep (some ⟨0, 0⟩) [7, 7] [⟨0, 0⟩, ⟨0, 64⟩]).holds
    (sourceMemOf wCodec wHeap) :=
  wZigList

example : ([⟨0, 0⟩, ⟨0, 64⟩] : List Loc).Nodup :=
  ListRep_nodup wZigList

example : ¬ (ListRep none [7] [⟨0, 0⟩]).holds (sourceMemOf wCodec wHeap) :=
  ListRep_other_holds_false (by simp)

example : (nodeClaim wCodec wPlacement ⟨0, 0⟩ 7 (some ⟨0, 64⟩)).holds wMem := by
  refine ⟨nodeClaim_fields_disjoint rfl, ?_, ?_⟩
  · show readBytes wMem (1000 + 0 + 0) (u32Bytes 7).length = some (u32Bytes 7)
    rw [u32Bytes_length]
    decide
  · show (readBytes wMem (1000 + 0 + 8) wCodec.width).bind wCodec.decode = some (some ⟨0, 64⟩)
    decide

example : (presentBytes (1000 + 0 + 0) payloadSize).holds wMem := by
  have hc : (nodeClaim wCodec wPlacement ⟨0, 0⟩ 7 (some ⟨0, 64⟩)).holds wMem := by
    refine ⟨nodeClaim_fields_disjoint rfl, ?_, ?_⟩
    · show readBytes wMem (1000 + 0 + 0) (u32Bytes 7).length = some (u32Bytes 7)
      rw [u32Bytes_length]
      decide
    · show (readBytes wMem (1000 + 0 + 8) wCodec.width).bind wCodec.decode = some (some ⟨0, 64⟩)
      decide
  have h := nodeFields_payload_present (codec := wCodec) (p := wPlacement) (n := ⟨0, 0⟩)
    (x := 7) (next := some ⟨0, 64⟩) (mem := wMem) hc
  simpa [wPlacement, payloadOffset] using h

example :
    ClaimAgrees
      (interpret wCodec wPlacement
        (ListRep (some ⟨0, 0⟩) [7, 7] [⟨0, 0⟩, ⟨0, 64⟩]))
      (ListClaim wCodec wPlacement (some ⟨0, 0⟩) [7, 7] [⟨0, 0⟩, ⟨0, 64⟩]) :=
  interpret_listRep_agrees (p := wPlacement) (mem := wMem) wPlaced rfl wNodeValid

example : (nodeClaim wCodec wPlacement ⟨0, 0⟩ 7 (some ⟨0, 64⟩)).holds wMem := by
  refine ((nodeFields_interpret_agrees wCodec wPlacement ⟨0, 0⟩ 7 (some ⟨0, 64⟩) rfl).1 wMem).mp ?_
  change (NodeFields ⟨0, 0⟩ 7 (some ⟨0, 64⟩)).holds (sourceMemOfMem wCodec wPlacement wMem)
  refine ⟨?_, ?_, nodeFields_disjoint _ _ _⟩
  · intro k hk
    have hbytes : u32Bytes 7 = [7, 0, 0, 0] := by decide
    simp only [hbytes] at hk ⊢
    have hk4 : k < 4 := hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [sourceMemOfMem, wPlacement, payloadOffset] <;> decide
  · show (readBytes wMem (1000 + 8) wCodec.width).bind wCodec.decode = some (some ⟨0, 64⟩)
    decide

#print axioms u32Bytes
#print axioms nodeFootprint
#print axioms listFootprint
#print axioms NodeFields
#print axioms listHolds
#print axioms ListRep
#print axioms NodeValid
#print axioms nodeClaim
#print axioms ListClaim
#print axioms u32Bytes_length
#print axioms u32Bytes_zero
#print axioms nodeFootprint_extent
#print axioms nodeFootprint_within_record
#print axioms nodeFootprint_disjoint
#print axioms mem_nodeFootprint_self
#print axioms nodeFields_fp
#print axioms nodeFields_payload_fp
#print axioms nodeFields_next_fp
#print axioms nodeFields_fp_independent
#print axioms nodeFields_disjoint
#print axioms nodeFields_holds_iff
#print axioms listFootprint_nil
#print axioms listFootprint_cons
#print axioms mem_listFootprint
#print axioms mem_listFootprint_of_mem
#print axioms disjoint_empty
#print axioms footprintValid_listFootprint
#print axioms ListRep_nil
#print axioms ListRep_fp
#print axioms ListRep_nil_holds
#print axioms ListRep_cons_unfold
#print axioms ListRep_cons_fold
#print axioms ListRep_cons_head_eq
#print axioms ListRep_cons_succ
#print axioms ListRep_cons_fp
#print axioms ListRep_nil_tail
#print axioms ListRep_singleton_unfold
#print axioms ListRep_singleton_fold
#print axioms ListRep_two_unfold
#print axioms ListRep_two_fold
#print axioms ListRep_inhabited_shape
#print axioms ListRep_other_holds_false
#print axioms ListRep_nodup
#print axioms ListRep_holds_false_of_not_nodup
#print axioms nodeClaim_fields_disjoint
#print axioms nodeClaim_foot_iff
#print axioms bytes_holds_present
#print axioms nodeFields_interpret_agrees
#print axioms nodeFields_payload_present
#print axioms imageFootprint_empty_iff
#print axioms ListClaim_foot_iff
#print axioms sourceDisjoint_of_imageDisjoint
#print axioms interpret_listRep_agrees
#print axioms wAlloc
#print axioms wHeap
#print axioms wPlacement
#print axioms wMem
#print axioms wCodec
#print axioms readByte_wMem
#print axioms wPlaced
#print axioms wNodeValid
#print axioms wZigNode0
#print axioms wZigNode64
#print axioms wZigList

end Zjson.Representation
