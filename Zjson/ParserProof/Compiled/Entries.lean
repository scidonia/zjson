/-
# Entry-buffer representation, stand-in producer, and modeled consumer

This module proves one producer→consumer `ep[k]` access over the repository's
allocation-based heap model: the geometry and content representation of the
compiled `uint32_t` entry buffer, a Lean stand-in producer that writes the
published positions and the eight `n` sentinels through `Ptr.write?`, and the
modeled consumer load `Ptr.read?` at `base + 4*k`.

## Boundary

The producer here is a **stand-in** written in Lean. It is not Stream B's
production source and it says nothing about the compiled C emitter
`entry_auto`/POS8/B8/B3. The real producer's obligations are to discharge
`EntriesPre` and to write exactly the byte region this stand-in writes; that
discharge is Q8/Q5 work outside this module.

No claim is made for any of the following:

- `MemSafe`, `NoMemFault`, `ReachesNormal`, or walk-level safety.
- A `CompiledStep` cursor bound. The per-index read facts on `[K, K+8)` are not
  a cursor invariant, and Q2's exact consumer bound is not proved.
- `FlatStaging`, `StageRun`, a `Spec`-level producer theorem, or a Q8
  discharge; Q8's list-equality half is a hypothesis of the bridge theorems.
- Compiler/LLVM refinement, link evidence, cross-model whole-JSON safety, or
  any claim about the unread tail `[K+8, cap)`.
- `Slice` lemmas on the `ep` path: `ep` is a many-item `u32` pointer, not a
  byte slice.

`Ptr`, `storeBytes`, `TapePrefix`, `HeapFrame`, and `InElem` are reused from
the existing model. The representation claims no content over `[K+8, cap)`;
the writable field only records that the allocation extends over that region.
The read-prefix-plus-sentinel shape carries the whole post-state's content.

## Proof structure

The generic byte, store-loop, read and frame laws are shared from
`Zjson.Semantics.Model.StoreFacts`. The `u32`/4 wrappers this module needs
are stated below over that interface. The stand-in producer is proved by
induction on the published list and on the sentinel count; the consumer facts
are read off the representation. The `#print axioms` lines at the end are the
assumption census the repository convention requires.
-/
import Zjson.Semantics.Model.Access
import Zjson.Semantics.Exec.MemSafe
import Zjson.Semantics.Model.StoreFacts
import Zjson.Writer.PushRecDefs
import Zjson.Theory.Hoare.Spatial
import Zjson.ParserProof.Stage1.Defs
import Zjson.ParserProof.Stage1.StageContract
import Zjson.ReleaseFast.Staging.Run

set_option autoImplicit false

namespace Zjson.ParserProof.Compiled

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.Writer
open Zjson.ParserProof.Stage1
open Zjson.ReleaseFast.Staging

/-! ## Representation -/

/-- The geometry and arithmetic half of the entry-buffer representation. -/
structure EntriesGeom (h : Heap) (p : PtrDesc) (cap n : Nat) (xs : List Nat) : Prop where
  elem_u32 : p.elem = .u32
  many : p.many = true
  writableDesc : p.isConst = false
  aligned4 : p.offset % 4 = 0
  aligned16 : p.offset % 16 = 0
  live : ∃ a : Alloc, h.lookup p.alloc = some a
  extent : ∀ a : Alloc, h.lookup p.alloc = some a →
    p.offset + cap * p.elem.bytes ≤ a.extent
  capacity : cap = blockCount n * 64 + 8
  fit : xs.length + 8 ≤ cap
  countLe : xs.length ≤ n
  valuesLt : ∀ k, k < xs.length → xs.getD k 0 < n
  nBound : n < 2 ^ 32

/-- The producer's pre-state: geometry, the 2^30 input bound, and write
fault-freedom. It carries no initialization claim and no successful load. -/
structure EntriesPre (h : Heap) (p : PtrDesc) (cap n : Nat) (xs : List Nat) : Prop where
  geom : EntriesGeom h p cap n xs
  nBound30 : n < 2 ^ 30
  writeFaults : ∀ k, k < xs.length + 8 → Ptr.writeFault? p h k = none

/-- The post-state the consumer may rely on. `K` is `xs.length`, the published
count. No content is claimed about the tail `[xs.length + 8, cap)`. -/
structure EntriesRep (h : Heap) (p : PtrDesc) (cap n : Nat) (xs : List Nat) : Prop where
  geom : EntriesGeom h p cap n xs
  «prefix» : TapePrefix h p xs
  sentinel : ∀ k, xs.length ≤ k → k < xs.length + 8 → Ptr.read? p h k = .ok n
  writable : ∀ k, k < cap → Ptr.writeFault? p h k = none

/-! ## Stand-in producer -/

def writeEntries (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat) : Except MemFault Heap :=
  match xs with
  | [] => .ok h
  | v :: vs =>
      match Ptr.write? p h i v with
      | .ok h' => writeEntries p h' (i + 1) vs
      | .error f => .error f

def writeSentinels (p : PtrDesc) (h : Heap) (start n : Nat) : Nat → Except MemFault Heap
  | 0 => .ok h
  | j + 1 =>
      match Ptr.write? p h (start + j) n with
      | .ok h' => writeSentinels p h' start n j
      | .error f => .error f

/-- The stand-in producer: write the published positions at `[0, K)`, then the
eight sentinels at `[K, K+8)`. This is not Stream B's production source. -/
def flatProducer (p : PtrDesc) (h : Heap) (n : Nat) (xs : List Nat) : Except MemFault Heap :=
  match writeEntries p h 0 xs with
  | .ok h' => writeSentinels p h' xs.length n 8
  | .error f => .error f

/-- The entry-write step's post-relation: the slots read back and the byte
frame is the concatenated element region. -/
structure WordsRun (p : PtrDesc) (h h' : Heap) (i : Nat) (xs : List Nat) : Prop where
  reads : ∀ k, k < xs.length → Ptr.read? p h' (i + k) = .ok (xs.getD k 0)
  liveExtent : ∀ a : Alloc, h.lookup p.alloc = some a →
    ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent
  writeFault_eq : ∀ j, Ptr.writeFault? p h' j = Ptr.writeFault? p h j
  frame : HeapFrame h h' (fun id off => id = p.alloc ∧
    p.offset + i * p.elem.bytes ≤ off ∧
    off < p.offset + (i + xs.length) * p.elem.bytes)

/-! ## Consumer -/

def flatEpLoad (p : PtrDesc) (h : Heap) (n k : Nat) : Option Nat :=
  match Ptr.read? p h k with
  | .ok v => if v < n then some v else none
  | .error _ => none

/-! ## Witness fixtures -/

def epWitnessSlot (xs : List Nat) (n k : Nat) : Nat :=
  if k < xs.length then xs.getD k 0 else n

def epWitnessAlloc (n : Nat) (xs : List Nat) : Alloc where
  extent := 4 * (blockCount n * 64 + 8)
  bytes := fun off => wordByte (epWitnessSlot xs n (off / 4)) (off % 4)
  init := fun off => decide (off < 4 * (blockCount n * 64 + 8))

def epWitnessHeap (n : Nat) (xs : List Nat) : Heap :=
  Heap.setAlloc Heap.empty 0 (epWitnessAlloc n xs)

def epWitnessPtr (n : Nat) : PtrDesc := ⟨0, 0, .u32, false, true⟩

def wrongStridePtr (n : Nat) : PtrDesc := ⟨0, 0, .u64, false, true⟩

def epPreAlloc (n : Nat) : Alloc where
  extent := 4 * (blockCount n * 64 + 8)
  bytes := fun _ => 0
  init := fun _ => false

def epPreHeap (n : Nat) : Heap := Heap.setAlloc Heap.empty 0 (epPreAlloc n)

/-! ## Frame and size helpers -/

/-- The allocation size bound the witness geometry needs: `n` fits in whole
sixty-four-byte blocks. -/
private theorem nat_le_blockCount_mul_64 (n : Nat) : n ≤ blockCount n * 64 := by
  unfold blockCount
  omega

private theorem heapFrame_of_iff {h h' : Heap} {ex ex' : AllocId → Nat → Prop}
    (hiff : ∀ id off, ex id off ↔ ex' id off) (hfr : HeapFrame h h' ex) :
    HeapFrame h h' ex' := by
  refine ⟨?_, ?_⟩
  · intro id off hnot
    exact hfr.1 id off (fun hx => hnot ((hiff id off).mp hx))
  · intro id off hnot
    exact hfr.2 id off (fun hx => hnot ((hiff id off).mp hx))

private theorem heapFrame_union_aux (p : PtrDesc) (h h' : Heap) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    HeapFrame h h' (fun id off =>
      (id = p.alloc ∧ p.offset + a * p.elem.bytes ≤ off ∧
        off < p.offset + b * p.elem.bytes) ∨
      (id = p.alloc ∧ p.offset + b * p.elem.bytes ≤ off ∧
        off < p.offset + c * p.elem.bytes)) ↔
    HeapFrame h h' (fun id off => id = p.alloc ∧
      p.offset + a * p.elem.bytes ≤ off ∧ off < p.offset + c * p.elem.bytes) := by
  constructor
  · intro hfr
    have hle_ab : p.offset + a * p.elem.bytes ≤ p.offset + b * p.elem.bytes :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _
    have hle_bc : p.offset + b * p.elem.bytes ≤ p.offset + c * p.elem.bytes :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _
    refine ⟨?_, ?_⟩
    · intro id off hnot
      apply hfr.1 id off
      intro hx
      apply hnot
      rcases hx with hx | hx
      · exact ⟨hx.1, hx.2.1, by omega⟩
      · exact ⟨hx.1, by omega, hx.2.2⟩
    · intro id off hnot
      apply hfr.2 id off
      intro hx
      apply hnot
      rcases hx with hx | hx
      · exact ⟨hx.1, hx.2.1, by omega⟩
      · exact ⟨hx.1, by omega, hx.2.2⟩
  · intro hfr
    refine ⟨?_, ?_⟩
    · intro id off hnot
      apply hfr.1 id off
      intro hx
      apply hnot
      by_cases hbnd : off < p.offset + b * p.elem.bytes
      · exact Or.inl ⟨hx.1, hx.2.1, hbnd⟩
      · exact Or.inr ⟨hx.1, by omega, hx.2.2⟩
    · intro id off hnot
      apply hfr.2 id off
      intro hx
      apply hnot
      by_cases hbnd : off < p.offset + b * p.elem.bytes
      · exact Or.inl ⟨hx.1, hx.2.1, hbnd⟩
      · exact Or.inr ⟨hx.1, by omega, hx.2.2⟩

theorem bytesNat_of_wordByte_u32 (a : Alloc) (base v : Nat)
    (hb : ∀ j, j < 4 → a.bytes (base + j) = wordByte v j) :
    Ptr.bytesNat a base 4 = v % 2 ^ 32 := by
  have h := Ptr.bytesNat_of_wordByte a base v 4 hb
  simpa [show 8 * 4 = 32 by omega] using h

theorem read?_storeBytes_self_u32 (h : Heap) (p : PtrDesc) (i v : Nat)
    (hp : p.elem = .u32) (hv : v < 2 ^ 32)
    (hwf : Ptr.writeFault? p h i = none) :
    Ptr.read? p (storeBytes h p i v) i = .ok v := by
  have hb : p.elem.bytes = 4 := by rw [hp]; rfl
  exact Ptr.read?_storeBytes_self h p i v hwf (by rw [hb]; simpa using hv)

theorem readFault?_storeBytes_ne_u32 (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u32) (hij : j ≠ i) :
    Ptr.readFault? p (storeBytes h p i v) j = Ptr.readFault? p h j := by
  have hp4 : p.elem.bytes = 4 := by rw [hp]; rfl
  cases hl : h.lookup p.alloc with
  | none =>
      have hH : (storeBytes h p i v).lookup p.alloc = none :=
        Ptr.storeBytes_lookup_none h p i v p.alloc hl
      simp only [Ptr.readFault?, hH, hl]
  | some a =>
      rcases Ptr.storeBytes_lookup_some h p i v p.alloc a hl with ⟨a', ha', hext⟩
      simp only [Ptr.readFault?, ha', hl, hext]
      by_cases hc : decide (p.offset + j * p.elem.bytes + p.elem.bytes ≤ a.extent) = true
      · simp only [hc]
        apply Ptr.uninit?_congr
        intro t ht
        rw [hp4] at ht
        have hnot : ¬ InElem p i p.alloc (p.offset + j * p.elem.bytes + t) := by
          intro hw
          simp only [InElem] at hw
          rw [hp4] at hw
          omega
        rw [← Heap.initialized_of_lookup (storeBytes h p i v) p.alloc a' ha'
              (p.offset + j * p.elem.bytes + t),
            Ptr.storeBytes_initialized_outside h p i v hnot,
            Heap.initialized_of_lookup h p.alloc a hl (p.offset + j * p.elem.bytes + t)]
      · simp [hc]

theorem read?_storeBytes_ne_u32 (h : Heap) (p : PtrDesc) (i j : Nat) (v : Nat)
    (hp : p.elem = .u32) (hij : j ≠ i) :
    Ptr.read? p (storeBytes h p i v) j = Ptr.read? p h j := by
  have hp4 : p.elem.bytes = 4 := by rw [hp]; rfl
  have hd : ElemDisjoint p i p j := by
    unfold ElemDisjoint
    by_cases hlt : j < i
    · exact Or.inr (Or.inr (by rw [hp4]; omega))
    · exact Or.inr (Or.inl (by rw [hp4]; omega))
  exact Ptr.read?_storeBytes_disjoint h p p i j v hd

/-- A `u32` element below the store index occupies a disjoint earlier interval
of the same allocation. -/
private theorem elemDisjoint_below (p : PtrDesc) (hp : p.elem = .u32)
    {i j : Nat} (hj : j < i) : ElemDisjoint p i p j := by
  right; right
  have hb : p.elem.bytes = 4 := by rw [hp]; rfl
  rw [hb]
  omega

/-- A `u32` store loop leaves earlier reads unchanged: every element it writes
is below `i`, so the read at `i` is untouched. -/
private theorem writeEntries_below (p : PtrDesc) (hp : p.elem = .u32) (h : Heap)
    (i : Nat) (xs : List Nat) {h' : Heap}
    (hrun : writeEntries p h i xs = .ok h') :
    ∀ j, j < i → Ptr.read? p h' j = Ptr.read? p h j := by
  induction xs generalizing i h h' with
  | nil =>
      simp only [writeEntries] at hrun
      cases hrun
      intro j hj
      rfl
  | cons v vs ih =>
      cases hf : Ptr.writeFault? p h i with
      | some f =>
          have hwerr : Ptr.write? p h i v = .error f := by
            unfold Ptr.write?
            rw [hf]
          simp only [writeEntries, hwerr] at hrun
          cases hrun
      | none =>
          have hw : Ptr.write? p h i v = .ok (storeBytes h p i v) := by
            unfold Ptr.write? storeBytes
            rw [hf]
          have hstep : writeEntries p h i (v :: vs) =
              writeEntries p (storeBytes h p i v) (i + 1) vs := by
            simp only [writeEntries, hw]
          rw [hstep] at hrun
          intro j hj
          rw [ih (storeBytes h p i v) (i + 1) hrun j (by omega)]
          exact Ptr.read?_storeBytes_disjoint h p p i j v (elemDisjoint_below p hp hj)

theorem writeEntries_spec (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat)
    (hp : p.elem = .u32)
    (hf : ∀ k, k < xs.length → Ptr.writeFault? p h (i + k) = none)
    (hv : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32) :
    ∃ h' : Heap, writeEntries p h i xs = .ok h' ∧ WordsRun p h h' i xs := by
  induction xs generalizing i h with
  | nil =>
      refine ⟨h, ?_, ?_⟩
      · simp only [writeEntries]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          exact absurd hk (Nat.not_lt_zero k)
        · intro a ha
          exact ⟨a, ha, rfl⟩
        · intro j
          rfl
        · refine ⟨?_, ?_⟩ <;> intro id off hnot <;> rfl
  | cons v vs ih =>
      have hk0 : Ptr.writeFault? p h i = none := by
        have := hf 0 (by simp)
        simpa using this
      have hv0 : v < 2 ^ 32 := by
        have := hv 0 (by simp)
        simpa using this
      have hw : Ptr.write? p h i v = .ok (storeBytes h p i v) := by
        unfold Ptr.write? storeBytes
        rw [hk0]
      have hstep : writeEntries p h i (v :: vs) =
          writeEntries p (storeBytes h p i v) (i + 1) vs := by
        simp only [writeEntries, hw]
      have hf' : ∀ k, k < vs.length →
          Ptr.writeFault? p (storeBytes h p i v) (i + 1 + k) = none := by
        intro k hk
        rw [Ptr.writeFault?_storeBytes]
        have hk' : k + 1 < (v :: vs).length := by
          simp only [List.length_cons]
          omega
        have := hf (k + 1) hk'
        have hidx : i + (k + 1) = i + 1 + k := by omega
        rw [hidx] at this
        exact this
      have hv' : ∀ k, k < vs.length → vs.getD k 0 < 2 ^ 32 := by
        intro k hk
        have := hv (k + 1) (by simp only [List.length_cons]; omega)
        simpa using this
      obtain ⟨h', hrun, hwords⟩ := ih (storeBytes h p i v) (i + 1) hf' hv'
      refine ⟨h', ?_, ?_⟩
      · rw [hstep]
        exact hrun
      · have hstepFrame : HeapFrame h (storeBytes h p i v) (fun id off => id = p.alloc ∧
            p.offset + i * p.elem.bytes ≤ off ∧
            off < p.offset + (i + 1) * p.elem.bytes) := by
          refine HeapFrame.mono (Ptr.storeBytes_frame h p i v) ?_
          intro id off hmem
          simp only [InElem] at hmem
          refine ⟨hmem.1, hmem.2.1, ?_⟩
          rw [Nat.succ_mul]
          omega
        have htrans := HeapFrame.trans hstepFrame hwords.frame
        have hunion := (heapFrame_union_aux p h h' i (i + 1) (i + 1 + vs.length)
          (by omega) (by omega)).mp htrans
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero =>
              have hbelow := writeEntries_below p hp (storeBytes h p i v) (i + 1) vs hrun i (by omega)
              simp only [Nat.add_zero, List.getD_cons_zero]
              rw [hbelow]
              exact read?_storeBytes_self_u32 h p i v hp hv0 hk0
          | succ k' =>
              have hk' : k' < vs.length := by simpa using hk
              have hidx : i + (k' + 1) = i + 1 + k' := by omega
              rw [hidx]
              simpa using hwords.reads k' hk'
        · intro a ha
          rcases Ptr.storeBytes_lookup_some h p i v p.alloc a ha with ⟨a0, ha0, he0⟩
          rcases hwords.liveExtent a0 ha0 with ⟨a1, ha1, he1⟩
          exact ⟨a1, ha1, he1.trans he0⟩
        · intro j
          rw [hwords.writeFault_eq, Ptr.writeFault?_storeBytes]
        · have hidx : i + (v :: vs).length = i + 1 + vs.length := by
            simp only [List.length_cons]
            omega
          refine HeapFrame.mono hunion ?_
          intro id off hmem
          refine ⟨hmem.1, hmem.2.1, ?_⟩
          rw [hidx]
          exact hmem.2.2

theorem writeSentinels_spec (p : PtrDesc) (h : Heap) (start n j : Nat)
    (hp : p.elem = .u32) (hn : n < 2 ^ 32)
    (hf : ∀ t, t < j → Ptr.writeFault? p h (start + t) = none) :
    ∃ h' : Heap, writeSentinels p h start n j = .ok h' ∧
      (∀ k, start ≤ k → k < start + j → Ptr.read? p h' k = .ok n) ∧
      (∀ k, k < start → Ptr.read? p h' k = Ptr.read? p h k) ∧
      (∀ a : Alloc, h.lookup p.alloc = some a →
        ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent) ∧
      (∀ t, Ptr.writeFault? p h' t = Ptr.writeFault? p h t) ∧
      HeapFrame h h' (fun id off => id = p.alloc ∧
        p.offset + start * p.elem.bytes ≤ off ∧
        off < p.offset + (start + j) * p.elem.bytes) := by
  induction j generalizing h with
  | zero =>
      refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [writeSentinels]
      · intro k hk1 hk2
        exfalso
        omega
      · intro k hk
        rfl
      · intro a ha
        exact ⟨a, ha, rfl⟩
      · intro t
        rfl
      · refine ⟨?_, ?_⟩ <;> intro id off hnot <;> rfl
  | succ j ih =>
      have hk : Ptr.writeFault? p h (start + j) = none := hf j (by omega)
      have hw : Ptr.write? p h (start + j) n = .ok (storeBytes h p (start + j) n) := by
        unfold Ptr.write? storeBytes
        rw [hk]
      have hstep : writeSentinels p h start n (j + 1) =
          writeSentinels p (storeBytes h p (start + j) n) start n j := by
        simp only [writeSentinels, hw]
      have hf' : ∀ t, t < j →
          Ptr.writeFault? p (storeBytes h p (start + j) n) (start + t) = none := by
        intro t ht
        rw [Ptr.writeFault?_storeBytes]
        exact hf t (by omega)
      obtain ⟨h', hrun, hreads, hbelow, hlive, hwf, hframe⟩ :=
        ih (storeBytes h p (start + j) n) hf'
      have hstepFrame : HeapFrame h (storeBytes h p (start + j) n) (fun id off =>
          id = p.alloc ∧ p.offset + (start + j) * p.elem.bytes ≤ off ∧
            off < p.offset + (start + j + 1) * p.elem.bytes) := by
        refine HeapFrame.mono (Ptr.storeBytes_frame h p (start + j) n) ?_
        intro id off hmem
        simp only [InElem] at hmem
        refine ⟨hmem.1, hmem.2.1, ?_⟩
        rw [Nat.succ_mul]
        omega
      refine ⟨h', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep]
        exact hrun
      · intro k hk1 hk2
        by_cases hkj : k < start + j
        · exact hreads k hk1 hkj
        · have hk_eq : k = start + j := by omega
          subst hk_eq
          rcases Ptr.writeFault?_none_extent p h (start + j) hk with ⟨a, ha, _⟩
          rcases Ptr.storeBytes_lookup_some h p (start + j) n p.alloc a ha with ⟨a0, ha0, _⟩
          rcases hlive a0 ha0 with ⟨a', ha', he1⟩
          have hread0 : Ptr.read? p (storeBytes h p (start + j) n) (start + j) = .ok n :=
            read?_storeBytes_self_u32 h p (start + j) n hp hn hk
          have hread' : Ptr.read? p h' (start + j) =
              Ptr.read? p (storeBytes h p (start + j) n) (start + j) := by
            apply Ptr.read?_eq_of_heapFrame (hfr := hframe) (ha := ha0) (ha' := ha')
              (hext := he1)
            intro t ht hmem
            exact absurd hmem.2.2 (by omega)
          rw [hread', hread0]
      · intro k hklt
        rw [hbelow k hklt]
        exact Ptr.read?_storeBytes_disjoint h p p (start + j) k n
          (elemDisjoint_below p hp (by omega))
      · intro a ha
        rcases Ptr.storeBytes_lookup_some h p (start + j) n p.alloc a ha with ⟨a0, ha0, he0⟩
        rcases hlive a0 ha0 with ⟨a1, ha1, he1⟩
        exact ⟨a1, ha1, he1.trans he0⟩
      · intro t
        rw [hwf t, Ptr.writeFault?_storeBytes]
      · refine HeapFrame.mono (HeapFrame.trans hstepFrame hframe) ?_
        intro id off hmem
        rcases hmem with hmem | hmem
        · refine ⟨hmem.1, ?_, hmem.2.2⟩
          exact Nat.le_trans
            (Nat.add_le_add_left
              (Nat.mul_le_mul_right p.elem.bytes (Nat.le_add_right start j)) p.offset)
            hmem.2.1
        · refine ⟨hmem.1, hmem.2.1, ?_⟩
          exact Nat.lt_of_lt_of_le hmem.2.2
            (Nat.add_le_add_left
              (Nat.mul_le_mul_right p.elem.bytes (Nat.le_succ (start + j))) p.offset)

theorem epAddr_u32 (p : PtrDesc) (hp : p.elem = .u32) (k : Nat) :
    p.offset + k * p.elem.bytes = p.offset + 4 * k := by
  rw [hp]
  rw [show Ty.bytes .u32 = 4 from rfl]
  rw [Nat.mul_comm k 4]

theorem valuesLt_two_pow {xs : List Nat} {n : Nat}
    (hn : n < 2 ^ 30)
    (hv : ∀ k, k < xs.length → xs.getD k 0 < n) :
    ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32 := by
  intro k hk
  have := hv k hk
  omega

theorem entriesRep_readFault {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length + 8) :
    Ptr.readFault? p h k = none := by
  by_cases hkl : k < xs.length
  · exact Ptr.read?_fault_none p h k (hrep.«prefix» k hkl)
  · exact Ptr.read?_fault_none p h k (hrep.sentinel k (by omega) hk)

theorem entriesRep_checkedPtrRead {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length + 8) :
    CheckedPtrRead p h k :=
  entriesRep_readFault hrep hk

private theorem epWitnessHeap_lookup (n : Nat) (xs : List Nat) :
    (epWitnessHeap n xs).lookup 0 = some (epWitnessAlloc n xs) := by
  simp [epWitnessHeap, Heap.lookup, Heap.setAlloc, Heap.empty]

private theorem epPreHeap_lookup (n : Nat) :
    (epPreHeap n).lookup 0 = some (epPreAlloc n) := by
  simp [epPreHeap, Heap.lookup, Heap.setAlloc, Heap.empty]

private theorem epWitnessSlot_lt {xs : List Nat} {n : Nat} (hn : n < 2 ^ 30)
    (hvals : ∀ k, k < xs.length → xs.getD k 0 < n) (k : Nat) :
    epWitnessSlot xs n k < 2 ^ 32 := by
  by_cases hk : k < xs.length
  · rw [epWitnessSlot, if_pos hk]
    have := hvals k hk
    omega
  · rw [epWitnessSlot, if_neg hk]
    omega

private theorem epWitness_read (n : Nat) (xs : List Nat) (hn : n < 2 ^ 30)
    (hvals : ∀ k, k < xs.length → xs.getD k 0 < n)
    {m : Nat} (hm : m < blockCount n * 64 + 8) :
    Ptr.read? (epWitnessPtr n) (epWitnessHeap n xs) m = .ok (epWitnessSlot xs n m) := by
  have ha : (epWitnessHeap n xs).lookup (epWitnessPtr n).alloc = some (epWitnessAlloc n xs) := by
    simpa [epWitnessPtr] using epWitnessHeap_lookup n xs
  have hfault : Ptr.readFault? (epWitnessPtr n) (epWitnessHeap n xs) m = none := by
    rw [Ptr.readFault?_eq_none_iff (epWitnessPtr n) (epWitnessHeap n xs) m
      (epWitnessAlloc n xs) ha]
    constructor
    · simp only [epWitnessPtr, epWitnessAlloc, Ty.bytes_u32]
      omega
    · intro j hj
      have hj4 : j < 4 := by simpa [epWitnessPtr, Ty.bytes_u32] using hj
      have hlt : 0 + m * 4 + j < 4 * (blockCount n * 64 + 8) := by omega
      simp only [epWitnessPtr, Ty.bytes_u32, Alloc.readable, Alloc.inBounds,
        epWitnessAlloc, decide_eq_true_eq, hlt, Bool.and_self]
  have hslot : epWitnessSlot xs n m < 2 ^ 32 := epWitnessSlot_lt hn hvals m
  have hval : Ptr.bytesNat (epWitnessAlloc n xs)
      ((epWitnessPtr n).offset + m * (epWitnessPtr n).elem.bytes)
      (epWitnessPtr n).elem.bytes = epWitnessSlot xs n m := by
    have hb : ∀ j, j < 4 → (epWitnessAlloc n xs).bytes
        ((epWitnessPtr n).offset + m * (epWitnessPtr n).elem.bytes + j) =
          wordByte (epWitnessSlot xs n m) j := by
      intro j hj
      simp only [epWitnessPtr, Ty.bytes_u32, epWitnessAlloc]
      have hd : (0 + m * 4 + j) / 4 = m := by omega
      have hmod : (0 + m * 4 + j) % 4 = j := by omega
      rw [hd, hmod]
    have h := bytesNat_of_wordByte_u32 (epWitnessAlloc n xs)
      ((epWitnessPtr n).offset + m * (epWitnessPtr n).elem.bytes) (epWitnessSlot xs n m) hb
    simpa only [epWitnessPtr, Ty.bytes_u32] using h.trans (Nat.mod_eq_of_lt hslot)
  rw [Ptr.read?_of_fault_none (epWitnessPtr n) (epWitnessHeap n xs) m (epWitnessAlloc n xs)
    ha hfault, hval]

private theorem epWitness_writeFault (n : Nat) (xs : List Nat) {k : Nat}
    (hk : k < blockCount n * 64 + 8) :
    Ptr.writeFault? (epWitnessPtr n) (epWitnessHeap n xs) k = none := by
  have hb : 0 + k * 4 + 4 ≤ 4 * (blockCount n * 64 + 8) := by omega
  simp only [Ptr.writeFault?, epWitnessPtr, Ty.bytes_u32, Bool.false_eq_true, if_false,
    epWitnessHeap, Heap.lookup, Heap.setAlloc, Heap.empty, epWitnessAlloc,
    decide_eq_true_eq, hb, ite_true]

theorem witnessHeap_entriesRep (n : Nat) (xs : List Nat)
    (hcount : xs.length ≤ n)
    (hvals : ∀ k, k < xs.length → xs.getD k 0 < n)
    (hn : n < 2 ^ 30) :
    EntriesRep (epWitnessHeap n xs) (epWitnessPtr n)
      (blockCount n * 64 + 8) n xs := by
  have hcapfit : xs.length + 8 ≤ blockCount n * 64 + 8 := by
    have := nat_le_blockCount_mul_64 n
    omega
  have hgeom : EntriesGeom (epWitnessHeap n xs) (epWitnessPtr n)
      (blockCount n * 64 + 8) n xs := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, hcapfit, hcount, hvals, by omega⟩
    · exact ⟨epWitnessAlloc n xs, by simpa [epWitnessPtr] using epWitnessHeap_lookup n xs⟩
    · intro a ha
      have ha' : (epWitnessHeap n xs).lookup 0 = some a := by simpa [epWitnessPtr] using ha
      rw [epWitnessHeap_lookup n xs] at ha'
      have heq : a = epWitnessAlloc n xs := by simpa using ha'.symm
      rw [heq]
      simp only [epWitnessPtr, epWitnessAlloc, Ty.bytes_u32]
      omega
  refine ⟨hgeom, ?_, ?_, ?_⟩
  · intro k hk
    rw [epWitness_read n xs hn hvals (by omega)]
    congr 1
    simp only [epWitnessSlot, if_pos hk]
  · intro k hk1 hk2
    rw [epWitness_read n xs hn hvals (by omega)]
    congr 1
    simp only [epWitnessSlot]
    rw [if_neg (show ¬ k < xs.length by omega)]
  · intro k hk
    exact epWitness_writeFault n xs (by omega)

theorem heapFrame_union (p : PtrDesc) (h h' : Heap) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    HeapFrame h h' (fun id off =>
      (id = p.alloc ∧ p.offset + a * p.elem.bytes ≤ off ∧
        off < p.offset + b * p.elem.bytes) ∨
      (id = p.alloc ∧ p.offset + b * p.elem.bytes ≤ off ∧
        off < p.offset + c * p.elem.bytes)) ↔
    HeapFrame h h' (fun id off => id = p.alloc ∧
      p.offset + a * p.elem.bytes ≤ off ∧ off < p.offset + c * p.elem.bytes) :=
  heapFrame_union_aux p h h' a b c hab hbc

/-- A run's lookup preserves extents in the reverse direction. -/
private theorem writeEntries_extent_rev (p : PtrDesc) (h : Heap) (i : Nat) (xs : List Nat)
    {h' : Heap} (hrun : writeEntries p h i xs = .ok h') {id : AllocId} {a' : Alloc}
    (ha : h'.lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent := by
  induction xs generalizing i h h' with
  | nil =>
      simp only [writeEntries] at hrun
      cases hrun
      exact ⟨a', ha, rfl⟩
  | cons v vs ih =>
      cases hf : Ptr.writeFault? p h i with
      | some f =>
          have hwerr : Ptr.write? p h i v = .error f := by
            unfold Ptr.write?
            rw [hf]
          simp only [writeEntries, hwerr] at hrun
          cases hrun
      | none =>
          have hw : Ptr.write? p h i v = .ok (storeBytes h p i v) := by
            unfold Ptr.write? storeBytes
            rw [hf]
          have hstep : writeEntries p h i (v :: vs) =
              writeEntries p (storeBytes h p i v) (i + 1) vs := by
            simp only [writeEntries, hw]
          rw [hstep] at hrun
          rcases ih (storeBytes h p i v) (i + 1) hrun ha with ⟨a, ha0, hext⟩
          rcases Ptr.storeLoop_extent h p.alloc (p.offset + i * p.elem.bytes) v p.elem.bytes 0 id a
            (by simpa [storeBytes] using ha0) with ⟨a0, ha1, hext2⟩
          exact ⟨a0, ha1, hext.trans hext2⟩

/-- The sentinel run's lookup preserves extents in the reverse direction. -/
private theorem writeSentinels_extent_rev (p : PtrDesc) (h : Heap) (start n j : Nat)
    {h' : Heap} (hrun : writeSentinels p h start n j = .ok h') {id : AllocId} {a' : Alloc}
    (ha : h'.lookup id = some a') :
    ∃ a, h.lookup id = some a ∧ a'.extent = a.extent := by
  induction j generalizing h h' with
  | zero =>
      simp only [writeSentinels] at hrun
      cases hrun
      exact ⟨a', ha, rfl⟩
  | succ j ih =>
      cases hf : Ptr.writeFault? p h (start + j) with
      | some f =>
          have hwerr : Ptr.write? p h (start + j) n = .error f := by
            unfold Ptr.write?
            rw [hf]
          simp only [writeSentinels, hwerr] at hrun
          cases hrun
      | none =>
          have hw : Ptr.write? p h (start + j) n = .ok (storeBytes h p (start + j) n) := by
            unfold Ptr.write? storeBytes
            rw [hf]
          have hstep : writeSentinels p h start n (j + 1) =
              writeSentinels p (storeBytes h p (start + j) n) start n j := by
            simp only [writeSentinels, hw]
          rw [hstep] at hrun
          rcases ih (storeBytes h p (start + j) n) hrun ha with ⟨a, ha0, hext⟩
          rcases Ptr.storeLoop_extent h p.alloc (p.offset + (start + j) * p.elem.bytes) n p.elem.bytes 0 id a
            (by simpa [storeBytes] using ha0) with ⟨a0, ha1, hext2⟩
          exact ⟨a0, ha1, hext.trans hext2⟩

theorem flatProducer_writes_fit {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hpre : EntriesPre h p cap n xs) :
    ∃ h' : Heap, flatProducer p h n xs = .ok h' ∧
      (∀ a : Alloc, h.lookup p.alloc = some a →
        ∃ a' : Alloc, h'.lookup p.alloc = some a' ∧ a'.extent = a.extent) ∧
      HeapFrame h h' (fun id off => id = p.alloc ∧
        p.offset ≤ off ∧ off < p.offset + (xs.length + 8) * p.elem.bytes) := by
  have hgeom := hpre.geom
  have hf0 : ∀ k, k < xs.length → Ptr.writeFault? p h (0 + k) = none := by
    intro k hk
    rw [Nat.zero_add]
    exact hpre.writeFaults k (by omega)
  have hv0 : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32 :=
    valuesLt_two_pow hpre.nBound30 hgeom.valuesLt
  obtain ⟨h1, hrun1, hwords⟩ := writeEntries_spec p h 0 xs hgeom.elem_u32 hf0 hv0
  have hf1 : ∀ t, t < 8 → Ptr.writeFault? p h1 (xs.length + t) = none := by
    intro t ht
    rw [hwords.writeFault_eq]
    exact hpre.writeFaults (xs.length + t) (by omega)
  obtain ⟨h2, hrun2, hreads, hbelow, hlive, hwf, hframe⟩ :=
    writeSentinels_spec p h1 xs.length n 8 hgeom.elem_u32 hgeom.nBound hf1
  refine ⟨h2, ?_, ?_, ?_⟩
  · simp only [flatProducer, hrun1, hrun2]
  · intro a ha
    rcases hwords.liveExtent a ha with ⟨a1, ha1, he1⟩
    rcases hlive a1 ha1 with ⟨a2, ha2, he2⟩
    exact ⟨a2, ha2, he2.trans he1⟩
  · have htrans := HeapFrame.trans hwords.frame hframe
    have htrans' := heapFrame_of_iff
      (ex := fun id off =>
        (id = p.alloc ∧ p.offset + 0 * p.elem.bytes ≤ off ∧
          off < p.offset + (0 + xs.length) * p.elem.bytes) ∨
        (id = p.alloc ∧ p.offset + xs.length * p.elem.bytes ≤ off ∧
          off < p.offset + (xs.length + 8) * p.elem.bytes))
      (ex' := fun id off =>
        (id = p.alloc ∧ p.offset + 0 * p.elem.bytes ≤ off ∧
          off < p.offset + xs.length * p.elem.bytes) ∨
        (id = p.alloc ∧ p.offset + xs.length * p.elem.bytes ≤ off ∧
          off < p.offset + (xs.length + 8) * p.elem.bytes))
      (by intro id off; simp only [Nat.zero_add]) htrans
    have hunion := (heapFrame_union p h h2 0 xs.length (xs.length + 8)
      (by omega) (by omega)).mp htrans'
    refine HeapFrame.mono hunion ?_
    intro id off hmem
    exact ⟨hmem.1, by simpa [Nat.zero_mul] using hmem.2.1, hmem.2.2⟩

theorem flatProducer_entriesRep {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hpre : EntriesPre h p cap n xs) :
    ∃ h' : Heap, flatProducer p h n xs = .ok h' ∧ EntriesRep h' p cap n xs := by
  have hgeom := hpre.geom
  have hf0 : ∀ k, k < xs.length → Ptr.writeFault? p h (0 + k) = none := by
    intro k hk
    rw [Nat.zero_add]
    exact hpre.writeFaults k (by omega)
  have hv0 : ∀ k, k < xs.length → xs.getD k 0 < 2 ^ 32 :=
    valuesLt_two_pow hpre.nBound30 hgeom.valuesLt
  obtain ⟨h1, hrun1, hwords⟩ := writeEntries_spec p h 0 xs hgeom.elem_u32 hf0 hv0
  have hf1 : ∀ t, t < 8 → Ptr.writeFault? p h1 (xs.length + t) = none := by
    intro t ht
    rw [hwords.writeFault_eq]
    exact hpre.writeFaults (xs.length + t) (by omega)
  obtain ⟨h2, hrun2, hreads, hbelow, hlive, hwf, hframe⟩ :=
    writeSentinels_spec p h1 xs.length n 8 hgeom.elem_u32 hgeom.nBound hf1
  have hliveExt : ∀ a : Alloc, h.lookup p.alloc = some a →
      ∃ a' : Alloc, h2.lookup p.alloc = some a' ∧ a'.extent = a.extent := by
    intro a ha
    rcases hwords.liveExtent a ha with ⟨a1, ha1, he1⟩
    rcases hlive a1 ha1 with ⟨a2, ha2, he2⟩
    exact ⟨a2, ha2, he2.trans he1⟩
  refine ⟨h2, ?_, ?_⟩
  · simp only [flatProducer, hrun1, hrun2]
  · have hgeom2 : EntriesGeom h2 p cap n xs := by
      refine ⟨hgeom.elem_u32, hgeom.many, hgeom.writableDesc, hgeom.aligned4,
        hgeom.aligned16, ?_, ?_, hgeom.capacity, hgeom.fit, hgeom.countLe,
        hgeom.valuesLt, hgeom.nBound⟩
      · rcases hgeom.live with ⟨a, ha⟩
        rcases hliveExt a ha with ⟨a', ha', _⟩
        exact ⟨a', ha'⟩
      · intro a ha
        rcases writeSentinels_extent_rev p h1 xs.length n 8 hrun2 ha with ⟨a1, ha1, he1⟩
        rcases writeEntries_extent_rev p h 0 xs hrun1 ha1 with ⟨a0, ha0, he0⟩
        rw [he1, he0]
        exact hgeom.extent a0 ha0
    refine ⟨hgeom2, ?_, ?_, ?_⟩
    · intro k hk
      rw [hbelow k hk]
      simpa using hwords.reads k hk
    · intro k hk1 hk2
      exact hreads k hk1 hk2
    · intro k hk
      have hwf0 : Ptr.writeFault? p h k = none := by
        rcases hgeom.live with ⟨a, ha⟩
        have hbound : p.offset + k * p.elem.bytes + p.elem.bytes ≤ a.extent := by
          have hcap_le : (k + 1) * p.elem.bytes ≤ cap * p.elem.bytes :=
            Nat.mul_le_mul_right _ (by omega)
          have hext := hgeom.extent a ha
          have heq : p.offset + k * p.elem.bytes + p.elem.bytes =
              p.offset + (k + 1) * p.elem.bytes := by
            rw [Nat.succ_mul]
            omega
          omega
        simp only [Ptr.writeFault?, hgeom.writableDesc, Bool.false_eq_true, if_false, ha,
          decide_eq_true_eq, hbound, ite_true]
      rw [hwf k, hwords.writeFault_eq]
      exact hwf0

theorem consumer_read_entry {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length) :
    Ptr.read? p h k = .ok (xs.getD k 0) ∧ CheckedPtrRead p h k := by
  refine ⟨hrep.«prefix» k hk, ?_⟩
  exact Ptr.read?_fault_none p h k (hrep.«prefix» k hk)

theorem consumer_read_sentinel {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat}
    (hk : xs.length ≤ k) (hk' : k < xs.length + 8) :
    Ptr.read? p h k = .ok n ∧ CheckedPtrRead p h k := by
  refine ⟨hrep.sentinel k hk hk', ?_⟩
  exact Ptr.read?_fault_none p h k (hrep.sentinel k hk hk')

theorem consumer_flat_guard_entry {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat} (hk : k < xs.length) :
    flatEpLoad p h n k = some (xs.getD k 0) := by
  simp only [flatEpLoad, (consumer_read_entry hrep hk).1,
    if_pos (hrep.geom.valuesLt k hk)]

theorem consumer_flat_guard_sentinel {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) {k : Nat}
    (hk : xs.length ≤ k) (hk' : k < xs.length + 8) :
    flatEpLoad p h n k = none := by
  simp only [flatEpLoad, (consumer_read_sentinel hrep hk hk').1, Nat.lt_irrefl, if_false]

theorem flatProducer_consumer {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hpre : EntriesPre h p cap n xs) {k : Nat} (hk : k < xs.length) :
    ∃ h' : Heap, flatProducer p h n xs = .ok h' ∧
      Ptr.read? p h' k = .ok (xs.getD k 0) ∧
      flatEpLoad p h' n k = some (xs.getD k 0) := by
  obtain ⟨h', hrun, hrep⟩ := flatProducer_entriesRep hpre
  exact ⟨h', hrun, (consumer_read_entry hrep hk).1, consumer_flat_guard_entry hrep hk⟩

theorem wrongStride_read_value {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) (hK : xs.length = 2) :
    Ptr.read? { p with elem := .u64 } h 1 = .ok (n + 2 ^ 32 * n) := by
  have hgeom := hrep.geom
  have hp4 : p.elem.bytes = 4 := by rw [hgeom.elem_u32]; rfl
  have hn : n < 2 ^ 32 := hgeom.nBound
  have hcap : xs.length + 8 ≤ cap := hgeom.fit
  have hs2 : Ptr.read? p h 2 = .ok n := hrep.sentinel 2 (by omega) (by omega)
  have hs3 : Ptr.read? p h 3 = .ok n := hrep.sentinel 3 (by omega) (by omega)
  rcases hgeom.live with ⟨a, ha⟩
  have hext := hgeom.extent a ha
  have hq_off : ({ p with elem := .u64 } : PtrDesc).offset = p.offset := rfl
  have hq_bytes : ({ p with elem := .u64 } : PtrDesc).elem.bytes = 8 := by
    change Ty.bytes .u64 = 8
    rfl
  have hq_alloc : ({ p with elem := .u64 } : PtrDesc).alloc = p.alloc := rfl
  have hfault : Ptr.readFault? ({ p with elem := .u64 }) h 1 = none := by
    rw [Ptr.readFault?_eq_none_iff ({ p with elem := .u64 }) h 1 a (by rw [hq_alloc]; exact ha)]
    constructor
    · have hext4 : p.offset + cap * 4 ≤ a.extent := by simpa [hp4] using hext
      rw [hq_off, hq_bytes]
      omega
    · intro j hj
      rw [hq_off, hq_bytes] at hj ⊢
      have hf2 := Ptr.read?_fault_none p h 2 hs2
      have hf3 := Ptr.read?_fault_none p h 3 hs3
      rcases (Ptr.readFault?_eq_none_iff p h 2 a ha).mp hf2 with ⟨_, hr2⟩
      rcases (Ptr.readFault?_eq_none_iff p h 3 a ha).mp hf3 with ⟨_, hr3⟩
      rw [hp4] at hr2 hr3
      by_cases hj4 : j < 4
      · have h := hr2 j hj4
        have hidx : p.offset + 1 * 8 + j = p.offset + 2 * 4 + j := by omega
        rwa [hidx]
      · have h := hr3 (j - 4) (by omega)
        have hidx : p.offset + 1 * 8 + j = p.offset + 3 * 4 + (j - 4) := by omega
        rwa [hidx]
  have hread : Ptr.read? ({ p with elem := .u64 }) h 1 =
      .ok (Ptr.bytesNat a (({ p with elem := .u64 }).offset +
        1 * ({ p with elem := .u64 }).elem.bytes)
        ({ p with elem := .u64 }).elem.bytes) :=
    Ptr.read?_of_fault_none ({ p with elem := .u64 }) h 1 a (by rw [hq_alloc]; exact ha) hfault
  rw [hread]
  congr 1
  have hv2 : n = Ptr.bytesNat a (p.offset + 2 * p.elem.bytes) p.elem.bytes :=
    Ptr.read?_value p h 2 hs2 a ha
  have hv3 : n = Ptr.bytesNat a (p.offset + 3 * p.elem.bytes) p.elem.bytes :=
    Ptr.read?_value p h 3 hs3 a ha
  rw [hp4] at hv2 hv3
  have hidx2 : p.offset + 1 * 8 = p.offset + 2 * 4 := by omega
  have hidx3 : p.offset + 1 * 8 + 4 = p.offset + 3 * 4 := by omega
  have hb2 : Ptr.bytesNat a (p.offset + 1 * 8) 4 = n := by
    rw [hidx2]
    exact hv2.symm
  have hb3 : Ptr.bytesNat a (p.offset + 1 * 8 + 4) 4 = n := by
    rw [hidx3]
    exact hv3.symm
  calc Ptr.bytesNat a (({ p with elem := .u64 }).offset +
        1 * ({ p with elem := .u64 }).elem.bytes)
        ({ p with elem := .u64 }).elem.bytes
      = Ptr.bytesNat a (p.offset + 1 * 8) 8 := by rw [hq_off, hq_bytes]
    _ = Ptr.bytesNat a (p.offset + 1 * 8) 4 +
          2 ^ (8 * 4) * Ptr.bytesNat a (p.offset + 1 * 8 + 4) 4 :=
        Ptr.bytesNat_add a (p.offset + 1 * 8) 4 4
    _ = n + 2 ^ 32 * n := by
        rw [hb2, hb3]

theorem wrongStride_contract_refuted {h : Heap} {p : PtrDesc} {cap n : Nat} {xs : List Nat}
    (hrep : EntriesRep h p cap n xs) (hK : xs.length = 2) (hn : 0 < n) :
    Ptr.read? { p with elem := .u64 } h 1 ≠ .ok (xs.getD 1 0) := by
  intro he
  have h1 := wrongStride_read_value hrep hK
  rw [h1] at he
  injection he with hv
  have hvlt := hrep.geom.valuesLt 1 (by omega)
  omega

theorem entriesRep_extraSlot_refuted {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {stray : Nat}
    (hrep : EntriesRep h p cap n xs) (hstray : stray ≠ n) :
    ¬ EntriesRep h p cap n (xs ++ [stray]) := by
  intro h'
  have hpre := h'.«prefix» xs.length (by simp)
  have hsent := hrep.sentinel xs.length (Nat.le_refl _) (by omega)
  rw [hsent] at hpre
  have hget : (xs ++ [stray]).getD xs.length 0 = stray := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [hget] at hpre
  exact hstray (by injection hpre with h; exact h.symm)

private theorem entryArray_getD_default {doc : List Nat} {n k d : Nat}
    (hk : k < (entryArray doc n).length) :
    (entryArray doc n).getD k d = (entryArray doc n).getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  rfl

theorem entriesRep_entryArray_prefix {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {doc : List Nat}
    (hrep : EntriesRep h p cap n xs)
    (hQ8 : xs = stage1Positions (docU8 doc n))
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    Ptr.read? p h k = .ok ((entryArray doc n).getD k n) := by
  have hpk : Ptr.read? p h k = .ok ((stage1Positions (docU8 doc n)).getD k 0) := by
    have := hrep.«prefix» k (by rw [hQ8]; exact hk)
    simpa [hQ8] using this
  rw [hpk]
  congr 1
  have hlen : k < (entryArray doc n).length := by
    rw [entryArray_length]
    have := stage1Positions_docU8_length_le doc n
    omega
  rw [entryArray_getD_default (doc := doc) (n := n) (k := k) (d := n) hlen]
  exact (entryArray_getD_real doc n k hk).symm

theorem entriesRep_entryArray_sentinel {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {doc : List Nat}
    (hrep : EntriesRep h p cap n xs)
    (hQ8 : xs = stage1Positions (docU8 doc n))
    {k : Nat}
    (hk : (stage1Positions (docU8 doc n)).length ≤ k)
    (hk' : k < (stage1Positions (docU8 doc n)).length + 8) :
    Ptr.read? p h k = .ok ((entryArray doc n).getD k n) := by
  have hpk : Ptr.read? p h k = .ok n := by
    have := hrep.sentinel k (by rw [hQ8]; exact hk) (by rw [hQ8]; exact hk')
    simpa [hQ8] using this
  rw [hpk]
  congr 1
  have hkn : k < n + 8 := by
    have := stage1Positions_docU8_length_le doc n
    omega
  have hlen : k < (entryArray doc n).length := by
    rw [entryArray_length]
    exact hkn
  rw [entryArray_getD_default (doc := doc) (n := n) (k := k) (d := n) hlen]
  exact (entryArray_sentinel doc n k hk hkn).symm

theorem entriesRep_read_of_spec {h : Heap} {p : PtrDesc} {cap n : Nat}
    {xs : List Nat} {doc : List Nat}
    (hrep : EntriesRep h p cap n xs)
    (hQ8 : xs = stage1Positions (docU8 doc n))
    {ep : List Nat} (hspec : Spec doc n ep)
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    Ptr.read? p h k = .ok (ep.getD k n) := by
  rw [hspec]
  exact entriesRep_entryArray_prefix hrep hQ8 hk

theorem epWitness_entriesRep :
    EntriesRep (epWitnessHeap 2 [0, 1]) (epWitnessPtr 2)
      (blockCount 2 * 64 + 8) 2 [0, 1] :=
  witnessHeap_entriesRep 2 [0, 1] (by decide) (by
    intro k hk
    have hk2 : k < 2 := by simpa using hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> decide) (by decide)

theorem epWitness_pre :
    EntriesPre (epPreHeap 2) (epWitnessPtr 2)
      (blockCount 2 * 64 + 8) 2 [0, 1] := by
  have hbc : blockCount 2 = 1 := by decide
  have hcapfit : [0, 1].length + 8 ≤ blockCount 2 * 64 + 8 := by
    rw [hbc]
    decide
  have hgeom : EntriesGeom (epPreHeap 2) (epWitnessPtr 2)
      (blockCount 2 * 64 + 8) 2 [0, 1] := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, hcapfit, by decide, ?_,
      by decide⟩
    · exact ⟨epPreAlloc 2, by simpa [epWitnessPtr] using epPreHeap_lookup 2⟩
    · intro a ha
      have ha' : (epPreHeap 2).lookup 0 = some a := by simpa [epWitnessPtr] using ha
      rw [epPreHeap_lookup 2] at ha'
      have heq : a = epPreAlloc 2 := by simpa using ha'.symm
      rw [heq]
      simp only [epWitnessPtr, epPreAlloc, Ty.bytes_u32]
      omega
    · intro k hk
      have hk2 : k < 2 := by simpa using hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> decide
  refine ⟨hgeom, by decide, ?_⟩
  intro k hk
  have hb : 0 + k * 4 + 4 ≤ 4 * (blockCount 2 * 64 + 8) := by
    rw [hbc]
    have hk10 : k < 10 := by simpa using hk
    omega
  simp only [Ptr.writeFault?, epWitnessPtr, Ty.bytes_u32, Bool.false_eq_true, if_false,
    epPreHeap_lookup 2, epPreAlloc, decide_eq_true_eq, hb, ite_true]

theorem epWitness_producerConsumer :
    ∃ h' : Heap,
      flatProducer (epWitnessPtr 2) (epPreHeap 2) 2 [0, 1] = .ok h' ∧
      Ptr.read? (epWitnessPtr 2) h' 0 = .ok 0 ∧
      Ptr.read? (epWitnessPtr 2) h' 1 = .ok 1 ∧
      Ptr.read? (epWitnessPtr 2) h' 2 = .ok 2 ∧
      flatEpLoad (epWitnessPtr 2) h' 2 0 = some 0 ∧
      flatEpLoad (epWitnessPtr 2) h' 2 2 = none := by
  obtain ⟨h', hrun, hrep⟩ := flatProducer_entriesRep (hpre := epWitness_pre)
  refine ⟨h', hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (consumer_read_entry hrep (k := 0) (by decide)).1
  · simpa using (consumer_read_entry hrep (k := 1) (by decide)).1
  · exact (consumer_read_sentinel hrep (k := 2) (by decide) (by decide)).1
  · simpa using consumer_flat_guard_entry hrep (k := 0) (by decide)
  · exact consumer_flat_guard_sentinel hrep (k := 2) (by decide) (by decide)

theorem epWitness_wrongStride :
    Ptr.read? (wrongStridePtr 2) (epWitnessHeap 2 [0, 1]) 1 = .ok 8589934594 ∧
    (8589934594 : Nat) ≠ 1 := by
  have h := wrongStride_read_value (hrep := epWitness_entriesRep) (hK := rfl)
  have hval : (2 + 2 ^ 32 * 2 : Nat) = 8589934594 := by decide
  rw [hval] at h
  exact ⟨h, by decide⟩

theorem epWitness_extraSlot :
    EntriesRep (epWitnessHeap 3 [0, 1]) (epWitnessPtr 3)
        (blockCount 3 * 64 + 8) 3 [0, 1] ∧
      ¬ EntriesRep (epWitnessHeap 3 [0, 1]) (epWitnessPtr 3)
        (blockCount 3 * 64 + 8) 3 ([0, 1] ++ [2]) := by
  have hrep : EntriesRep (epWitnessHeap 3 [0, 1]) (epWitnessPtr 3)
      (blockCount 3 * 64 + 8) 3 [0, 1] :=
    witnessHeap_entriesRep 3 [0, 1] (by decide) (by
      intro k hk
      have hk2 : k < 2 := by simpa using hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> decide) (by decide)
  exact ⟨hrep, entriesRep_extraSlot_refuted hrep (by decide)⟩

theorem epWitness_modelBridge :
    Spec [0x5B, 0x30, 0x5D] 3 (entryArray [0x5B, 0x30, 0x5D] 3) ∧
    Ptr.read? (epWitnessPtr 3)
      (epWitnessHeap 3 (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3))) 0 =
        .ok ((entryArray [0x5B, 0x30, 0x5D] 3).getD 0 3) ∧
    Ptr.read? (epWitnessPtr 3)
      (epWitnessHeap 3 (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)))
      ((stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length) = .ok 3 := by
  have hrep : EntriesRep (epWitnessHeap 3 (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)))
      (epWitnessPtr 3) (blockCount 3 * 64 + 8) 3
      (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)) :=
    witnessHeap_entriesRep 3 _ (stage1Positions_docU8_length_le _ 3) (by
      intro k hk
      have hmem : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).getD k 0 ∈
          stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact List.getElem_mem hk
      exact stage1Positions_docU8_lt _ 3 hmem) (by decide)
  refine ⟨rfl, ?_, ?_⟩
  · exact entriesRep_entryArray_prefix hrep rfl (k := 0) (by decide)
  · have hread := entriesRep_entryArray_sentinel hrep rfl (Nat.le_refl _) (by omega)
    have hval : (entryArray [0x5B, 0x30, 0x5D] 3).getD
        (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length 3 = 3 := by
      have hkn : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length < 3 + 8 := by
        have := stage1Positions_docU8_length_le [0x5B, 0x30, 0x5D] 3
        omega
      have hlen : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length <
          (entryArray [0x5B, 0x30, 0x5D] 3).length := by
        rw [entryArray_length]
        exact hkn
      rw [entryArray_getD_default (doc := [0x5B, 0x30, 0x5D]) (n := 3)
        (k := (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length) (d := 3) hlen]
      exact entryArray_sentinel [0x5B, 0x30, 0x5D] 3 _ (Nat.le_refl _) hkn
    exact hread.trans (congrArg Except.ok hval)

end Zjson.ParserProof.Compiled

#print axioms Zjson.ParserProof.Compiled.bytesNat_of_wordByte_u32
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_lookup_some
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_lookup_none
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_lookup_other_alloc
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_byte?_outside
#print axioms Zjson.Semantics.Model.Ptr.storeBytes_initialized_outside
#print axioms Zjson.Semantics.Model.Ptr.readFault?_eq_none_iff
#print axioms Zjson.Semantics.Model.Ptr.read?_value
#print axioms Zjson.Semantics.Model.Ptr.read?_fault_none
#print axioms Zjson.ParserProof.Compiled.read?_storeBytes_self_u32
#print axioms Zjson.ParserProof.Compiled.readFault?_storeBytes_ne_u32
#print axioms Zjson.ParserProof.Compiled.read?_storeBytes_ne_u32
#print axioms Zjson.Semantics.Model.Ptr.writeFault?_storeBytes
#print axioms Zjson.Semantics.Model.HeapFrame.trans
#print axioms Zjson.ParserProof.Compiled.writeEntries_spec
#print axioms Zjson.ParserProof.Compiled.writeSentinels_spec
#print axioms Zjson.ParserProof.Compiled.epAddr_u32
#print axioms Zjson.ParserProof.Compiled.valuesLt_two_pow
#print axioms Zjson.ParserProof.Compiled.entriesRep_readFault
#print axioms Zjson.ParserProof.Compiled.entriesRep_checkedPtrRead
#print axioms Zjson.ParserProof.Compiled.witnessHeap_entriesRep
#print axioms Zjson.Semantics.Model.HeapFrame.mono
#print axioms Zjson.ParserProof.Compiled.heapFrame_union
#print axioms Zjson.ParserProof.Compiled.flatProducer_writes_fit
#print axioms Zjson.ParserProof.Compiled.flatProducer_entriesRep
#print axioms Zjson.ParserProof.Compiled.consumer_read_entry
#print axioms Zjson.ParserProof.Compiled.consumer_read_sentinel
#print axioms Zjson.ParserProof.Compiled.consumer_flat_guard_entry
#print axioms Zjson.ParserProof.Compiled.consumer_flat_guard_sentinel
#print axioms Zjson.ParserProof.Compiled.flatProducer_consumer
#print axioms Zjson.ParserProof.Compiled.wrongStride_read_value
#print axioms Zjson.ParserProof.Compiled.wrongStride_contract_refuted
#print axioms Zjson.ParserProof.Compiled.entriesRep_extraSlot_refuted
#print axioms Zjson.ParserProof.Compiled.entriesRep_entryArray_prefix
#print axioms Zjson.ParserProof.Compiled.entriesRep_entryArray_sentinel
#print axioms Zjson.ParserProof.Compiled.entriesRep_read_of_spec
#print axioms Zjson.ParserProof.Compiled.epWitness_entriesRep
#print axioms Zjson.ParserProof.Compiled.epWitness_pre
#print axioms Zjson.ParserProof.Compiled.epWitness_producerConsumer
#print axioms Zjson.ParserProof.Compiled.epWitness_wrongStride
#print axioms Zjson.ParserProof.Compiled.epWitness_extraSlot
#print axioms Zjson.ParserProof.Compiled.epWitness_modelBridge
