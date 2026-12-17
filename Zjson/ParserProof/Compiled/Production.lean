/-
# The compiled producer's entry stream and the modeled consumer

This module connects the entry-buffer representation of
`Zjson/ParserProof/Compiled/Entries.lean` to the compiled producer's own
words.  The compiled producer is `Zigolean/ReleaseFast/Export/tape_flat.zig`, and
its per-block entry word is built from the four mask words the block classifier
publishes, then clamped to the document's end; the published stream is the set
lanes of those words at their block bases.  This module writes that word and that
stream down over the classifier's four words, and proves them equal to the
model's `stage1Word` and `stage1Positions`.

## Boundary

The classifier's four mask words are the one input this module does not prove.
The unit that publishes them is the residual object `leanllvm_json_s1_masks`, and
no Lean term in this repository executes it: there is no semantics for the linked
object, and no compiler/link correspondence from the pinned fixture to it.  The
row is therefore a hypothesis, `MaskWords (docU8 doc n) q d im sp`, consumed where
the compiled word becomes the model word.  Its failure changes the published
stream, so the hypothesis is load-bearing rather than decorative.

The producer and consumer theorems are stated at the published-stream level: the
positions of the stream at `[0, K_m)`, then the eight `n` sentinels at
`[K_m, K_m + 8)`, with `K_m = (stage1Positions (docU8 doc n)).length`.  They are
not stated at the level of the emitters' physical stores: the per-block vector
and scalar tails are covered by the vendored refinements, and their padding past
the count is immaterial to the published stream.

The read window is `[0, K_m + 8)`, and the bound is part of the bridge theorem's
type rather than prose: nothing is claimed at or past `K_m + 8`, in either
direction.  A slot there still holds the document length in the model's array
while the compiled buffer leaves it untouched, so extending the claim past the
cutoff is false of the compiled producer.

No claim is made for any of the following:

- `MaskWords` itself, or any runtime property of the linked classifier object.
- `MemSafe`, `NoMemFault`, `ReachesNormal`, or walk-level safety.
- A cursor bound for the consumer walk.  The per-index read facts on
  `[0, K_m + 8)` are not a cursor invariant.
- Physical-store fidelity for the Zig transcription: that the Zig bodies
  implement the C bodies the vendored refinements speak about is a source row,
  not a theorem here.
- Compiler/LLVM refinement, link evidence, ABI or FFI correspondence, or
  cross-model whole-JSON safety.
- Any content over `[K_m + 8, cap)`.

The stand-in producer, the representation structures and the consumer load are
those of `Zjson/ParserProof/Compiled/Entries.lean`, unchanged; this module adds
the word-level and stream-level identities and their consumer consequences.
-/
import Zjson.ParserProof.Compiled.Entries
import Zjson.ParserProof.Stage1.Defs

set_option autoImplicit false

namespace Zjson.ParserProof.Compiled

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.ParserProof.Stage1
open Zjson.ReleaseFast.Staging
open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.Refinement.JsonScanSpec

/-! ## The content-free pre-state -/

/-- The compiled `ep` region's pre-state, content-free: geometry, the allocation
that covers the region, and the document bound.  No field mentions the positions,
the count or the sentinel value; those are the producer's output. -/
structure EntriesBase (h : Heap) (p : PtrDesc) (cap n : Nat) : Prop where
  elem_u32 : p.elem = .u32
  many : p.many = true
  writableDesc : p.isConst = false
  aligned4 : p.offset % 4 = 0
  aligned16 : p.offset % 16 = 0
  live : ∃ a : Alloc, h.lookup p.alloc = some a
  extent : ∀ a : Alloc, h.lookup p.alloc = some a →
    p.offset + cap * p.elem.bytes ≤ a.extent
  capacity : cap = blockCount n * 64 + 8
  nBound30 : n < 2 ^ 30

/-! ## The four mask words, as the specification names them -/

def maskQuote (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specQuote64 (blockLo (padded bs) i) (blockHi (padded bs) i)
    (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))

def maskDelim (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specDelimiter64 (blockLo (padded bs) i) (blockHi (padded bs) i)
    (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))

def maskInStr (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specInString64 (blockLo (padded bs) i) (blockHi (padded bs) i)
    (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))

def maskSpace (bs : List UInt8) (i : Nat) : BitVec 64 :=
  specSpace64 (blockLo (padded bs) i) (blockHi (padded bs) i)
    (classCarryAt (padded bs) ⟨false, false⟩ (64 * i))

/-! ## The classifier row -/

/-- The classifier row: for every block of the document, the four mask words the
unit publishes are the specification's four masks at that block's padded bytes and
carried state.  This is the one input the module does not prove: the unit that
publishes them is the residual C object, and no Lean term in this repository
executes it. -/
structure MaskWords (bs : List UInt8) (q d im sp : Nat → BitVec 64) : Prop where
  quote : ∀ i, i < blocksOf bs.length → q i = maskQuote bs i
  delim : ∀ i, i < blocksOf bs.length → d i = maskDelim bs i
  inString : ∀ i, i < blocksOf bs.length → im i = maskInStr bs i
  space : ∀ i, i < blocksOf bs.length → sp i = maskSpace bs i

/-! ## The compiled word and stream -/

/-- The run start block `i` is entered with, as the compiled loop keeps it: the
previous block's top lane of `~(quote | delim | in_string | ws)`. -/
def emittedPrevS (q d im sp : Nat → BitVec 64) (i : Nat) : Bool :=
  if i = 0 then false
  else (~~~ (q (i - 1) ||| d (i - 1) ||| im (i - 1) ||| sp (i - 1))).getLsbD 63

/-- The per-block entry word `tape_flat.zig` computes from the four mask words,
the carried run start, and the document's end clamp. -/
def emittedWord (q d im sp : Nat → BitVec 64) (bs : List UInt8) (i : Nat) : BitVec 64 :=
  let s := ~~~ (q i ||| d i ||| im i ||| sp i)
  let e := q i ||| (d i &&& ~~~ im i) |||
    (s &&& ~~~ ((s <<< 1) ||| (if emittedPrevS q d im sp i then 1 else 0)))
  e &&& limMask (bs.length - 64 * i)

/-- The stream the compiled producer publishes before its sentinels: the set lanes
of each block's entry word at the block's base, block order preserved. -/
def emittedPositions (q d im sp : Nat → BitVec 64) (bs : List UInt8) : List Nat :=
  ((List.range (blocksOf bs.length)).map
    (fun i => positionsOf (emittedWord q d im sp bs i) (64 * i))).flatten

/-! ## The carried run start is the model's -/

theorem emittedPrevS_eq_stage1PrevS (bs : List UInt8) (q d im sp : Nat → BitVec 64)
    (hmask : MaskWords bs q d im sp) {i : Nat} (hi : i < blocksOf bs.length) :
    emittedPrevS q d im sp i = stage1PrevS bs i := by
  cases i with
  | zero => simp [emittedPrevS, stage1PrevS]
  | succ j =>
      have hj : j < blocksOf bs.length := by omega
      have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [emittedPrevS, stage1PrevS, hne, ite_false, Nat.add_sub_cancel,
        hmask.quote j hj, hmask.delim j hj, hmask.inString j hj, hmask.space j hj,
        maskQuote, maskDelim, maskInStr, maskSpace, specScalar64]

/-! ## The word and stream identities -/

theorem emittedWord_eq_stage1Word (bs : List UInt8) (q d im sp : Nat → BitVec 64)
    (hmask : MaskWords bs q d im sp) {i : Nat} (hi : i < blocksOf bs.length) :
    emittedWord q d im sp bs i = stage1Word bs i := by
  have hprev := emittedPrevS_eq_stage1PrevS bs q d im sp hmask hi
  simp only [emittedWord, stage1Word, hmask.quote i hi, hmask.delim i hi,
    hmask.inString i hi, hmask.space i hi, hprev, maskQuote, maskDelim, maskInStr,
    maskSpace, entryMask64, structuralOnly64, scalarStarts64, specScalar64]

theorem emittedPositions_eq_stage1Positions (bs : List UInt8)
    (q d im sp : Nat → BitVec 64) (hmask : MaskWords bs q d im sp) :
    emittedPositions q d im sp bs = stage1Positions bs := by
  unfold emittedPositions stage1Positions
  have h : (List.range (blocksOf bs.length)).map
      (fun i => positionsOf (emittedWord q d im sp bs i) (64 * i)) =
      (List.range (blocksOf bs.length)).map
        (fun i => positionsOf (stage1Word bs i) (64 * i)) := by
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun w => positionsOf w (64 * i))
      (emittedWord_eq_stage1Word bs q d im sp hmask (List.mem_range.mp hi))
  rw [h]

/-! ## The cursor identity -/

theorem emittedPositions_length_eq_cursor (bs : List UInt8)
    (q d im sp : Nat → BitVec 64) :
    (emittedPositions q d im sp bs).length =
      ((List.range (blocksOf bs.length)).map
        (fun i => (BitLanes.setLanes (emittedWord q d im sp bs i)).length)).sum := by
  unfold emittedPositions positionsOf
  rw [List.length_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, List.length_map]

/-! ## The pre-state discharges into the representation's pre-relation -/

theorem entriesGeom_of_base {h : Heap} {p : PtrDesc} {cap n : Nat} {doc : List Nat}
    (hbase : EntriesBase h p cap n) :
    EntriesGeom h p cap n (stage1Positions (docU8 doc n)) := by
  have hlen := stage1Positions_docU8_length_le doc n
  have hb30 : n < 2 ^ 30 := hbase.nBound30
  have hfit : (stage1Positions (docU8 doc n)).length + 8 ≤ cap := by
    have hcap := hbase.capacity
    have hbc : blockCount n = blocksOf n := rfl
    have hb := blocksOf_le n
    omega
  refine ⟨hbase.elem_u32, hbase.many, hbase.writableDesc, hbase.aligned4,
    hbase.aligned16, hbase.live, hbase.extent, hbase.capacity, hfit, hlen, ?_,
    by omega⟩
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact stage1Positions_docU8_lt doc n (List.getElem_mem hk)

theorem entriesPre_of_base {h : Heap} {p : PtrDesc} {cap n : Nat} {doc : List Nat}
    (hbase : EntriesBase h p cap n) :
    EntriesPre h p cap n (stage1Positions (docU8 doc n)) := by
  have hgeom := entriesGeom_of_base (p := p) (cap := cap) (n := n) (doc := doc) hbase
  refine ⟨hgeom, hbase.nBound30, ?_⟩
  intro k hk
  rcases hbase.live with ⟨a, ha⟩
  have hcapk : k + 1 ≤ cap := by
    have := hgeom.fit
    omega
  have hbound : p.offset + k * p.elem.bytes + p.elem.bytes ≤ a.extent := by
    have hcap_le : (k + 1) * p.elem.bytes ≤ cap * p.elem.bytes :=
      Nat.mul_le_mul_right _ hcapk
    have hext := hbase.extent a ha
    have heq : p.offset + k * p.elem.bytes + p.elem.bytes =
        p.offset + (k + 1) * p.elem.bytes := by
      rw [Nat.succ_mul]
      omega
    omega
  simp only [Ptr.writeFault?, hbase.writableDesc, Bool.false_eq_true, ite_false, ha,
    decide_eq_true_eq, hbound, ite_true]

/-! ## Producer establishment -/

theorem emitted_entriesRep {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    (q d im sp : Nat → BitVec 64)
    (hbase : EntriesBase h p cap n)
    (hmask : MaskWords (docU8 doc n) q d im sp) :
    ∃ h' : Heap,
      flatProducer p h n (emittedPositions q d im sp (docU8 doc n)) = .ok h' ∧
      EntriesRep h' p cap n (emittedPositions q d im sp (docU8 doc n)) := by
  have hpre := entriesPre_of_base (p := p) (cap := cap) (n := n) (doc := doc) hbase
  have hpos := emittedPositions_eq_stage1Positions (docU8 doc n) q d im sp hmask
  rw [hpos]
  exact flatProducer_entriesRep hpre

theorem emitted_entriesRep_stage1 {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    (q d im sp : Nat → BitVec 64)
    (hbase : EntriesBase h p cap n)
    (hmask : MaskWords (docU8 doc n) q d im sp) :
    ∃ h' : Heap,
      flatProducer p h n (stage1Positions (docU8 doc n)) = .ok h' ∧
      EntriesRep h' p cap n (stage1Positions (docU8 doc n)) := by
  obtain ⟨h', hrun, hrep⟩ := emitted_entriesRep q d im sp hbase hmask
  have hpos := emittedPositions_eq_stage1Positions (docU8 doc n) q d im sp hmask
  rw [hpos] at hrun hrep
  exact ⟨h', hrun, hrep⟩

/-! ## Consumer reads -/

theorem emitted_read_entry {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    (hrep : EntriesRep h p cap n (stage1Positions (docU8 doc n)))
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    Ptr.read? p h k = .ok ((entryArray doc n).getD k n) ∧ CheckedPtrRead p h k := by
  refine ⟨entriesRep_entryArray_prefix (hrep := hrep) (hQ8 := rfl) hk, ?_⟩
  exact entriesRep_checkedPtrRead hrep (by
    have := stage1Positions_docU8_length_le doc n
    omega)

theorem emitted_read_sentinel {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    (hrep : EntriesRep h p cap n (stage1Positions (docU8 doc n)))
    {k : Nat}
    (hk : (stage1Positions (docU8 doc n)).length ≤ k)
    (hk' : k < (stage1Positions (docU8 doc n)).length + 8) :
    Ptr.read? p h k = .ok ((entryArray doc n).getD k n) ∧ CheckedPtrRead p h k := by
  refine ⟨entriesRep_entryArray_sentinel (hrep := hrep) (hQ8 := rfl) hk hk', ?_⟩
  exact entriesRep_checkedPtrRead hrep hk'

theorem emitted_read_of_spec {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    {ep : List Nat}
    (hrep : EntriesRep h p cap n (stage1Positions (docU8 doc n)))
    (hspec : Spec doc n ep)
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length + 8) :
    Ptr.read? p h k = .ok (ep.getD k n) := by
  rw [hspec]
  by_cases hkL : k < (stage1Positions (docU8 doc n)).length
  · exact entriesRep_entryArray_prefix (hrep := hrep) (hQ8 := rfl) hkL
  · exact entriesRep_entryArray_sentinel (hrep := hrep) (hQ8 := rfl)
      (Nat.le_of_not_lt hkL) hk

theorem emitted_flatGuard_entry {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    (hrep : EntriesRep h p cap n (stage1Positions (docU8 doc n)))
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    flatEpLoad p h n k = some ((entryArray doc n).getD k n) := by
  have hlen : k < (entryArray doc n).length := by
    rw [entryArray_length]
    have := stage1Positions_docU8_length_le doc n
    omega
  have hd : (entryArray doc n).getD k n = (entryArray doc n).getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen]
    rfl
  have hlt : (entryArray doc n).getD k n < n := by
    rw [hd, entryArray_getD_real doc n k hk]
    exact hrep.geom.valuesLt k hk
  simp only [flatEpLoad, (emitted_read_entry hrep hk).1]
  rw [ite_eq_left hlt]

theorem emitted_flatGuard_sentinel {h : Heap} {p : PtrDesc} {cap : Nat} {doc : List Nat} {n : Nat}
    (hrep : EntriesRep h p cap n (stage1Positions (docU8 doc n)))
    {k : Nat}
    (hk : (stage1Positions (docU8 doc n)).length ≤ k)
    (hk' : k < (stage1Positions (docU8 doc n)).length + 8) :
    flatEpLoad p h n k = none := by
  have hlen : k < (entryArray doc n).length := by
    rw [entryArray_length]
    have := stage1Positions_docU8_length_le doc n
    omega
  have hd : (entryArray doc n).getD k n = (entryArray doc n).getD k 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen]
    rfl
  have hval : (entryArray doc n).getD k n = n := by
    rw [hd]
    exact entryArray_sentinel doc n k hk (by
      have := stage1Positions_docU8_length_le doc n
      omega)
  have hlt : ¬ ((entryArray doc n).getD k n < n) := by
    rw [hval]
    omega
  simp only [flatEpLoad, (emitted_read_sentinel hrep hk hk').1]
  rw [ite_eq_right hlt]

/-! ## Producer and consumer in one statement -/

theorem emitted_producer_consumer {h : Heap} {p : PtrDesc} {cap : Nat}
    {doc : List Nat} {n : Nat}
    (q d im sp : Nat → BitVec 64)
    (hbase : EntriesBase h p cap n)
    (hmask : MaskWords (docU8 doc n) q d im sp)
    {k : Nat} (hk : k < (stage1Positions (docU8 doc n)).length) :
    ∃ h' : Heap,
      flatProducer p h n (stage1Positions (docU8 doc n)) = .ok h' ∧
      Ptr.read? p h' k = .ok ((entryArray doc n).getD k n) ∧
      flatEpLoad p h' n k = some ((entryArray doc n).getD k n) ∧
      CheckedPtrRead p h' k := by
  obtain ⟨h', hrun, hrep⟩ := emitted_entriesRep_stage1 q d im sp hbase hmask
  exact ⟨h', hrun, (emitted_read_entry hrep hk).1,
    emitted_flatGuard_entry hrep hk, (emitted_read_entry hrep hk).2⟩

/-! ## The cutoff is tight -/

theorem emitted_cutoff_tight {doc : List Nat} {n : Nat}
    (hnb : n < 2 ^ 30) (hn : 0 < n)
    (hk : (stage1Positions (docU8 doc n)).length < n) :
    ∃ h' : Heap,
      flatProducer (epWitnessPtr n) (epPreHeap n) n
        (stage1Positions (docU8 doc n)) = .ok h' ∧
      (entryArray doc n).getD ((stage1Positions (docU8 doc n)).length + 8) n = n ∧
      Ptr.read? (epWitnessPtr n) h'
        ((stage1Positions (docU8 doc n)).length + 8) = .error .uninitializedRead := by
  have hlook : (epPreHeap n).lookup (epWitnessPtr n).alloc = some (epPreAlloc n) := by
    simp [epWitnessPtr, epPreHeap, Heap.lookup, Heap.setAlloc, Heap.empty]
  have hbase : EntriesBase (epPreHeap n) (epWitnessPtr n) (blockCount n * 64 + 8) n := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨epPreAlloc n, hlook⟩, ?_, rfl, hnb⟩
    intro a ha
    rw [hlook] at ha
    have haa : a = epPreAlloc n := by simpa using ha.symm
    rw [haa]
    simp only [epWitnessPtr, epPreAlloc, Ty.bytes_u32]
    omega
  have hpre := entriesPre_of_base (p := epWitnessPtr n) (cap := blockCount n * 64 + 8)
    (n := n) (doc := doc) hbase
  obtain ⟨h1, hrun1, hrep⟩ := flatProducer_entriesRep (hpre := hpre)
  obtain ⟨h2, hrun2, -, hframe⟩ := flatProducer_writes_fit (hpre := hpre)
  have hEq : h1 = h2 := by
    rw [hrun1] at hrun2
    injection hrun2 with h
  subst hEq
  obtain ⟨a, ha⟩ : ∃ a, h1.lookup (epWitnessPtr n).alloc = some a := hrep.geom.live
  have hkL : (stage1Positions (docU8 doc n)).length ≤ n :=
    stage1Positions_docU8_length_le doc n
  have hnle : n ≤ blockCount n * 64 := by
    have hb := blocksOf_le n
    have hbc : blockCount n = blocksOf n := rfl
    omega
  have hbnd : (epWitnessPtr n).offset +
      ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes +
      (epWitnessPtr n).elem.bytes ≤ a.extent := by
    have hext := hrep.geom.extent a ha
    simp only [epWitnessPtr, Ty.bytes_u32] at hext ⊢
    omega
  have hexcl : ¬ ((epWitnessPtr n).alloc = (epWitnessPtr n).alloc ∧
      (epWitnessPtr n).offset ≤ (epWitnessPtr n).offset +
        ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes + 3 ∧
      (epWitnessPtr n).offset +
        ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes + 3 <
        (epWitnessPtr n).offset +
        ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes) := by
    intro hmem
    simp only [epWitnessPtr, Ty.bytes_u32] at hmem
    omega
  have hbnd4 : 0 + ((stage1Positions (docU8 doc n)).length + 8) * 4 + 4 ≤ a.extent := by
    simpa only [epWitnessPtr, Ty.bytes_u32] using hbnd
  have hinit_false : Heap.initialized (epPreHeap n) (epWitnessPtr n).alloc
      ((epWitnessPtr n).offset +
        ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes + 3) =
      false := by
    simp only [Heap.initialized, hlook, epPreAlloc, Alloc.readable, Bool.and_false]
  have hinit : a.readable ((epWitnessPtr n).offset +
      ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes + 3) =
      false := by
    have hfr := hframe.2 (epWitnessPtr n).alloc
      ((epWitnessPtr n).offset +
        ((stage1Positions (docU8 doc n)).length + 8) * (epWitnessPtr n).elem.bytes + 3) hexcl
    rw [hinit_false] at hfr
    simpa only [Heap.initialized, ha] using hfr
  have hinit4 : a.readable
      (0 + ((stage1Positions (docU8 doc n)).length + 8) * 4 + 3) = false := by
    simpa only [epWitnessPtr, Ty.bytes_u32] using hinit
  have hfault : Ptr.readFault? (epWitnessPtr n) h1
      ((stage1Positions (docU8 doc n)).length + 8) = some .uninitializedRead := by
    unfold Ptr.readFault?
    rw [ha]
    simp only [epWitnessPtr, Ty.bytes_u32, decide_eq_true_eq, hbnd4, ite_true]
    show Ptr.uninit? a (0 + ((stage1Positions (docU8 doc n)).length + 8) * 4) (3 + 1) =
      some .uninitializedRead
    rw [Ptr.uninit?]
    simp only [hinit4, Bool.false_eq_true, ite_false]
  refine ⟨h1, hrun1, ?_, ?_⟩
  · have hlen : (stage1Positions (docU8 doc n)).length + 8 < (entryArray doc n).length := by
      rw [entryArray_length]
      omega
    have hd : (entryArray doc n).getD ((stage1Positions (docU8 doc n)).length + 8) n =
        (entryArray doc n).getD ((stage1Positions (docU8 doc n)).length + 8) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlen]
      rfl
    rw [hd]
    exact entryArray_sentinel doc n ((stage1Positions (docU8 doc n)).length + 8)
      (by omega) (by omega)
  · simp only [Ptr.read?, hfault]

/-! ## The classifier row is load-bearing -/

theorem emitted_mask_row_load_bearing :
    emittedPositions (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (docU8 [0x5B, 0x30, 0x5D] 3) ≠
      stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3) := by
  decide

/-! ## The numeric bound -/

theorem emitted_block_bound {doc : List Nat} {n : Nat} (hnb : n < 2 ^ 30) :
    64 * (0 + blocksOf (docU8 doc n).length) + 63 < 2 ^ 32 := by
  have hb := blocksOf_lt (docU8 doc n).length
  have hlen := docU8_length_le doc n
  omega

/-! ## Non-triviality witnesses -/

theorem emittedPositions_witness :
    emittedPositions (maskQuote (docU8 [0x5B, 0x30, 0x5D] 3))
      (maskDelim (docU8 [0x5B, 0x30, 0x5D] 3))
      (maskInStr (docU8 [0x5B, 0x30, 0x5D] 3))
      (maskSpace (docU8 [0x5B, 0x30, 0x5D] 3))
      (docU8 [0x5B, 0x30, 0x5D] 3) = [0, 1, 2] := by
  rw [emittedPositions_eq_stage1Positions (bs := docU8 [0x5B, 0x30, 0x5D] 3) _ _ _ _
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩]
  decide

theorem emitted_producerConsumer_witness :
    ∃ h' : Heap,
      flatProducer (epWitnessPtr 3) (epPreHeap 3) 3
        (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)) = .ok h' ∧
      Ptr.read? (epWitnessPtr 3) h' 0 = .ok 0 ∧
      Ptr.read? (epWitnessPtr 3) h' 1 = .ok 1 ∧
      Ptr.read? (epWitnessPtr 3) h' 2 = .ok 2 ∧
      Ptr.read? (epWitnessPtr 3) h' 3 = .ok 3 ∧
      flatEpLoad (epWitnessPtr 3) h' 3 0 = some 0 ∧
      flatEpLoad (epWitnessPtr 3) h' 3 3 = none := by
  have hlook : (epPreHeap 3).lookup (epWitnessPtr 3).alloc = some (epPreAlloc 3) := by
    simp [epWitnessPtr, epPreHeap, Heap.lookup, Heap.setAlloc, Heap.empty]
  have hbase : EntriesBase (epPreHeap 3) (epWitnessPtr 3) (blockCount 3 * 64 + 8) 3 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨epPreAlloc 3, hlook⟩, ?_, rfl, by decide⟩
    intro a ha
    rw [hlook] at ha
    have haa : a = epPreAlloc 3 := by simpa using ha.symm
    rw [haa]
    simp only [epWitnessPtr, epPreAlloc, Ty.bytes_u32]
    omega
  have hpre := entriesPre_of_base (p := epWitnessPtr 3) (cap := blockCount 3 * 64 + 8)
    (n := 3) (doc := [0x5B, 0x30, 0x5D]) hbase
  obtain ⟨h', hrun, hrep⟩ := flatProducer_entriesRep (hpre := hpre)
  have hpos : stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3) = [0, 1, 2] := by decide
  have hK : (stage1Positions (docU8 [0x5B, 0x30, 0x5D] 3)).length = 3 := by
    rw [hpos]
    rfl
  have hg0 : ([0, 1, 2] : List Nat).getD 0 0 = 0 := by decide
  have hg1 : ([0, 1, 2] : List Nat).getD 1 0 = 1 := by decide
  have hg2 : ([0, 1, 2] : List Nat).getD 2 0 = 2 := by decide
  refine ⟨h', hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr := (consumer_read_entry hrep (k := 0) (by rw [hK]; decide)).1
    rw [hpos, hg0] at hr
    exact hr
  · have hr := (consumer_read_entry hrep (k := 1) (by rw [hK]; decide)).1
    rw [hpos, hg1] at hr
    exact hr
  · have hr := (consumer_read_entry hrep (k := 2) (by rw [hK]; decide)).1
    rw [hpos, hg2] at hr
    exact hr
  · exact (consumer_read_sentinel hrep (k := 3) (by rw [hK]; decide)
      (by rw [hK]; decide)).1
  · have hr := consumer_flat_guard_entry hrep (k := 0) (by rw [hK]; decide)
    rw [hpos, hg0] at hr
    exact hr
  · exact consumer_flat_guard_sentinel hrep (k := 3) (by rw [hK]; decide)
      (by rw [hK]; decide)

/- The concrete instances behind the tightness and block-bound statements: the
   single-delimiter document has `K_m = 1 < 3 = n`, so the tightness statement
   applies at a slot the compiled buffer leaves untouched, and the numeric bound
   holds at the three-byte document. -/

example : (stage1Positions (docU8 [0x5B] 3)).length = 1 := by
  decide

example :
    ∃ h' : Heap,
      flatProducer (epWitnessPtr 3) (epPreHeap 3) 3
        (stage1Positions (docU8 [0x5B] 3)) = .ok h' ∧
      (entryArray [0x5B] 3).getD ((stage1Positions (docU8 [0x5B] 3)).length + 8) 3 = 3 ∧
      Ptr.read? (epWitnessPtr 3) h'
        ((stage1Positions (docU8 [0x5B] 3)).length + 8) = .error .uninitializedRead :=
  emitted_cutoff_tight (doc := [0x5B]) (n := 3) (by decide) (by decide) (by decide)

example :
    64 * (0 + blocksOf (docU8 [0x5B, 0x30, 0x5D] 3).length) + 63 < 2 ^ 32 :=
  emitted_block_bound (doc := [0x5B, 0x30, 0x5D]) (n := 3) (by decide)

end Zjson.ParserProof.Compiled

#print axioms Zjson.ParserProof.Compiled.emittedPrevS_eq_stage1PrevS
#print axioms Zjson.ParserProof.Compiled.emittedWord_eq_stage1Word
#print axioms Zjson.ParserProof.Compiled.emittedPositions_eq_stage1Positions
#print axioms Zjson.ParserProof.Compiled.emittedPositions_length_eq_cursor
#print axioms Zjson.ParserProof.Compiled.entriesGeom_of_base
#print axioms Zjson.ParserProof.Compiled.entriesPre_of_base
#print axioms Zjson.ParserProof.Compiled.emitted_entriesRep
#print axioms Zjson.ParserProof.Compiled.emitted_entriesRep_stage1
#print axioms Zjson.ParserProof.Compiled.emitted_read_entry
#print axioms Zjson.ParserProof.Compiled.emitted_read_sentinel
#print axioms Zjson.ParserProof.Compiled.emitted_read_of_spec
#print axioms Zjson.ParserProof.Compiled.emitted_flatGuard_entry
#print axioms Zjson.ParserProof.Compiled.emitted_flatGuard_sentinel
#print axioms Zjson.ParserProof.Compiled.emitted_producer_consumer
#print axioms Zjson.ParserProof.Compiled.emitted_cutoff_tight
#print axioms Zjson.ParserProof.Compiled.emitted_mask_row_load_bearing
#print axioms Zjson.ParserProof.Compiled.emitted_block_bound
#print axioms Zjson.ParserProof.Compiled.emittedPositions_witness
#print axioms Zjson.ParserProof.Compiled.emitted_producerConsumer_witness
