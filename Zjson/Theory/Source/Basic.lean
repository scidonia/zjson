/-
The source-level total-correctness contract: its vocabulary, the compaction
counter and selector, the canonical heap, and the kernel's descriptors,
environments, and slice accesses.
-/

import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.Basic

namespace Zjson.Theory.Source

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-! ## Total-correctness vocabulary -/

/-- A state assertion: a predicate over the locals and heap at a program point. -/
def StateAssertion := Env → Heap → Prop

/-- A result assertion: a predicate over the returned value and final heap. -/
def ResultAssertion := Zjson.Semantics.Exec.Value → Heap → Prop

/-- A finite execution to a normal return of `v`, leaving heap `h`. -/
def TerminatesTo (c : Config) (v : Zjson.Semantics.Exec.Value) (h : Heap) : Prop :=
  ∃ n, ∃ l : Env, Steps n c ⟨l, h, .ret v, []⟩

/-- Every allocation satisfying the retained resource `R` survives unchanged. -/
def FramePreserved (h0 h1 : Heap) (R : AllocId → Alloc → Prop) : Prop :=
  ∀ id a, R id a → h0.lookup id = some a → h1.lookup id = some a

/-- Total correctness: from every state satisfying `pre`, a finite execution returns a
value and heap satisfying `post`, and the retained resource `R` survives untouched. -/
def SourceTotalCorrect (c : Config) (pre : StateAssertion) (post : ResultAssertion)
    (R : AllocId → Alloc → Prop) : Prop :=
  pre c.locals c.heap →
    ∃ v h, TerminatesTo c v h ∧ post v h ∧ FramePreserved c.heap h R

/-! ## Compaction counter and selector -/

/-- The number of nonzero bytes among the first `i` bytes of `f`. -/
def countNZ (f : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | i + 1 => countNZ f i + (if f i = 0 then 0 else 1)

/-- The `j`-th nonzero byte among the first `i` bytes of `f`; `0` past the count. -/
def nthNZ (f : Nat → UInt8) : Nat → Nat → UInt8
  | 0, _ => 0
  | i + 1, j =>
      if f i = 0 then nthNZ f i j
      else if j < countNZ f i then nthNZ f i j
      else if j = countNZ f i then f i
      else 0

theorem countNZ_succ_zero (f : Nat → UInt8) (i : Nat) (h : f i = 0) :
    countNZ f (i + 1) = countNZ f i := by simp [countNZ, h]

theorem countNZ_succ_pos (f : Nat → UInt8) (i : Nat) (h : f i ≠ 0) :
    countNZ f (i + 1) = countNZ f i + 1 := by simp [countNZ, h]

theorem countNZ_le (f : Nat → UInt8) (i : Nat) : countNZ f i ≤ i := by
  induction i with
  | zero => simp [countNZ]
  | succ i ih =>
      by_cases h : f i = 0
      · rw [countNZ_succ_zero f i h]; omega
      · rw [countNZ_succ_pos f i h]; omega

theorem nthNZ_lt (f : Nat → UInt8) (i j : Nat) (h : j < countNZ f i) :
    nthNZ f (i + 1) j = nthNZ f i j := by
  simp only [nthNZ]
  by_cases h0 : f i = 0
  · simp [h0]
  · by_cases h1 : j < countNZ f i
    · simp [h0, h1]
    · exact absurd h h1

theorem nthNZ_eq (f : Nat → UInt8) (i : Nat) (h : f i ≠ 0) :
    nthNZ f (i + 1) (countNZ f i) = f i := by simp [nthNZ, h]

theorem nthNZ_ge (f : Nat → UInt8) (i j : Nat) (h : countNZ f i ≤ j) :
    nthNZ f i j = 0 := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
      simp only [nthNZ]
      by_cases h0 : f i = 0
      · simp only [h0, ite_true]
        exact ih j (by rwa [countNZ_succ_zero f i h0] at h)
      · have hc : countNZ f (i + 1) = countNZ f i + 1 := countNZ_succ_pos f i h0
        rw [hc] at h
        have hlt : ¬ j < countNZ f i := by omega
        have hne : j ≠ countNZ f i := by omega
        simp [h0, hlt, hne]

theorem nthNZ_zero_step (f : Nat → UInt8) (i j : Nat) (h : f i = 0) :
    nthNZ f (i + 1) j = nthNZ f i j := by
  simp only [nthNZ]
  by_cases h1 : j < countNZ f i
  · simp [h]
  · have hge : countNZ f i ≤ j := by omega
    rw [nthNZ_ge f i j hge]
    simp [h]

/-! ## The canonical heap -/

/-- Destination byte `j` under prefix length `k`: the compaction byte inside the
written prefix, the original byte outside it. -/
def dstBytes (f g : Nat → UInt8) (i k j : Nat) : UInt8 :=
  if j < k then nthNZ f i j else g j

/-- Destination initialization at byte `j` under prefix length `k`. -/
def dstInit (di : Nat → Bool) (k j : Nat) : Bool :=
  if j < k then true else di j

/-- The destination allocation: extent `dstLen`, written prefix of length `k`
computed from the first `i` source bytes, original content elsewhere. -/
def dstAlloc (dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool) (i k : Nat) : Alloc :=
  ⟨dstLen, dstBytes f g i k, dstInit di k⟩

/-- The canonical source allocation: extent `srcLen`, bytes `f`, every in-bounds
byte initialized. -/
def srcAlloc (srcLen : Nat) (f : Nat → UInt8) : Alloc :=
  ⟨srcLen, f, fun j => decide (j < srcLen)⟩

/-- The canonical heap: the source allocation at `srcId`, the destination
allocation at `dstId`, and the base heap everywhere else. -/
def heapAt (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (i k : Nat) (base : AllocId → Option Alloc) : Heap :=
  ⟨fun id =>
    if id = srcId then some (srcAlloc srcLen f)
    else if id = dstId then some (dstAlloc dstLen f g di i k)
    else base id⟩

theorem heap_eq_of_allocs {h1 h2 : Heap} (h : h1.allocs = h2.allocs) : h1 = h2 := by
  cases h1; cases h2; simp_all

theorem dstAlloc_setByte (dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (i k : Nat) (hk : k = countNZ f i) (hb : f i ≠ 0) :
    (dstAlloc dstLen f g di i k).setByte k (f i)
      = dstAlloc dstLen f g di (i + 1) (k + 1) := by
  simp only [Alloc.setByte, dstAlloc, dstBytes]
  congr 1
  · funext j
    by_cases hjk : j = k
    · subst hjk
      simp [dstBytes, hk, nthNZ_eq f i hb]
    · by_cases hlt : j < k
      · have hlt' : j < k + 1 := by omega
        simp [dstBytes, hjk, hlt, hlt', nthNZ_lt f i j (by omega)]
      · have hge' : ¬ j < k + 1 := by omega
        simp [dstBytes, hjk, hlt, hge']
  · funext j
    by_cases hjk : j = k
    · subst hjk; simp [dstInit]
    · by_cases hlt : j < k
      · simp [dstInit, hjk, hlt, show j < k + 1 by omega]
      · simp [dstInit, hjk, hlt, show ¬ j < k + 1 by omega]

theorem heapAt_setByte (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : srcId ≠ dstId) (hk : k = countNZ f i) (hb : f i ≠ 0) :
    (heapAt srcId dstId srcLen dstLen f g di i k base).setByte dstId k (f i)
      = heapAt srcId dstId srcLen dstLen f g di (i + 1) (k + 1) base := by
  have hlook : (heapAt srcId dstId srcLen dstLen f g di i k base).lookup dstId
      = some (dstAlloc dstLen f g di i k) := by
    simp [heapAt, Heap.lookup, Ne.symm hne]
  have hset : Heap.setByte (heapAt srcId dstId srcLen dstLen f g di i k base) dstId k (f i)
      = Heap.setAlloc (heapAt srcId dstId srcLen dstLen f g di i k base) dstId
          ((dstAlloc dstLen f g di i k).setByte k (f i)) := by
    simp [Heap.setByte, hlook]
  rw [hset, dstAlloc_setByte dstLen f g di i k hk hb]
  apply heap_eq_of_allocs
  funext x
  simp only [Heap.setAlloc, heapAt]
  by_cases hid : x = dstId
  · subst hid; simp [Ne.symm hne]
  · by_cases his : x = srcId
    · subst his; simp [hid]
    · simp [hid, his]

theorem heapAt_zero (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc) (h0 : f i = 0) :
    heapAt srcId dstId srcLen dstLen f g di (i + 1) k base
      = heapAt srcId dstId srcLen dstLen f g di i k base := by
  apply heap_eq_of_allocs
  funext x
  simp only [heapAt]
  by_cases hid : x = dstId
  · subst hid
    have hb : dstAlloc dstLen f g di (i + 1) k = dstAlloc dstLen f g di i k := by
      simp only [dstAlloc]
      congr 1 <;> funext j <;> simp [dstBytes, nthNZ_zero_step f i j h0]
    rw [hb]
  · by_cases his : x = srcId
    · subst his; simp [hid]
    · simp [hid, his]

theorem heapAt_lookup_src (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc) :
    (heapAt srcId dstId srcLen dstLen f g di i k base).lookup srcId
      = some (srcAlloc srcLen f) := by
  simp [heapAt, Heap.lookup]

theorem heapAt_lookup_dst (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : dstId ≠ srcId) :
    (heapAt srcId dstId srcLen dstLen f g di i k base).lookup dstId
      = some (dstAlloc dstLen f g di i k) := by
  simp [heapAt, Heap.lookup, hne]

theorem heapAt_lookup_other (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    {id : AllocId} (his : id ≠ srcId) (hid : id ≠ dstId) :
    (heapAt srcId dstId srcLen dstLen f g di i k base).lookup id = base id := by
  simp [heapAt, Heap.lookup, his, hid]

theorem heapAt_byte_dst_lt (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : dstId ≠ srcId) (hk : k ≤ dstLen) {j : Nat} (hj : j < k) :
    Heap.byte? (heapAt srcId dstId srcLen dstLen f g di i k base) dstId j
      = some (nthNZ f i j) := by
  have hj' : j < dstLen := by omega
  simp [heapAt, Heap.byte?, Heap.lookup, dstAlloc, dstBytes, Alloc.inBounds, hne, hj, hj']

theorem heapAt_byte_dst_ge (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : dstId ≠ srcId) {j : Nat} (hj : k ≤ j) (hjd : j < dstLen) :
    Heap.byte? (heapAt srcId dstId srcLen dstLen f g di i k base) dstId j = some (g j) := by
  have hjk : ¬ j < k := by omega
  simp [heapAt, Heap.byte?, Heap.lookup, dstAlloc, dstBytes, Alloc.inBounds, hne, hjk, hjd]

theorem heapAt_init_dst_lt (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : dstId ≠ srcId) (hk : k ≤ dstLen) {j : Nat} (hj : j < k) :
    Heap.initialized (heapAt srcId dstId srcLen dstLen f g di i k base) dstId j = true := by
  have hj' : j < dstLen := by omega
  simp [heapAt, Heap.initialized, Heap.lookup, dstAlloc, dstInit, Alloc.readable,
        Alloc.inBounds, hne, hj, hj']

theorem heapAt_init_dst_ge (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : dstId ≠ srcId) {j : Nat} (hj : k ≤ j) (hjd : j < dstLen) :
    Heap.initialized (heapAt srcId dstId srcLen dstLen f g di i k base) dstId j = di j := by
  have hjk : ¬ j < k := by omega
  simp [heapAt, Heap.initialized, Heap.lookup, dstAlloc, dstInit, Alloc.readable,
        Alloc.inBounds, hne, hjk, hjd]

/-! ## Descriptors, environments, and accesses -/

def srcDesc (id len : Nat) : SliceDesc := ⟨id, 0, len, .readOnly⟩
def dstDesc (id len : Nat) : SliceDesc := ⟨id, 0, len, .writable⟩

/-- The initial environment of the two-slice kernel: `src` at local 0 and `dst`
at local 1, both immutable. -/
def kernelEnv (src dst : SliceDesc) : Env :=
  [⟨0, .slice src, .const⟩, ⟨1, .slice dst, .const⟩]

/-- The loop environment: counter `i` at local 2 and write cursor `k` at local 3,
as mutable `usize` bindings, over the two descriptors. -/
def env (k i : Nat) (src dst : SliceDesc) : Env :=
  [⟨3, .scalar (.usize (UInt64.ofNat k)), .var⟩,
   ⟨2, .scalar (.usize (UInt64.ofNat i)), .var⟩,
   ⟨0, .slice src, .const⟩,
   ⟨1, .slice dst, .const⟩]

/-- The loop environment with the loaded byte `b` at local 4. -/
def envD (b : UInt8) (k i : Nat) (src dst : SliceDesc) : Env :=
  ⟨4, .scalar (.u8 b), .const⟩ :: env k i src dst

theorem read_src (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (i k : Nat) (base : AllocId → Option Alloc) (hi : i < srcLen) :
    Slice.read? (srcDesc srcId srcLen)
      (heapAt srcId dstId srcLen dstLen f g di i k base) i = .ok (f i) := by
  simp [Slice.read?, Slice.readFault?, Slice.boundsFault?, Slice.stop, srcDesc,
        heapAt, Heap.lookup, srcAlloc, hi, Nat.zero_add]

theorem write_dst (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (i k : Nat) (base : AllocId → Option Alloc)
    (hne : srcId ≠ dstId) (hk : k < dstLen) (b : UInt8) :
    Slice.write? (dstDesc dstId dstLen)
      (heapAt srcId dstId srcLen dstLen f g di i k base) k b
      = .ok ((heapAt srcId dstId srcLen dstLen f g di i k base).setByte dstId k b) := by
  simp [Slice.write?, Slice.writeFault?, Slice.boundsFault?, Slice.writable, Slice.stop,
        dstDesc, dstAlloc, heapAt, Heap.lookup, hk, Ne.symm hne, Nat.zero_add]

end Zjson.Theory.Source
