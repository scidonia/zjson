/-
Shared vocabulary for the encoder's remaining non-float source paths: the
allocation and copy interfaces the growth/cursor/string writers consume, the
byte-exact store sequence that models every multi-byte write, and the
buffer/cursor state predicates.

Nothing here is axiomatic.  `MallocWall` and `CopyWall` are named interfaces
for the two unmodelled externs (`malloc` and the SIMD `copyBytes`), each with a
realization at an M1 operation (`mallocWall_alloc`, `copyWall_storeBytes`), and
`OwnerContract`'s realization is `ownerContract_realizable`.  `GrowFrame` is a
second grow interface, not a restatement of `OwnerContract`: it carries the
foreign-cell ownership frame and the initialization of the retained prefix,
which `OwnerContract` omits and the buffer's growth postcondition needs, and it
is independently inhabited by `growFrame_growFresh`.  The remaining
declarations are definitions and their lemmas over
`Zjson.Theory.ZigSubset.MemoryModel`.

Source slices pinned by this module (whole file `python/src/zigolean_dumps.zig`,
sha256 `10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`):
`copyBytes` `:1061-1087`, `storeWord32` `:1098-1100`, `storeWord`
`:1102-1104`.  The `malloc`/`free` externs `:17-18`, `inline_cap` `:83`,
`scalar_room` `:222`, `string_reserve_limit` `:227`, `digitCount` `:238-240`,
`writeIntText` `:244-246`, and `max_u32` `:458` are checked as source anchors
in `Encoder.Checks` and by the modules that transcribe those definitions.

Byte addressing.  `Ptr.store? p m i v` writes the element starting at byte
`p.offset + i * p.width`, while the buffer's contents are byte-indexed.  Every
statement here that compares a stored byte with a byte offset therefore carries
the hypothesis that the pointer is a byte view, `p.width = 1` (the source's
`[*]u8`), and `BufferHeapWidth` states the same for a buffer's grown span.
Without it the byte-indexed conclusions are false at width two: the second
store lands at `p.offset + 2 * i` while the statement reads `p.offset + i`.

`CopyWall.obs` concludes per index rather than naming one cell for the whole
span, because a zero-length copy has no cell to name and `ensure` reaches it
with `b.len = 0`; at `n = 0` the conclusion is vacuous, and at `n > 0` it names
a cell for every copied byte.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.Obligations
import Zjson.Python.Dumps

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Core (AllocId)
open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of `copyBytes` (`python/src/zigolean_dumps.zig:1061-1087`,
sha256 `ca5693b54105c94d3a381c0f35194af1d6f4485621f7a6af0362cb81bb34d92a`).
The transcription is not proved as a compiler intrinsic; `CopyWall` names its
observable contract and `copyWall_storeBytes` realizes it at M1. -/
def copyBytesSourceText : String :=
  "inline fn copyBytes(dst: [*]u8, src: []const u8) void {\n" ++
  "    const V32 = @Vector(32, u8);\n" ++
  "    const V16 = @Vector(16, u8);\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i + 32 <= src.len) : (i += 32) {\n" ++
  "        const block: V32 = @bitCast(src[i..][0..32].*);\n" ++
  "        @as(*align(1) V32, @ptrCast(dst + i)).* = block;\n" ++
  "    }\n" ++
  "    if (i + 16 <= src.len) {\n" ++
  "        const block: V16 = @bitCast(src[i..][0..16].*);\n" ++
  "        @as(*align(1) V16, @ptrCast(dst + i)).* = block;\n" ++
  "        i += 16;\n" ++
  "    }\n" ++
  "    if (i + 8 <= src.len) {\n" ++
  "        @as(*align(1) u64, @ptrCast(dst + i)).* = @as(u64, @bitCast(src[i..][0..8].*));\n" ++
  "        i += 8;\n" ++
  "    }\n" ++
  "    if (i + 4 <= src.len) {\n" ++
  "        @as(*align(1) u32, @ptrCast(dst + i)).* = @as(u32, @bitCast(src[i..][0..4].*));\n" ++
  "        i += 4;\n" ++
  "    }\n" ++
  "    if (i + 2 <= src.len) {\n" ++
  "        @as(*align(1) u16, @ptrCast(dst + i)).* = @as(u16, @bitCast(src[i..][0..2].*));\n" ++
  "        i += 2;\n" ++
  "    }\n" ++
  "    if (i < src.len) dst[i] = src[i];\n" ++
  "}\n"

def copyBytesSha256 : String :=
  "ca5693b54105c94d3a381c0f35194af1d6f4485621f7a6af0362cb81bb34d92a"

/-- Exact text of `storeWord32` (`python/src/zigolean_dumps.zig:1098-1100`),
sha256 `e81d94b7…f3b2e`. -/
def storeWord32SourceText : String :=
  "inline fn storeWord32(p: [*]u8, word: u32) void {\n" ++
  "    @as(*align(1) u32, @ptrCast(p)).* = word;\n" ++
  "}\n"

def storeWord32Sha256 : String :=
  "e81d94b7be8fe5d0368fd6089db33043e9f8c29a83a2a880c69693f4610f3b2e"

/-- Exact text of `storeWord` (`python/src/zigolean_dumps.zig:1102-1104`),
sha256 `9cf03842…db23e`. -/
def storeWordSourceText : String :=
  "inline fn storeWord(p: [*]u8, word: u64) void {\n" ++
  "    @as(*align(1) u64, @ptrCast(p)).* = word;\n" ++
  "}\n"

def storeWordSha256 : String :=
  "9cf03842f9660187ba3499ec5004a74f581820a60328219a8c8606d2f52db23e"

/-! ## Allocation and copy interfaces -/

/-- The frame an allocation may break: only the new identity's cell and the
free-list horizon are new; every pre-existing allocation keeps its cell and its
generation.  `fresh` is load-bearing: it is what makes the growth
postcondition's different-identity disjunct provable. -/
structure AllocFrame (m m' : Mem) (p : Ptr) : Prop where
  fresh : m.cells p.prov.id = none
  others : ∀ j, j ≠ p.prov.id → m'.cells j = m.cells j
  nextId_ge : m.nextId ≤ m'.nextId
  gens_old : ∀ j, j ≠ p.prov.id → m'.gens j = m.gens j

/-- The identity discipline a grow callback must keep for the growth
postcondition: a grown span keeps its provenance or takes a different
allocation identity.  A realloc that kept the id while bumping the generation
satisfies neither branch, so this is stated rather than assumed.  The two
hypotheses are what the distinction turns on: an allocator may reuse a freed
identity, so only a grow of a *live* span has to change the identity
(`growIdentity_bump_violated` is the negative control). -/
def GrowIdentity (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem)) : Prop :=
  ∀ m0 old len newCap p m1 q, m0.WF → grow m0 old len newCap = some (p, m1) → old = some q →
    m0.cells q.prov.id ≠ none →
    p.prov = q.prov ∨ p.prov.id ≠ q.prov.id

/-- The unmodelled allocator (`extern fn malloc`): a live, writable byte span
of at least `n` bytes at offset zero, well-formed result, and only the new
identity changed. -/
structure MallocWall (op : Mem → Nat → Option (Ptr × Mem)) : Prop where
  live : ∀ m n p m', m.WF → op m n = some (p, m') →
    p.Live m' ∧ p.width = 1 ∧ p.offset = 0 ∧ p.isConst = false
  extent : ∀ m n p m' c, m.WF → op m n = some (p, m') →
    m'.cells p.prov.id = some c → c.gen = p.prov.gen → n ≤ c.extent
  wf : ∀ m n p m', m.WF → op m n = some (p, m') → m'.WF
  frame : ∀ m n p m', m.WF → op m n = some (p, m') → AllocFrame m m' p

/-- The unmodelled copy (`copyBytes`, a SIMD intrinsic over raw pointers): the
destination receives exactly the source function's bytes in order at the byte
offsets they are read back from, they are initialized, well-formedness is kept,
and only the destination span changes.  The source is function-valued because
the buffer's inline storage is not an M1 allocation. -/
structure CopyWall (op : Mem → (Nat → UInt8) → Nat → Ptr → Option Mem) : Prop where
  obs : ∀ m src n p m', m.WF → p.width = 1 → (∀ k, k < n → p.Writable m k) →
    op m src n p = some m' →
      ∀ k, k < n → ∃ c, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.bytes (p.offset + k) = src k ∧ c.init (p.offset + k) = true
  wf : ∀ m src n p m', m.WF → p.width = 1 → op m src n p = some m' → m'.WF
  frame : ∀ m src n p m', m.WF → p.width = 1 → op m src n p = some m' →
    Frame m m' p.prov.id p.offset n
  dest : ∀ m src n p m', m.WF → p.width = 1 → op m src n p = some m' →
    ∀ c, m.cells p.prov.id = some c → ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen

/-- The frame and initialization facts a grow callback must supply for the
buffer's invariants, beyond `OwnerContract`: a grow touches no other
allocation's ownership, and the retained prefix of the new span is initialized.
`OwnerContract.grow_prefix` states the copied bytes but neither of these, and
`BufferEnsurePost`'s `BufferWellFormed` conjunct needs both. -/
structure GrowFrame (grow : Mem → Option Ptr → Nat → Nat → Option (Ptr × Mem)) : Prop where
  ownership : ∀ m0 old len newCap p m1, m0.WF → grow m0 old len newCap = some (p, m1) →
    OwnershipPreserved m0 m1
  init_prefix : ∀ m0 old len newCap p m1 q c0 c1 k, m0.WF →
    grow m0 old len newCap = some (p, m1) → old = some q →
    m0.cells q.prov.id = some c0 → m1.cells p.prov.id = some c1 →
    c0.gen = q.prov.gen → c1.gen = p.prov.gen → k < len →
    c1.init (p.offset + k) = true

/-! ## Byte-exact stores -/

/-- Write a list of bytes forward from element `k`, one width-one store per
byte.  This is the model of every multi-byte store in the slice (a copy, the
eight-byte word stores, and the two-byte digit-pair store). -/
def storeBytesFrom (m : Mem) (p : Ptr) (k : Nat) : List UInt8 → Option Mem
  | [] => some m
  | b :: bs =>
      match p.store? m k b.toNat with
      | .ok m' => storeBytesFrom m' p (k + 1) bs
      | .error _ => none

/-- Write a byte list from element zero. -/
def storeBytes (m : Mem) (p : Ptr) (bs : List UInt8) : Option Mem :=
  storeBytesFrom m p 0 bs

/-! ### Cell facts for `storeBytesFrom` -/

private theorem storeBytesFrom_nil {m m' : Mem} {p : Ptr} {k : Nat}
    (h : storeBytesFrom m p k [] = some m') : m' = m := by
  have h' : some m = some m' := by simpa only [storeBytesFrom] using h
  exact (Option.some.inj h').symm

private theorem storeBytesFrom_cons {m m' : Mem} {p : Ptr} {k : Nat} {b : UInt8}
    {bs : List UInt8} (h : storeBytesFrom m p k (b :: bs) = some m') :
    ∃ m1, p.store? m k b.toNat = .ok m1 ∧ storeBytesFrom m1 p (k + 1) bs = some m' := by
  cases hst : p.store? m k b.toNat with
  | ok m1 =>
      simp only [storeBytesFrom, hst] at h
      exact ⟨m1, rfl, h⟩
  | error e =>
      simp only [storeBytesFrom, hst] at h
      cases h

private theorem storeBytesFrom_wf {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (hwf : m.WF) (h : storeBytesFrom m p k bs = some m') : m'.WF := by
  induction bs generalizing m k with
  | nil =>
      rw [storeBytesFrom_nil h]
      exact hwf
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      exact ih (Ptr.store_wf hwf hstep) hrest

private theorem storeBytesFrom_gens {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (h : storeBytesFrom m p k bs = some m') : m'.gens = m.gens := by
  induction bs generalizing m k with
  | nil => rw [storeBytesFrom_nil h]
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      obtain ⟨_, _, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      rw [ih hrest, hm1, Mem.setCell_gens]

private theorem storeBytesFrom_nextId {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (h : storeBytesFrom m p k bs = some m') : m'.nextId = m.nextId := by
  induction bs generalizing m k with
  | nil => rw [storeBytesFrom_nil h]
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      obtain ⟨_, _, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      rw [ih hrest, hm1, Mem.setCell_nextId]

private theorem storeBytesFrom_freeList {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (h : storeBytesFrom m p k bs = some m') : m'.freeList = m.freeList := by
  induction bs generalizing m k with
  | nil => rw [storeBytesFrom_nil h]
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      obtain ⟨_, _, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      rw [ih hrest, hm1, Mem.setCell_freeList]

private theorem cell_writeBytes_owner (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).owner = c.owner := rfl

private theorem cell_writeBytes_refs (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).refs = c.refs := rfl

private theorem cell_writeBytes_borrows (c : Cell) (base v n : Nat) :
    (c.writeBytes base v n).borrows = c.borrows := rfl

private theorem cell_writeBytes_bytes_out {c : Cell} {base v n : Nat} {j : Nat}
    (h : ¬ (j < base + n ∧ base ≤ j)) :
    (c.writeBytes base v n).bytes j = c.bytes j := by
  simp only [Cell.writeBytes]
  exact if_neg h

private theorem cell_writeBytes_init_out {c : Cell} {base v n : Nat} {j : Nat}
    (h : ¬ (j < base + n ∧ base ≤ j)) :
    (c.writeBytes base v n).init j = c.init j := by
  simp only [Cell.writeBytes]
  exact if_neg h

/-- A store sequence keeps the stored span's cell, its generation, and its
allocation shape. -/
private theorem storeBytesFrom_cell_shape {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (h : storeBytesFrom m p k bs = some m') {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    ∃ c', m'.cells p.prov.id = some c' ∧ c'.gen = c.gen ∧ c'.extent = c.extent ∧
      c'.owner = c.owner ∧ c'.refs = c.refs ∧ c'.borrows = c.borrows := by
  induction bs generalizing m k c with
  | nil =>
      rw [storeBytesFrom_nil h]
      exact ⟨c, hc, rfl, rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      obtain ⟨c0, hc0, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      have hceq : c0 = c := Option.some.inj (hc0.symm.trans hc)
      have hcell1 : m1.cells p.prov.id =
          some (c.writeBytes (p.offset + k * p.width) b.toNat p.width) := by
        rw [hm1, hceq]
        simp [Mem.setCell]
      obtain ⟨c', hc', hgen, hext, hown, hrefs, hbrs⟩ := ih hrest hcell1
      refine ⟨c', hc', ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgen, Cell.writeBytes_gen]
      · rw [hext, Cell.writeBytes_extent]
      · rw [hown, cell_writeBytes_owner]
      · rw [hrefs, cell_writeBytes_refs]
      · rw [hbrs, cell_writeBytes_borrows]

/-- A store sequence leaves every other allocation's cell alone. -/
private theorem storeBytesFrom_cells_other {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (h : storeBytesFrom m p k bs = some m') {id : AllocId}
    (hid : id ≠ p.prov.id) : m'.cells id = m.cells id := by
  induction bs generalizing m k with
  | nil => rw [storeBytesFrom_nil h]
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      rw [ih hrest]
      exact Ptr.store_cells_other hstep hid

/-- A store sequence keeps every live allocation live. -/
private theorem storeBytesFrom_live {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (h : storeBytesFrom m p k bs = some m') {q : Ptr} (hq : q.Live m) : q.Live m' := by
  obtain ⟨c, hc, hgen⟩ := hq
  by_cases hqi : q.prov.id = p.prov.id
  · have hcp : m.cells p.prov.id = some c := by rw [← hqi]; exact hc
    obtain ⟨c', hc', hgen', _, _, _, _⟩ := storeBytesFrom_cell_shape h hcp
    refine ⟨c', ?_, by rw [hgen', hgen]⟩
    rw [hqi]
    exact hc'
  · have hother : m'.cells q.prov.id = m.cells q.prov.id :=
      storeBytesFrom_cells_other h hqi
    exact ⟨c, by rw [hother]; exact hc, hgen⟩

/-- A store sequence preserves ownership, reference counts and borrow counts. -/
private theorem storeBytesFrom_ownership {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (h : storeBytesFrom m p k bs = some m') :
    OwnershipPreserved m m' := by
  intro id c c' hc hc'
  by_cases hid : id = p.prov.id
  · have hcp : m.cells p.prov.id = some c := by rw [← hid]; exact hc
    have hc'p : m'.cells p.prov.id = some c' := hid ▸ hc'
    obtain ⟨c'', hc'', _, _, hown, hrefs, hbrs⟩ := storeBytesFrom_cell_shape h hcp
    have hcc : c' = c'' := Option.some.inj (hc'p.symm.trans hc'')
    rw [hcc]
    exact ⟨hown, hrefs, hbrs⟩
  · have hother : m'.cells id = m.cells id := storeBytesFrom_cells_other h hid
    rw [hother] at hc'
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [hcc]
    exact ⟨rfl, rfl, rfl⟩

/-- A store sequence leaves an absolute byte index alone when none of its
stores lands there. -/
private theorem storeBytesFrom_untouched {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (hw1 : p.width = 1) (h : storeBytesFrom m p k bs = some m')
    {j : Nat} (hj : ∀ i, i < bs.length → p.offset + (k + i) ≠ j)
    {c c' : Cell}     (hc : m.cells p.prov.id = some c) (hc' : m'.cells p.prov.id = some c') :
    c'.bytes j = c.bytes j ∧ c'.init j = c.init j := by
  induction bs generalizing m k c c' with
  | nil =>
      rw [storeBytesFrom_nil h] at hc'
      have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
      rw [hcc]
      exact ⟨rfl, rfl⟩
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      obtain ⟨c0, hc0, _, _, _, hm1⟩ := Ptr.store?_ok_shape hstep
      have hceq : c0 = c := Option.some.inj (hc0.symm.trans hc)
      have hcell1 : m1.cells p.prov.id =
          some (c.writeBytes (p.offset + k * p.width) b.toNat p.width) := by
        rw [hm1, hceq]
        simp [Mem.setCell]
      have hout : ¬ (j < p.offset + k * p.width + p.width ∧
          p.offset + k * p.width ≤ j) := by
        rintro ⟨h1, h2⟩
        rw [hw1] at h1 h2
        have h0 := hj 0 (by simp)
        simp only [Nat.add_zero] at h0
        omega
      have hstepb : (c.writeBytes (p.offset + k * p.width) b.toNat p.width).bytes j
          = c.bytes j := cell_writeBytes_bytes_out hout
      have hstepi : (c.writeBytes (p.offset + k * p.width) b.toNat p.width).init j
          = c.init j := cell_writeBytes_init_out hout
      have hj' : ∀ i, i < bs.length → p.offset + (k + 1 + i) ≠ j := by
        intro i hi
        have h' := hj (i + 1) (by simpa using hi)
        have hidx : k + (i + 1) = k + 1 + i := by omega
        rwa [hidx] at h'
      obtain ⟨hb, hi'⟩ := ih hrest hj' hcell1 hc'
      exact ⟨hb.trans hstepb, hi'.trans hstepi⟩

/-- A store sequence makes its own bytes observable at the byte offsets it
writes, regardless of whether those offsets were writable beforehand. -/
private theorem storeBytesFrom_observed_at {m m' : Mem} {p : Ptr} {k : Nat}
    {bs : List UInt8} (hw1 : p.width = 1) (h : storeBytesFrom m p k bs = some m') :
    ∀ i, i < bs.length → ∃ c, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.bytes (p.offset + (k + i)) = bs.getD i 0 ∧
      c.init (p.offset + (k + i)) = true := by
  induction bs generalizing m k with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons b bs ih =>
      obtain ⟨m1, hstep, hrest⟩ := storeBytesFrom_cons h
      obtain ⟨c, hc, _, hgen, _, hm1⟩ := Ptr.store?_ok_shape hstep
      have hcell1 : m1.cells p.prov.id =
          some (c.writeBytes (p.offset + k * p.width) b.toNat p.width) := by
        rw [hm1]
        simp [Mem.setCell]
      have hbase : p.offset + k * p.width = p.offset + k := by rw [hw1, Nat.mul_one]
      intro i hi
      cases i with
      | zero =>
          obtain ⟨c', hc', hgen', _, _, _, _⟩ := storeBytesFrom_cell_shape hrest hcell1
          refine ⟨c', hc', by rw [hgen', Cell.writeBytes_gen, hgen], ?_, ?_⟩
          · have hj : ∀ i', i' < bs.length → p.offset + (k + 1 + i') ≠ p.offset + k := by
              intro i' _
              omega
            obtain ⟨hb, _⟩ := storeBytesFrom_untouched hw1 hrest hj hcell1 hc'
            rw [Nat.add_zero, hb, ← hbase,
              Cell.writeBytes_bytes_self (n := p.width) (by omega) c (p.offset + k * p.width) b.toNat,
              UInt8.ofNat_toNat]
            simp
          · have hj : ∀ i', i' < bs.length → p.offset + (k + 1 + i') ≠ p.offset + k := by
              intro i' _
              omega
            obtain ⟨_, hi'⟩ := storeBytesFrom_untouched hw1 hrest hj hcell1 hc'
            rw [Nat.add_zero, hi', ← hbase,
              Cell.writeBytes_init_self (n := p.width) (by omega) c (p.offset + k * p.width) b.toNat]
      | succ i' =>
          have hi' : i' < bs.length := by simpa using hi
          have hidx : k + (i' + 1) = k + 1 + i' := by omega
          obtain ⟨c', hc', hgen', hbytes, hinit⟩ := ih hrest i' hi'
          refine ⟨c', hc', hgen', ?_, ?_⟩
          · rw [hidx]
            simpa using hbytes
          · rw [hidx]
            exact hinit

/-- A store sequence from offset zero observes exactly its byte list. -/
theorem storeBytesFrom_observed {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    (hw1 : p.width = 1) (hw : ∀ i, i < bs.length → p.Writable m (k + i))
    (h : storeBytesFrom m p k bs = some m') :
    ∀ i, i < bs.length →
      ∃ c, m'.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
        c.bytes (p.offset + (k + i)) = bs.getD i 0 ∧
        c.init (p.offset + (k + i)) = true :=
  storeBytesFrom_observed_at hw1 h

/-- The retained-bytes function `growFresh` copies: the old span's byte if it
is live, zero otherwise. -/
def retainedBytes (m : Mem) (old : Option Ptr) (k : Nat) : UInt8 :=
  match old with
  | none => 0
  | some q => (match m.cells q.prov.id with
      | some c => c.bytes (q.offset + k) | none => 0)

/-- A byte list of a `List.range` is indexed by its own index. -/
private theorem getD_map_range {n : Nat} {src : Nat → UInt8} {k : Nat} (hk : k < n) :
    ((List.range n).map src).getD k 0 = src k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk)]
  simp only [List.getElem_map, List.getElem_range]
  rfl

/-- The allocator wall is inhabited by the M1 allocator: a fresh allocation is
a live byte span of the requested extent whose frame changes only the new
identity. -/
private theorem allocFrame_alloc (m : Mem) (hwf : m.WF) (n : Nat) :
    AllocFrame m (m.alloc n .zig).2 (m.alloc n .zig).1 where
  fresh := by
    cases hfl : m.freeList with
    | nil => simpa [Mem.alloc, hfl] using hwf.nextId_free
    | cons fid rest =>
        have hid : (m.alloc n .zig).1.prov.id = fid := by simp [Mem.alloc, hfl]
        rw [hid]
        exact hwf.freeList_dead fid (by simp [hfl])
  others := by
    intro j hj
    cases hfl : m.freeList with
    | nil =>
        have hpid : (m.alloc n .zig).1.prov.id = m.nextId := by simp [Mem.alloc, hfl]
        have hid : j ≠ m.nextId := fun he => hj (he.trans hpid.symm)
        simp [Mem.alloc, hfl, hid]
    | cons fid rest =>
        have hpid : (m.alloc n .zig).1.prov.id = fid := by simp [Mem.alloc, hfl]
        have hid : j ≠ fid := fun he => hj (he.trans hpid.symm)
        simp [Mem.alloc, hfl, hid]
  nextId_ge := by
    cases hfl : m.freeList with
    | nil => simp [Mem.alloc, hfl]
    | cons fid rest => simp [Mem.alloc, hfl]
  gens_old := by
    intro j hj
    cases hfl : m.freeList with
    | nil =>
        have hpid : (m.alloc n .zig).1.prov.id = m.nextId := by simp [Mem.alloc, hfl]
        have hid : j ≠ m.nextId := fun he => hj (he.trans hpid.symm)
        simp [Mem.alloc, hfl, hid]
    | cons fid rest =>
        have hpid : (m.alloc n .zig).1.prov.id = fid := by simp [Mem.alloc, hfl]
        have hid : j ≠ fid := fun he => hj (he.trans hpid.symm)
        simp [Mem.alloc, hfl, hid]

private theorem allocFrame_ownership (m : Mem) (hwf : m.WF) (extent : Nat) :
    OwnershipPreserved m (m.alloc extent .zig).2 := by
  intro id c c' hc hc'
  by_cases hid : id = (m.alloc extent .zig).1.prov.id
  · rw [hid] at hc
    rw [(allocFrame_alloc m hwf extent).fresh] at hc
    cases hc
  · rw [(allocFrame_alloc m hwf extent).others id hid] at hc'
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [hcc]
    exact ⟨rfl, rfl, rfl⟩

theorem mallocWall_alloc :
    MallocWall (fun m n => let r := m.alloc n .zig; some (r.1, r.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n p m' hwf h
    obtain ⟨hp, hm⟩ := Prod.mk.inj (Option.some.inj h)
    subst hp
    subst hm
    exact ⟨Mem.alloc_live m n .zig, Mem.alloc_ptr_width m n .zig,
      Mem.alloc_ptr_offset m n .zig, Mem.alloc_ptr_not_const m n .zig⟩
  · intro m n p m' c hwf h hc hgen
    obtain ⟨hp, hm⟩ := Prod.mk.inj (Option.some.inj h)
    subst hp
    subst hm
    obtain ⟨c0, hc0, _, hext0⟩ := Mem.alloc_cell m n .zig
    have hcc : c = c0 := Option.some.inj (hc.symm.trans hc0)
    rw [hcc, hext0]
    exact Nat.le_refl n
  · intro m n p m' hwf h
    obtain ⟨hp, hm⟩ := Prod.mk.inj (Option.some.inj h)
    subst hp
    subst hm
    exact Mem.alloc_wf hwf n .zig
  · intro m n p m' hwf h
    obtain ⟨hp, hm⟩ := Prod.mk.inj (Option.some.inj h)
    subst hp
    subst hm
    exact allocFrame_alloc m hwf n

/-- The copy wall is inhabited by the byte-wise store sequence. -/
theorem copyWall_storeBytes :
    CopyWall (fun m src n p => storeBytes m p ((List.range n).map src)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m src n p m' hwf hw1 hw h k hk
    have hk' : k < ((List.range n).map src).length := by simpa using hk
    obtain ⟨c, hc, hgen, hbytes, hinit⟩ :=
      storeBytesFrom_observed_at (p := p) (k := 0) hw1 h k hk'
    refine ⟨c, hc, hgen, ?_, by simpa using hinit⟩
    rw [Nat.zero_add] at hbytes
    rw [hbytes, getD_map_range (src := src) hk]
  · intro m src n p m' hwf hw1 h
    exact storeBytesFrom_wf hwf h
  · intro m src n p m' hwf hw1 h
    refine ⟨?_, storeBytesFrom_gens h, storeBytesFrom_nextId h, storeBytesFrom_freeList h,
      ?_, ?_, ?_⟩
    · intro j hj
      exact storeBytesFrom_cells_other h hj
    · intro c c' hc hc'
      obtain ⟨c'', hc'', hgen, hext, hown, hrefs, hbrs⟩ := storeBytesFrom_cell_shape h hc
      have hcc : c' = c'' := Option.some.inj (hc'.symm.trans hc'')
      rw [hcc]
      exact ⟨hgen, hext, hown, hrefs, hbrs⟩
    · intro c c' j hc hc' hout
      have hj : ∀ i, i < ((List.range n).map src).length → p.offset + (0 + i) ≠ j := by
        intro i hi heq
        apply hout
        have hi' : i < n := by simpa using hi
        refine ⟨?_, ?_⟩ <;> omega
      exact (storeBytesFrom_untouched hw1 h hj hc hc').1
    · intro c c' j hc hc' hout
      have hj : ∀ i, i < ((List.range n).map src).length → p.offset + (0 + i) ≠ j := by
        intro i hi heq
        apply hout
        have hi' : i < n := by simpa using hi
        refine ⟨?_, ?_⟩ <;> omega
      exact (storeBytesFrom_untouched hw1 h hj hc hc').2
  · intro m src n p m' hwf hw1 h c hc
    obtain ⟨c', hc', hgen, _, _, _, _⟩ := storeBytesFrom_cell_shape h hc
    exact ⟨c', hc', hgen⟩

/-- An owner grow that always allocates a fresh span of the requested capacity
and copies the retained prefix into it.  It ignores the old span's ownership
and does not free it; the consumers below see only `OwnerContract` and
`GrowIdentity`. -/
def growFresh (m : Mem) (old : Option Ptr) (len newCap : Nat) : Option (Ptr × Mem) :=
  let r := m.alloc newCap .zig
  match storeBytes r.2 r.1 ((List.range len).map (retainedBytes m old)) with
  | none => none
  | some m' => some (r.1, m')

private theorem growFresh_shape {m0 : Mem} {old : Option Ptr} {len newCap : Nat}
    {p : Ptr} {m1 : Mem} (h : growFresh m0 old len newCap = some (p, m1)) :
    ∃ m', storeBytes (m0.alloc newCap .zig).2 (m0.alloc newCap .zig).1
          ((List.range len).map (retainedBytes m0 old)) = some m' ∧
      p = (m0.alloc newCap .zig).1 ∧ m' = m1 := by
  unfold growFresh at h
  dsimp only at h
  cases hst : storeBytes (m0.alloc newCap .zig).2 (m0.alloc newCap .zig).1
      ((List.range len).map (retainedBytes m0 old)) with
  | none =>
      simp only [hst] at h
      cases h
  | some m' =>
      simp only [hst] at h
      have hp : ((m0.alloc newCap .zig).1, m') = (p, m1) := Option.some.inj h
      exact ⟨m', rfl, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2⟩

theorem growFresh_identity : GrowIdentity growFresh := by
  intro m0 old len newCap p m1 q hwf h hq hlive
  subst hq
  obtain ⟨m', _, hp, hm1⟩ := growFresh_shape (m0 := m0) (old := some q) h
  subst hp
  subst hm1
  have hid_lt : q.prov.id < m0.nextId := hwf.live_lt q.prov.id hlive
  have hid_free : q.prov.id ∉ m0.freeList := by
    intro hmem
    exact hlive (hwf.freeList_dead q.prov.id hmem)
  right
  cases hfl : m0.freeList with
  | nil =>
      have hid : (m0.alloc newCap .zig).1.prov.id = m0.nextId := by
        simp [Mem.alloc, hfl]
      rw [hid]
      exact Nat.ne_of_gt hid_lt
  | cons fid rest =>
      have hid : (m0.alloc newCap .zig).1.prov.id = fid := by
        simp [Mem.alloc, hfl]
      rw [hid]
      intro heq
      apply hid_free
      rw [← heq]
      simp [hfl]

/-- The negative control for `GrowIdentity`: a grow that keeps the identity of
a live span while bumping its generation is not an admissible grow, so the
growth postcondition's disjunction cannot be discharged without the
discipline. -/
def growBump (m : Mem) (old : Option Ptr) (_len _newCap : Nat) : Option (Ptr × Mem) :=
  match old with
  | none => none
  | some q => some ({ q with prov := { q.prov with gen := q.prov.gen + 1 } }, m)

theorem growIdentity_bump_violated : ¬ GrowIdentity growBump := by
  intro h
  let m0 : Mem := (Mem.empty.alloc 4 .zig).2
  let q : Ptr := (Mem.empty.alloc 4 .zig).1
  have hwf : m0.WF := Mem.alloc_wf Mem.empty_WF 4 .zig
  have hlive : m0.cells q.prov.id ≠ none := by
    obtain ⟨c, hc, _⟩ := Mem.alloc_live Mem.empty 4 .zig
    rw [hc]
    simp
  have hsome : growBump m0 (some q) 0 4 =
      some ({ q with prov := { q.prov with gen := q.prov.gen + 1 } }, m0) := rfl
  have hres := h m0 (some q) 0 4 _ m0 q hwf hsome rfl hlive
  rcases hres with hprov | hid
  · have hgen := congrArg Prov.gen hprov
    have hg : q.prov.gen + 1 = q.prov.gen := hgen
    omega
  · exact hid rfl

private theorem growFresh_bytes {m0 : Mem} {q : Ptr} {len newCap : Nat} {p : Ptr}
    {m1 : Mem} (h : growFresh m0 (some q) len newCap = some (p, m1))
    {k : Nat} (hk : k < len) {c0 : Cell} (hc0 : m0.cells q.prov.id = some c0)
    {c1 : Cell} (hc1 : m1.cells p.prov.id = some c1) :
    c1.bytes (p.offset + k) = c0.bytes (q.offset + k) ∧
      c1.init (p.offset + k) = true := by
  obtain ⟨m', hstore, hp, hm1⟩ := growFresh_shape (m0 := m0) (old := some q) h
  subst hp
  subst hm1
  simp only [storeBytes] at hstore
  have hstore' : storeBytesFrom ((m0.alloc newCap .zig).2) ((m0.alloc newCap .zig).1) 0
      ((List.range len).map (retainedBytes m0 (some q))) = some m' := hstore
  have hw1 : (m0.alloc newCap .zig).1.width = 1 := Mem.alloc_ptr_width m0 newCap .zig
  have hk' : k < ((List.range len).map (retainedBytes m0 (some q))).length := by
    simpa using hk
  obtain ⟨c, hc, hgen, hbytes, hinit⟩ :=
    storeBytesFrom_observed_at (m := (m0.alloc newCap .zig).2)
      (p := (m0.alloc newCap .zig).1) (k := 0) hw1 hstore' k hk'
  have hget : ((List.range len).map (retainedBytes m0 (some q))).getD k 0
      = c0.bytes (q.offset + k) := by
    rw [getD_map_range (src := retainedBytes m0 (some q)) hk]
    simp [retainedBytes, hc0]
  have hcc : c1 = c := by
    have hsome : some c1 = some c := by rw [← hc1, ← hc]
    exact Option.some.inj hsome
  simp only [Nat.zero_add] at hbytes hinit
  rw [hcc]
  exact ⟨hbytes.trans hget, hinit⟩

private theorem growFresh_ownership {m0 : Mem} {old : Option Ptr} {len newCap : Nat}
    {p : Ptr} {m1 : Mem} (hwf : m0.WF) (h : growFresh m0 old len newCap = some (p, m1)) :
    OwnershipPreserved m0 m1 := by
  obtain ⟨m', hstore, hp, hm1⟩ := growFresh_shape h
  subst hp
  subst hm1
  simp only [storeBytes] at hstore
  have hstores := storeBytesFrom_ownership (p := (m0.alloc newCap .zig).1)
    (k := 0) hstore
  intro id c c' hc hc'
  by_cases hid : id = (m0.alloc newCap .zig).1.prov.id
  · rw [hid] at hc
    rw [(allocFrame_alloc m0 hwf newCap).fresh] at hc
    cases hc
  · have hc2 : (m0.alloc newCap .zig).2.cells id = some c := by
      rw [(allocFrame_alloc m0 hwf newCap).others id hid]
      exact hc
    exact hstores id c c' hc2 hc'

/-- The owner grow's frame is inhabited by the fresh-allocation grow, so it is
not a restatement of `OwnerContract`: the same `growFresh` also meets that
interface. -/
theorem growFrame_growFresh : GrowFrame growFresh where
  ownership := by
    intro m0 old len newCap p m1 hwf h
    exact growFresh_ownership hwf h
  init_prefix := by
    intro m0 old len newCap p m1 q c0 c1 k hwf h hq hc0 hc1 hgen0 hgen1 hk
    subst hq
    exact (growFresh_bytes h hk hc0 hc1).2

/-- The committed owner-vtable obligation is realized by a fresh allocation
for `grow` and M1 free for `release`, so the owner growth path is not bare
hypothesis. -/
theorem ownerContract_realizable :
    OwnerContract growFresh (fun m p => (m.free? p).toOption) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m0 old len newCap p m1 hwf h
    obtain ⟨m', hstore, hp, hm1⟩ := growFresh_shape h
    subst hp
    subst hm1
    simp only [storeBytes] at hstore
    refine ⟨?_, Mem.alloc_ptr_width m0 newCap .zig, Mem.alloc_ptr_offset m0 newCap .zig,
      Mem.alloc_ptr_not_const m0 newCap .zig⟩
    exact storeBytesFrom_live hstore (Mem.alloc_live m0 newCap .zig)
  · intro m0 old len newCap p m1 c hwf h hc
    obtain ⟨m', hstore, hp, hm1⟩ := growFresh_shape h
    subst hp
    subst hm1
    simp only [storeBytes] at hstore
    obtain ⟨c0, hc0, hgen0, hext0⟩ := Mem.alloc_cell m0 newCap .zig
    obtain ⟨c', hc', hgen', hext', _, _, _⟩ := storeBytesFrom_cell_shape hstore hc0
    have hcc : c = c' := Option.some.inj (hc.symm.trans hc')
    refine ⟨by rw [hcc, hgen', hgen0], ?_⟩
    rw [hcc, hext', hext0]
    exact Nat.le_refl newCap
  · intro m0 old len newCap p m1 q c0 c1 k hwf h hq hc0 hc1 hgen0 hgen1 hk
    subst hq
    exact (growFresh_bytes h hk hc0 hc1).1
  · intro m0 p m1 hwf h
    have hok : m0.free? p = .ok m1 := by
      cases hf : m0.free? p with
      | ok m' =>
          rw [hf] at h
          simp only [Except.toOption] at h
          have hm : m' = m1 := Option.some.inj h
          rw [← hm]
      | error e =>
          rw [hf] at h
          simp [Except.toOption] at h
    refine ⟨Mem.free_wf hwf hok, ?_⟩
    intro j c hj hc
    rw [Mem.free_other hok hj]
    exact hc

/-! ## Observed ranges -/

/-- The `len` bytes at `p.offset + off` are `bs` and are initialized. -/
def ObservedFrom (m : Mem) (p : Ptr) (off len : Nat) (bs : List UInt8) : Prop :=
  len ≤ bs.length ∧
    ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      ∀ k, k < len → c.bytes (p.offset + off + k) = bs.getD k 0 ∧
        c.init (p.offset + off + k) = true

/-- The zero-length boundary of `ObservedFrom`: the per-byte clause is vacuous,
so the predicate holds exactly when the span's cell is live.  A zero-length
observation names no cell on its own, which is why `observedFrom_of_points`
takes a positive length. -/
theorem observedFrom_zero_iff {m : Mem} {p : Ptr} {off : Nat} {bs : List UInt8} :
    ObservedFrom m p off 0 bs ↔ ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen := by
  constructor
  · rintro ⟨_, c, hc, hgen, _⟩
    exact ⟨c, hc, hgen⟩
  · rintro ⟨c, hc, hgen⟩
    exact ⟨Nat.zero_le _, c, hc, hgen, by intro k hk; exact absurd hk (Nat.not_lt_zero k)⟩

/-- The zero-length boundary of `ObservedPrefix`: an empty write still names a
live cell, which is why `observedPrefix_of_storeBytes` takes a nonempty list. -/
theorem observedPrefix_zero_iff {m : Mem} {p : Ptr} {bs : List UInt8} :
    ObservedPrefix m p 0 bs ↔ ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen := by
  constructor
  · rintro ⟨_, c, hc, hgen, _⟩
    exact ⟨c, hc, hgen⟩
  · rintro ⟨c, hc, hgen⟩
    exact ⟨Nat.zero_le _, c, hc, hgen, by intro k hk; exact absurd hk (Nat.not_lt_zero k)⟩

theorem observedFrom_of_points {m : Mem} {p : Ptr} {off len : Nat} {bs : List UInt8}
    (hlen : len = bs.length) (hpos : 0 < len)
    (h : ∀ k, k < len → ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.bytes (p.offset + off + k) = bs.getD k 0 ∧ c.init (p.offset + off + k) = true) :
    ObservedFrom m p off len bs := by
  refine ⟨by omega, ?_⟩
  obtain ⟨c, hc, hgen, hbytes, hinit⟩ := h 0 hpos
  refine ⟨c, hc, hgen, ?_⟩
  intro k hk
  obtain ⟨c', hc', _, hbytes', hinit'⟩ := h k hk
  have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
  rw [hcc] at hbytes' hinit'
  exact ⟨hbytes', hinit'⟩

theorem storeBytesFrom_append {m : Mem} {p : Ptr} {k : Nat} {a b : List UInt8} {m1 : Mem}
    (h1 : storeBytesFrom m p k a = some m1) :
    storeBytesFrom m p k (a ++ b) = storeBytesFrom m1 p (k + a.length) b := by
  induction a generalizing m k with
  | nil =>
      have hm : m1 = m := storeBytesFrom_nil h1
      subst hm
      rfl
  | cons x xs ih =>
      obtain ⟨m0, hstep, hrest⟩ := storeBytesFrom_cons h1
      rw [List.cons_append]
      simp only [storeBytesFrom, hstep]
      rw [ih hrest]
      congr 1
      simp only [List.length_cons]
      omega

theorem storeBytesFrom_frame {m m' : Mem} {p : Ptr} {k : Nat} {bs : List UInt8}
    {off len : Nat} {pre : List UInt8}
    (hw1 : p.width = 1) (h : storeBytesFrom m p k bs = some m')
    (hout : ∀ i, i < bs.length → k + i < off ∨ off + len ≤ k + i)
    (hobs : ObservedFrom m p off len pre) :
    ObservedFrom m' p off len pre := by
  obtain ⟨hlen, c, hc, hgen, hpt⟩ := hobs
  obtain ⟨c', hc', hgen', _, _, _, _⟩ := storeBytesFrom_cell_shape h hc
  refine ⟨hlen, c', hc', by rw [hgen', hgen], ?_⟩
  intro j hj
  have hsep : ∀ i, i < bs.length → p.offset + (k + i) ≠ p.offset + off + j := by
    intro i hi heq
    have hs := hout i hi
    omega
  obtain ⟨hb, hi'⟩ := storeBytesFrom_untouched hw1 h hsep hc hc'
  obtain ⟨hb0, hi0⟩ := hpt j hj
  exact ⟨hb.trans hb0, hi'.trans hi0⟩

theorem observedPrefix_of_storeBytes {m m' : Mem} {p : Ptr} {bs : List UInt8}
    (hw1 : p.width = 1) (hne : 0 < bs.length)
    (hw : ∀ i, i < bs.length → p.Writable m i) (h : storeBytes m p bs = some m') :
    ObservedPrefix m' p bs.length bs := by
  obtain ⟨c, hc, hgen, hbytes, hinit⟩ :=
    storeBytesFrom_observed_at (p := p) (k := 0) hw1 h 0 hne
  refine ⟨Nat.le_refl _, c, hc, hgen, ?_⟩
  intro k hk
  obtain ⟨c', hc', _, hbytes', hinit'⟩ :=
    storeBytesFrom_observed_at (p := p) (k := 0) hw1 h k hk
  have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
  rw [hcc] at hbytes' hinit'
  exact ⟨by simpa using hbytes', by simpa using hinit'⟩

/-! ## Buffer byte vocabulary -/

/-- The byte at logical buffer offset `k`: the inline array when the buffer has
not grown, otherwise the live heap span's byte (zero for a dead or stale
span). -/
def BufferByte (m : Mem) (b : BufferState) (k : Nat) : UInt8 :=
  match b.heap with
  | none => b.storage k
  | some p =>
      match m.cells p.prov.id with
      | some c => if c.gen = p.prov.gen then c.bytes (p.offset + k) else 0
      | none => 0

/-- The byte at logical offset `k` is initialized.  Inline storage carries no
initialization bits in `BufferState`, so the inline case is `True`. -/
def BufferInit (m : Mem) (b : BufferState) (k : Nat) : Prop :=
  match b.heap with
  | none => True
  | some p => ∃ c, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      c.init (p.offset + k) = true

/-- The byte list `bs` is what the buffer holds: its length is recorded and
every one of its bytes is `bs`'s and initialized. -/
def BufferBytes (m : Mem) (b : BufferState) (bs : List UInt8) : Prop :=
  b.len = bs.length ∧
    ∀ k, k < b.len → BufferByte m b k = bs.getD k 0 ∧ BufferInit m b k

/-- A buffer's grown span is a byte view: its pointer has width one, so logical
byte offset `k` is stored at `p.offset + k`.  `BufferWellFormed` does not state
this, so the byte-indexed writers take it as a hypothesis; the `malloc` and
owner-grow walls supply it for every span they return. -/
def BufferHeapWidth (b : BufferState) : Prop := ∀ p, b.heap = some p → p.width = 1
/-- The buffer's heap span, when present, is a byte view a writer may store
through: width one (so element `k` is byte `offset + k`) and not const. -/
def BufferHeapWritable (b : BufferState) : Prop :=
  ∀ p, b.heap = some p → p.width = 1 ∧ p.isConst = false

/-- `BufferHeapWritable` supplies the byte-view hypothesis of the write
helpers. -/
theorem bufferHeapWidth_of_writable {b : BufferState} (h : BufferHeapWritable b) :
    BufferHeapWidth b :=
  fun p hp => (h p hp).1

/-! ## Growth postcondition and cursor vocabulary -/

/-- The committed growth postcondition plus the written-prefix persistence and
ownership clauses the cursor needs: `BufferEnsurePost` is a conjunct, so this
strengthens rather than weakens it.  The full form also carries the result
memory's well-formedness `m'.WF`, which the writers' store paths need. -/
def BufferEnsurePostFull (m : Mem) (b : BufferState) (extra : Nat)
    (m' : Mem) (b' : BufferState) : Prop :=
  BufferEnsurePost m b extra m' b' ∧
    (∀ k, k < b.len → BufferByte m' b' k = BufferByte m b k) ∧
    (∀ k, k < b.len → BufferInit m' b' k) ∧
    OwnershipPreserved m m' ∧
    BufferHeapWidth b' ∧
    m'.WF

theorem bufferEnsurePostFull_to_ensurePost {m m' : Mem} {b b' : BufferState} {extra : Nat}
    (h : BufferEnsurePostFull m b extra m' b') : BufferEnsurePost m b extra m' b' :=
  h.1

/-- Every admitted growth keeps the committed postcondition and the written
prefix. -/
def BufferEnsureFullTarget
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) : Prop :=
  ∀ m b extra m' b', m.WF → BufferWellFormed m b → BufferHeapWidth b →
    b.len + extra < 2 ^ 64 →
    ensure m b extra = some (m', b') → BufferEnsurePostFull m b extra m' b'

/-- The cursor's abstract state: the buffer plus the bytes written past its
recorded length and not yet synced. -/
structure CursorState where
  buf : BufferState
  pending : Nat

def CursorState.used (c : CursorState) : Nat := c.buf.len + c.pending

def CursorState.room (c : CursorState) : Nat := c.buf.cap - c.used

structure CursorWellFormed (m : Mem) (c : CursorState) : Prop where
  buffer : BufferWellFormed m c.buf
  fits : c.used ≤ c.buf.cap

def CursorBytes (m : Mem) (c : CursorState) (bs : List UInt8) : Prop :=
  bs.length = c.used ∧
    ∀ k, k < c.used → BufferByte m c.buf k = bs.getD k 0 ∧ BufferInit m c.buf k

/-! ## Single- and multi-byte writes -/

/-- A well-formed buffer's written prefix is initialized, inline or on the
heap. -/
theorem bufferInit_of_wellFormed {m : Mem} {b : BufferState}
    (hb : BufferWellFormed m b) : ∀ k, k < b.len → BufferInit m b k := by
  intro k hk
  cases hh : b.heap with
  | none => simp [BufferInit, hh]
  | some p =>
      obtain ⟨c, hc, hgen⟩ := hb.heapLive p hh
      simp only [BufferInit, hh]
      exact ⟨c, hc, hgen, hb.heapPrefixInitialized p c hh hc hgen k hk⟩

/-- Write one byte at logical buffer offset `k`, through the heap span when the
buffer has grown and into the inline array otherwise.  On the heap branch the
inline `storage` is left untouched, which is why `setByte_spec` states the
storage equality only for the inline case. -/
def setByte (m : Mem) (b : BufferState) (k : Nat) (x : UInt8) : Option (Mem × BufferState) :=
  match b.heap with
  | none => some (m, { b with storage := fun j => if j = k then x else b.storage j })
  | some p =>
      match p.store? m k x.toNat with
      | .ok m' => some (m', b)
      | .error _ => none

theorem setByte_spec {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b) (hk : k < b.cap)
    (h : setByte m b k x = some (m', b')) :
    m'.WF ∧ b'.len = b.len ∧ b'.cap = b.cap ∧ b'.heap = b.heap ∧
      b'.owner = b.owner ∧
      (b.heap = none → ∀ j, b'.storage j = if j = k then x else b.storage j) ∧
      BufferWellFormed m' b' ∧ BufferByte m' b' k = x ∧ BufferInit m' b' k ∧
      (∀ j, j < b.cap → j ≠ k → BufferByte m' b' j = BufferByte m b j) ∧
      (∀ j, j < b.cap → j ≠ k → (BufferInit m' b' j ↔ BufferInit m b j)) ∧
      (b.heap = none → m' = m) := by
  cases hh : b.heap with
  | none =>
      simp only [setByte, hh] at h
      obtain ⟨hm, hb'⟩ := Prod.mk.inj (Option.some.inj h)
      subst hm
      subst hb'
      refine ⟨hwf, rfl, rfl, rfl, rfl, ?_,
        ⟨hb.lenLeCap, hb.inlineCap, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ j
        rfl
      · intro p hp
        simp only [hh] at hp
        cases hp
      · intro p hp
        simp only [hh] at hp
        cases hp
      · intro p c hp hc hgen
        simp only [hh] at hp
        cases hp
      · intro p c hp hc hgen j hj
        simp only [hh] at hp
        cases hp
      · simp [BufferByte, hh]
      · simp [BufferInit, hh]
      · intro j _ hjk
        simp [BufferByte, hh, hjk]
      · intro j _ _
        simp [BufferInit, hh]
      · intro _
        rfl
  | some p =>
      have hw1 : p.width = 1 := hbw p hh
      cases hst : p.store? m k x.toNat with
      | error e =>
          simp only [setByte, hh, hst] at h
          cases h
      | ok m1 =>
          simp only [setByte, hh, hst] at h
          obtain ⟨hm, hb'⟩ := Prod.mk.inj (Option.some.inj h)
          rw [← hm, ← hb']
          obtain ⟨c, hc, hconst, hgen, hle, hm1⟩ := Ptr.store?_ok_shape hst
          have hbase : p.offset + k * p.width = p.offset + k := by rw [hw1, Nat.mul_one]
          have hcell : m1.cells p.prov.id =
              some (c.writeBytes (p.offset + k * p.width) x.toNat p.width) := by
            rw [hm1]
            simp [Mem.setCell]
          have hwf1 : m1.WF := Ptr.store_wf hwf hst
          have hbwf : BufferWellFormed m1 b := by
            refine ⟨hb.lenLeCap, hb.inlineCap, ?_, ?_, ?_, ?_⟩
            · intro p' hp'
              rw [hh] at hp'
              have hpe : p' = p := (Option.some.inj hp').symm
              rw [hpe]
              exact ⟨_, hcell, by rw [Cell.writeBytes_gen]; exact hgen⟩
            · intro p' hp'
              rw [hh] at hp'
              have hpe : p' = p := (Option.some.inj hp').symm
              rw [hpe]
              exact hb.heapOffset p hh
            · intro p' c' hp' hc' hgen'
              rw [hh] at hp'
              have hpe : p' = p := (Option.some.inj hp').symm
              rw [hpe] at hc'
              have hcc : c' = c.writeBytes (p.offset + k * p.width) x.toNat p.width :=
                Option.some.inj (hc'.symm.trans hcell)
              rw [hcc, Cell.writeBytes_extent]
              exact hb.heapExtent p c hh hc hgen
            · intro p' c' hp' hc' hgen' j hj
              rw [hh] at hp'
              have hpe : p' = p := (Option.some.inj hp').symm
              rw [hpe]
              rw [hpe] at hc'
              have hcc : c' = c.writeBytes (p.offset + k * p.width) x.toNat p.width :=
                Option.some.inj (hc'.symm.trans hcell)
              rw [hcc]
              by_cases hjk : j = k
              · rw [hjk, ← hbase]
                exact Cell.writeBytes_init_self (n := p.width) (by omega) c _ _
              · have hout : ¬ (p.offset + j < p.offset + k * p.width + p.width ∧
                    p.offset + k * p.width ≤ p.offset + j) := by
                  rintro ⟨h1, h2⟩
                  rw [hw1] at h1 h2
                  omega
                rw [cell_writeBytes_init_out hout]
                exact hb.heapPrefixInitialized p c hh hc hgen j hj
          have hbyte : BufferByte m1 b k = x := by
            have hl : BufferByte m1 b k =
                (c.writeBytes (p.offset + k * p.width) x.toNat p.width).bytes (p.offset + k) := by
              simp [BufferByte, hh, hcell, Cell.writeBytes_gen, hgen]
            rw [hl, ← hbase,
              Cell.writeBytes_bytes_self (n := p.width) (by omega) c (p.offset + k * p.width) x.toNat,
              UInt8.ofNat_toNat]
          have hinit : BufferInit m1 b k := by
            have hex : ∃ c', m1.cells p.prov.id = some c' ∧ c'.gen = p.prov.gen ∧
                c'.init (p.offset + k) = true := by
              refine ⟨c.writeBytes (p.offset + k * p.width) x.toNat p.width, hcell,
                by rw [Cell.writeBytes_gen]; exact hgen, ?_⟩
              rw [← hbase]
              exact Cell.writeBytes_init_self (n := p.width) (by omega) c _ _
            simpa [BufferInit, hh] using hex
          have hframe : ∀ j, j < b.cap → j ≠ k →
              BufferByte m1 b j = BufferByte m b j := by
            intro j hj hjk
            have hr : BufferByte m b j = c.bytes (p.offset + j) := by
              simp [BufferByte, hh, hc, hgen]
            have hl : BufferByte m1 b j =
                (c.writeBytes (p.offset + k * p.width) x.toNat p.width).bytes (p.offset + j) := by
              simp [BufferByte, hh, hcell, Cell.writeBytes_gen, hgen]
            rw [hl, hr]
            have hout : ¬ (p.offset + j < p.offset + k * p.width + p.width ∧
                p.offset + k * p.width ≤ p.offset + j) := by
              rintro ⟨h1, h2⟩
              rw [hw1] at h1 h2
              omega
            exact cell_writeBytes_bytes_out hout
          have hifr : ∀ j, j < b.cap → j ≠ k → (BufferInit m1 b j ↔ BufferInit m b j) := by
            intro j hj hjk
            have hout : ¬ (p.offset + j < p.offset + k * p.width + p.width ∧
                p.offset + k * p.width ≤ p.offset + j) := by
              rintro ⟨h1, h2⟩
              rw [hw1] at h1 h2
              omega
            have hout' : (c.writeBytes (p.offset + k * p.width) x.toNat p.width).init
                (p.offset + j) = c.init (p.offset + j) := cell_writeBytes_init_out hout
            constructor
            · intro hj1
              simp only [BufferInit, hh] at hj1 ⊢
              obtain ⟨c2, hc2, hgen2, hinit2⟩ := hj1
              have hce : c2 = c.writeBytes (p.offset + k * p.width) x.toNat p.width :=
                Option.some.inj (hc2.symm.trans hcell)
              exact ⟨c, hc, hgen, by simpa [hce, hout'] using hinit2⟩
            · intro hj0
              simp only [BufferInit, hh] at hj0 ⊢
              obtain ⟨c2, hc2, hgen2, hinit2⟩ := hj0
              have hce : c2 = c := Option.some.inj (hc2.symm.trans hc)
              exact ⟨_, hcell, by rw [Cell.writeBytes_gen]; exact hgen,
                by simpa [hce, hout'] using hinit2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact hwf1
          · rfl
          · rfl
          · first | rfl | exact hh
          · rfl
          · intro hnone
            first | (rw [hh] at hnone; cases hnone) | (cases hnone)
          · exact hbwf
          · exact hbyte
          · exact hinit
          · exact hframe
          · exact hifr
          · intro hnone
            first | (rw [hh] at hnone; cases hnone) | (cases hnone)

def setBytesFrom (m : Mem) (b : BufferState) (k : Nat) :
    List UInt8 → Option (Mem × BufferState)
  | [] => some (m, b)
  | x :: xs =>
      match setByte m b k x with
      | none => none
      | some (m', b') => setBytesFrom m' b' (k + 1) xs

def setBytes (m : Mem) (b : BufferState) (k : Nat) (bs : List UInt8) :
    Option (Mem × BufferState) := setBytesFrom m b k bs

theorem setBytes_spec {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWidth b)
    (hk : ∀ i, i < bs.length → k + i < b.cap)
    (h : setBytes m b k bs = some (m', b')) :
    m'.WF ∧ b'.len = b.len ∧ b'.cap = b.cap ∧ b'.heap = b.heap ∧
      BufferWellFormed m' b' ∧
      (∀ i, i < bs.length → BufferByte m' b' (k + i) = bs.getD i 0 ∧
        BufferInit m' b' (k + i)) ∧
      (∀ j, j < b.cap → (∀ i, i < bs.length → j ≠ k + i) →
        BufferByte m' b' j = BufferByte m b j) ∧
      (∀ j, j < b.cap → (∀ i, i < bs.length → j ≠ k + i) →
        (BufferInit m' b' j ↔ BufferInit m b j)) ∧
      (b.heap = none → m' = m) := by
  induction bs generalizing m b k with
  | nil =>
      simp only [setBytes, setBytesFrom] at h
      obtain ⟨hm, hb'⟩ := Prod.mk.inj (Option.some.inj h)
      subst hm
      subst hb'
      exact ⟨hwf, rfl, rfl, rfl, hb, (fun i hi => absurd hi (by simp)),
        (fun j _ _ => rfl), (fun j _ _ => Iff.rfl), (fun _ => rfl)⟩
  | cons x xs ih =>
      simp only [setBytes, setBytesFrom] at h
      cases hst : setByte m b k x with
      | none =>
          rw [hst] at h
          cases h
      | some mb =>
          obtain ⟨m1, b1⟩ := mb
          rw [hst] at h
          obtain ⟨h1wf, h1len, h1cap, h1heap, h1own, h1stor, h1bwf, h1byte,
            h1init, h1frame, h1ifr, h1meq⟩ :=
            setByte_spec (m' := m1) (b' := b1) hwf hb hbw (hk 0 (by simp)) hst
          simp only [Nat.add_zero] at h1byte h1init
          have hbw1 : BufferHeapWidth b1 := by
            intro p hp
            rw [h1heap] at hp
            exact hbw p hp
          have hk1 : ∀ i, i < xs.length → (k + 1) + i < b1.cap := by
            intro i hi
            have hc := hk (i + 1) (by simpa using hi)
            have hidx : k + (i + 1) = k + 1 + i := by omega
            rw [h1cap]
            rwa [hidx] at hc
          obtain ⟨h2wf, h2len, h2cap, h2heap, h2bwf, h2bytes, h2frame, h2ifr, h2meq⟩ :=
            ih h1wf h1bwf hbw1 hk1 h
          refine ⟨h2wf, ?_, ?_, ?_, h2bwf, ?_, ?_, ?_, ?_⟩
          · rw [h2len, h1len]
          · rw [h2cap, h1cap]
          · rw [h2heap, h1heap]
          · intro i hi
            cases i with
            | zero =>
                have hroom : k < b1.cap := by
                  rw [h1cap]
                  exact hk 0 (by simp)
                have hne : ∀ i', i' < xs.length → k ≠ (k + 1) + i' := by
                  intro i' _
                  omega
                have hkeep := h2frame k hroom hne
                refine ⟨?_, ?_⟩
                · show BufferByte m' b' k = (x :: xs).getD 0 0
                  rw [hkeep, h1byte]
                  simp
                · exact (h2ifr k hroom hne).mpr h1init
            | succ i' =>
                have hi' : i' < xs.length := by simpa using hi
                obtain ⟨hbts, hint⟩ := h2bytes i' hi'
                have hidx : k + (i' + 1) = k + 1 + i' := by omega
                refine ⟨?_, ?_⟩
                · rw [hidx, hbts]
                  simp
                · rw [hidx]
                  exact hint
          · intro j hj hne
            have hroom : j < b1.cap := by rw [h1cap]; exact hj
            have hne' : ∀ i', i' < xs.length → j ≠ (k + 1) + i' := by
              intro i' hi'
              have h' := hne (i' + 1) (by simpa using hi')
              have hidx : k + (i' + 1) = k + 1 + i' := by omega
              rwa [hidx] at h'
            have hjk : j ≠ k := hne 0 (by simp)
            rw [h2frame j hroom hne', h1frame j hj hjk]
          · intro j hj hne
            have hroom : j < b1.cap := by rw [h1cap]; exact hj
            have hne' : ∀ i', i' < xs.length → j ≠ (k + 1) + i' := by
              intro i' hi'
              have h' := hne (i' + 1) (by simpa using hi')
              have hidx : k + (i' + 1) = k + 1 + i' := by omega
              rwa [hidx] at h'
            have hjk : j ≠ k := hne 0 (by simp)
            exact (h2ifr j hroom hne').trans (h1ifr j hj hjk)
          · intro hnone
            rw [h2meq (by rw [h1heap]; exact hnone), h1meq hnone]

#print axioms mallocWall_alloc
#print axioms bufferHeapWidth_of_writable
#print axioms copyWall_storeBytes
#print axioms growFresh_identity
#print axioms growIdentity_bump_violated
#print axioms ownerContract_realizable
#print axioms growFrame_growFresh
#print axioms observedFrom_zero_iff
#print axioms observedPrefix_zero_iff
#print axioms observedFrom_of_points
#print axioms storeBytesFrom_append
#print axioms storeBytesFrom_observed
#print axioms storeBytesFrom_frame
#print axioms observedPrefix_of_storeBytes
#print axioms bufferEnsurePostFull_to_ensurePost
#print axioms bufferInit_of_wellFormed
#print axioms setByte_spec
#print axioms setBytes_spec

end Zjson.Theory.ZigSubset.Encoder
