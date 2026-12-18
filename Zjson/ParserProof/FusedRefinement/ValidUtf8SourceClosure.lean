/-
Source-level closure of the shipped `validUtf8` slice
(`python/src/zigolean_fused_ext.zig:1463-1485`) over its full u64 input domain
`n < 2^64`.

The source parameter `n` is a `u64`; the pinned `usize` type is `.int false 64`
(`Ty.usize = Ty.u64`), so on `n < 2^64` the source cast `@intCast(n)` to
`usize` is the identity.  The source body:
* returns `shortUtf8(doc, n)` in place when `n <= 64`;
* otherwise computes `before = 3`, `after = 64`, `len = @intCast(n)` and
  `total = before + len + after` in 64-bit `usize` arithmetic.  For `n < 2^64`
  the additions leave the 64-bit range exactly when `2^64 <= 3 + n + 64`,
  i.e. `n + 67 >= 2^64` (covering both the intermediate and the final
  addition); in ReleaseFast this is undefined behavior, modeled as the
  absorbing `.overflow m` outcome with memory unchanged and no allocation,
  staging, defer registration, free, or check;
* when `total` does not overflow, selects a 512-byte stack buffer when
  `total <= stack.len` and otherwise allocates `total` bytes with `malloc`,
  returning `error.NoMemory` before the defer is registered on allocation
  failure;
* registers `defer if (heap) |p| free(p);`, writes the three-byte zero prefix
  with `@memset`, the `n`-byte document into the body with `@memcpy`, zeroes
  the 64-byte suffix with `@memset`, takes `win = raw + 3`, returns `false`
  when the external `leanllvm_json_utf8(win, n, 0)` is nonzero, and otherwise
  returns `sink.utf8TailComplete(win, n)`.

The exact slice is pinned below and checked against the working file.  The model records the complete staged raw buffer, the stack-buffer shape, the
heap cell update from the two memsets and the memcpy, the `AllocOp`/`rawFree`
M1 allocation boundary, and the explicit `Utf8CheckOp` extern oracle over the
shifted window view `win + k = raw (3 + k)` of the complete staged raw buffer.
`Utf8CheckOp` carries a `read_bounded` field encoding the oracle's bounded read
domain `-3 ≤ k < n + 64`, so every oracle result depends only on the window
bytes in that domain; the staged-body coupling identifies the tail call
`sink.utf8TailComplete(win, n)` on the staged window with the closed
`utf8TailCompleteModel pbytes n`.  The characteristic theorems cover the short
path, the explicit total-overflow/UB outcome, exact stack staging, the
stack/heap window equality and canonical-window check equality on the read
domain `-3 ≤ k < n + 64`, the stack outcome, heap allocation failure before
the defer, successful heap staging and release, and the exhaustive five-branch
control classification over the full u64 domain.  The witnesses exercise both
short results, both stack boundaries, both heap allocation outcomes (failure
and success), both overflow
boundaries, the max-total non-overflow boundary, a nonconstant offset oracle
over the negative prefix, body and suffix offsets, the no-memory path, the
defer release with an untouched pre-existing cell, a nonzero check result and
an incomplete trailing lead byte.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.ShortUtf8
import Zjson.Theory.ZigSubset.SourceClosure.Utf8Tail
import Zjson.Theory.ZigSubset.SourceClosure.BuiltinMemoryClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8FailSigClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8CleanupClosure
import Zjson.Theory.ZigSubset.SourceClosure.ExternDecls
import Zjson.MemoryBridge.LocalAlloc
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.MemoryBridge

/-! ## Exact source pin -/

/-- Exact text of `python/src/zigolean_fused_ext.zig:1463-1485`, sha256
`42244cab17422f7f2967552197eaaeef1b8309be1c372ec93fa961bca32cd3c6`. -/
def validUtf8SourceText : String :=
  "fn validUtf8(doc: [*]const u8, n: u64) Fail!bool {\n" ++
  "    if (n <= 64) return shortUtf8(doc, n);\n" ++
  "    const before: usize = 3;\n" ++
  "    const after: usize = 64;\n" ++
  "    const len: usize = @intCast(n);\n" ++
  "    const total = before + len + after;\n" ++
  "    var stack: [512]u8 = undefined;\n" ++
  "    var raw: [*]u8 = undefined;\n" ++
  "    var heap: ?*anyopaque = null;\n" ++
  "    if (total <= stack.len) {\n" ++
  "        raw = &stack;\n" ++
  "    } else {\n" ++
  "        heap = malloc(total) orelse return error.NoMemory;\n" ++
  "        raw = @ptrCast(heap.?);\n" ++
  "    }\n" ++
  "    defer if (heap) |p| free(p);\n" ++
  "    @memset(raw[0..before], 0);\n" ++
  "    @memset(raw[before + len .. total], 0);\n" ++
  "    @memcpy(raw[before .. before + len], doc[0..len]);\n" ++
  "    const win = raw + before;\n" ++
  "    if (leanllvm_json_utf8(win, n, 0) != 0) return false;\n" ++
  "    return sink.utf8TailComplete(win, n);\n" ++
  "}\n"

def validUtf8Sha256 : String :=
  "42244cab17422f7f2967552197eaaeef1b8309be1c372ec93fa961bca32cd3c6"

theorem validUtf8_source_pin :
    validUtf8Sha256 =
        "42244cab17422f7f2967552197eaaeef1b8309be1c372ec93fa961bca32cd3c6" ∧
      validUtf8Sha256.length = 64 := by
  exact ⟨rfl, by decide⟩

#eval do
  let path := "python/src/zigolean_fused_ext.zig"
  let src ← IO.FS.readFile path
  if validUtf8SourceText.length == 0 ||
      (src.splitOn validUtf8SourceText).length ≤ 1 then
    throw (IO.userError s!"validUtf8 source pin missing in {path}")
  let before := (src.splitOn validUtf8SourceText).headD ""
  let nlBefore := (before.toList.filter (fun c => c = '\n')).length
  let nlIn := (validUtf8SourceText.toList.filter (fun c => c = '\n')).length
  if nlBefore + 1 ≠ 1463 || 1463 + nlIn - 1 ≠ 1485 then
    throw (IO.userError
      s!"validUtf8 source pin line mismatch: got {nlBefore + 1}-{1463 + nlIn - 1}, expected 1463-1485")
  IO.println
    s!"validUtf8 source pin: {path}:1463-1485 occurs verbatim (sha256 {validUtf8Sha256})"

/-! ## Staged buffer and heap model -/

def validUtf8PadBefore : Nat := 3

def validUtf8PadAfter : Nat := 64

def validUtf8Total (n : Nat) : Nat :=
  validUtf8PadBefore + n + validUtf8PadAfter

/-- The largest `n < 2^64` whose mathematical total `3 + n + 64` still fits in
the 64-bit `usize` range: `validUtf8Total (2^64 - 68) = 2^64 - 1`. -/
theorem validUtf8Total_max_no_overflow :
    validUtf8Total (2 ^ 64 - 68) = 2 ^ 64 - 1 := by
  decide

/-- The first `n < 2^64` whose mathematical total reaches `2^64`, exactly the
overflow boundary `2^64 <= 3 + n + 64` (also `n + 67 >= 2^64`). -/
theorem validUtf8Total_overflow_boundary :
    validUtf8Total (2 ^ 64 - 67) = 2 ^ 64 := by
  decide

/-- The staged raw byte at index `k`: the three-byte zero prefix, the document
body at `3 ≤ k < 3 + n`, and the 64-byte zero suffix. -/
def validUtf8StagedByte (pbytes : Nat → UInt8) (n k : Nat) : UInt8 :=
  if k < validUtf8PadBefore then 0
  else if k < validUtf8PadBefore + n then pbytes (k - validUtf8PadBefore)
  else 0

/-- The complete staged raw buffer passed to the UTF-8 check oracle; the source
`win = raw + 3` view sees the same bytes shifted by three. -/
def validUtf8StagedRaw (pbytes : Nat → UInt8) (n : Nat) : Nat → UInt8 :=
  fun k => validUtf8StagedByte pbytes n k

/-- The shifted window view of a raw buffer: integer offset `k` denotes byte
`raw (3 + k)`.  Negative offsets `-3..-1` are the three-byte prefix, `0..n-1`
is the document body and `n..n+63` is the 64-byte suffix. -/
def validUtf8WindowView (raw : Nat → UInt8) (k : Int) : UInt8 :=
  if 0 ≤ 3 + k then raw (Int.toNat (3 + k)) else 0

/-- The canonical staged window view: the exact staged byte at raw index
`3 + k` inside the staged total, and zero outside the readable window. -/
def validUtf8CanonicalWindow (pbytes : Nat → UInt8) (n : Nat) (k : Int) :
    UInt8 :=
  if 0 ≤ 3 + k ∧ Int.toNat (3 + k) < validUtf8Total n then
    validUtf8StagedByte pbytes n (Int.toNat (3 + k))
  else 0

/-- A stack-local byte buffer with extent, bytes and initialization map. -/
structure Utf8BufferModel where
  extent : Nat
  bytes : Nat → UInt8
  init : Nat → Bool

/-- `@memset(raw[start..stop], v)` on a buffer model. -/
def validUtf8BufferMemset (b : Utf8BufferModel) (start stop : Nat)
    (v : UInt8) : Utf8BufferModel :=
  { extent := b.extent
    bytes := fun k => if start ≤ k ∧ k < stop then v else b.bytes k
    init := fun k => if start ≤ k ∧ k < stop then true else b.init k }

/-- `@memcpy(raw[dstStart..dstStart+len], src[srcStart..srcStart+len])` on a
buffer model. -/
def validUtf8BufferMemcpy (b : Utf8BufferModel) (src : Nat → UInt8)
    (dstStart srcStart len : Nat) : Utf8BufferModel :=
  { extent := b.extent
    bytes := fun k =>
      if dstStart ≤ k ∧ k < dstStart + len then
        src (srcStart + (k - dstStart))
      else b.bytes k
    init := fun k =>
      if dstStart ≤ k ∧ k < dstStart + len then true else b.init k }

/-- `var stack: [512]u8 = undefined;`: extent 512 with uninitialized contents. -/
def validUtf8StackInitial : Utf8BufferModel :=
  { extent := 512
    bytes := fun _ => 0
    init := fun _ => false }

/-- The 512-byte stack buffer after applying the three source staging
statements in order: `@memset(raw[0..before], 0)`,
`@memset(raw[before + len .. total], 0)`, then
`@memcpy(raw[before .. before + len], doc[0..len])`. -/
def validUtf8StackBuf (pbytes : Nat → UInt8) (n : Nat) : Utf8BufferModel :=
  let afterPrefix :=
    validUtf8BufferMemset validUtf8StackInitial 0 validUtf8PadBefore 0
  let afterSuffix :=
    validUtf8BufferMemset afterPrefix (validUtf8PadBefore + n)
      (validUtf8Total n) 0
  validUtf8BufferMemcpy afterSuffix pbytes validUtf8PadBefore 0 n

/-- The staged stack buffer bytes passed to the check oracle. -/
def validUtf8StackRaw (pbytes : Nat → UInt8) (n : Nat) : Nat → UInt8 :=
  fun k => (validUtf8StackBuf pbytes n).bytes k

/-- The explicit `leanllvm_json_utf8(win, n, 0)` extern oracle, applied to the
shifted window view (`win + k = raw (3 + k)`) and `n`; result `≠ 0` means
source `return false`.  The `read_bounded` field records that the oracle
observes only the source read domain `-3 ≤ k < n + 64`: agreement of two
window views on that domain forces equal check results. -/
structure Utf8CheckOp where
  check : (Int → UInt8) → Nat → Nat
  read_bounded : ∀ (f g : Int → UInt8) (n : Nat),
    (∀ k : Int, -3 ≤ k ∧ k < ((n + 64 : Nat) : Int) → f k = g k) →
    check f n = check g n

/-- `@memset` on an allocated M1 cell's byte range. -/
def validUtf8CellMemset (c : Cell) (start stop : Nat) (v : UInt8) : Cell :=
  { c with
    bytes := fun k => if start ≤ k ∧ k < stop then v else c.bytes k
    init := fun k => if start ≤ k ∧ k < stop then true else c.init k }

/-- `@memcpy` from a document byte function into an allocated M1 cell. -/
def validUtf8CellMemcpy (c : Cell) (src : Nat → UInt8)
    (dstStart srcStart len : Nat) : Cell :=
  { c with
    bytes := fun k =>
      if dstStart ≤ k ∧ k < dstStart + len then
        src (srcStart + (k - dstStart))
      else c.bytes k
    init := fun k =>
      if dstStart ≤ k ∧ k < dstStart + len then true else c.init k }

/-- The M1 heap cell after the two `@memset` ranges and the `@memcpy` body, in
source order. -/
def validUtf8StagedCell (pbytes : Nat → UInt8) (n : Nat) (c : Cell) : Cell :=
  let afterPrefix := validUtf8CellMemset c 0 validUtf8PadBefore 0
  let afterSuffix :=
    validUtf8CellMemset afterPrefix (validUtf8PadBefore + n)
      (validUtf8Total n) 0
  validUtf8CellMemcpy afterSuffix pbytes validUtf8PadBefore 0 n

/-- Update the allocated cell at `p` with the staged bytes and initialization;
when no cell is present the memory is unchanged. -/
def validUtf8StageHeap (p : Ptr) (pbytes : Nat → UInt8) (n : Nat)
    (m : Mem) : Mem :=
  match m.cells p.prov.id with
  | some c => m.setCell p.prov.id (validUtf8StagedCell pbytes n c)
  | none => m

/-- The staged heap cell bytes passed to the check oracle after `stageHeap`. -/
def validUtf8HeapRaw (p : Ptr) (pbytes : Nat → UInt8) (n : Nat)
    (m1 : Mem) : Nat → UInt8 :=
  fun k =>
    if k < validUtf8Total n then
      match (validUtf8StageHeap p pbytes n m1).cells p.prov.id with
      | some c => c.bytes k
      | none => validUtf8StagedByte pbytes n k
    else 0

inductive ValidUtf8Outcome where
  | ok (result : Bool) (m : Mem) (freeCalls : Nat)
  | noMemory (m : Mem)
  /-- `.overflow m` means the source `total` calculation left the pinned
  64-bit `usize` range (ReleaseFast undefined behavior), with memory unchanged
  and no allocation, staging, defer, free, or check.  It is not a member of the
  source `Fail` error union and is not `error.NoMemory`. -/
  | overflow (m : Mem)

/-- The complete source branch model of `validUtf8` over the full u64 domain:
the short path, the total-overflow/UB outcome, the stack-buffer path over the
staged stack buffer bytes, the heap allocation-failure path before the defer,
and the successful heap path over the staged heap cell bytes with the
conditional `free(p)` defer.  The branches follow source order, with the
overflow check placed after the short return and before allocation/staging. -/
def validUtf8Source (A : AllocOp) (E : Utf8CheckOp) (pbytes : Nat → UInt8)
    (n : Nat) (m : Mem) : ValidUtf8Outcome :=
  if n ≤ 64 then
    .ok (shortUtf8Model pbytes n) m 0
  else if 2 ^ 64 ≤ validUtf8Total n then
    .overflow m
  else if validUtf8Total n ≤ 512 then
    .ok (if E.check
            (validUtf8WindowView (validUtf8StackRaw pbytes n)) n ≠ 0 then false
         else utf8TailCompleteModel pbytes n) m 0
  else
    match A.alloc m (validUtf8Total n) with
    | none => .noMemory m
    | some (p, m1) =>
        .ok (if E.check
                (validUtf8WindowView (validUtf8HeapRaw p pbytes n m1)) n ≠ 0
             then false
             else utf8TailCompleteModel pbytes n)
          (rawFree (validUtf8StageHeap p pbytes n m1) p) 1

/-! ## Staged byte and cell lemmas -/

theorem validUtf8StagedByte_prefix (pbytes : Nat → UInt8) (n : Nat) {k : Nat}
    (hk : k < validUtf8PadBefore) :
    validUtf8StagedByte pbytes n k = 0 := by
  simp [validUtf8StagedByte, hk]

theorem validUtf8StagedByte_body (pbytes : Nat → UInt8) (n : Nat) {k : Nat}
    (hk1 : validUtf8PadBefore ≤ k) (hk2 : k < validUtf8PadBefore + n) :
    validUtf8StagedByte pbytes n k = pbytes (k - validUtf8PadBefore) := by
  have hnot : ¬ k < validUtf8PadBefore := Nat.not_lt.mpr hk1
  simp [validUtf8StagedByte, hnot, hk2]

theorem validUtf8StagedByte_suffix (pbytes : Nat → UInt8) (n : Nat) {k : Nat}
    (hk1 : validUtf8PadBefore + n ≤ k) :
    validUtf8StagedByte pbytes n k = 0 := by
  have hle : validUtf8PadBefore ≤ k :=
    Nat.le_trans (Nat.le_add_right validUtf8PadBefore n) hk1
  have hnot1 : ¬ k < validUtf8PadBefore := Nat.not_lt.mpr hle
  have hnot2 : ¬ k < validUtf8PadBefore + n := Nat.not_lt.mpr hk1
  simp [validUtf8StagedByte, hnot1, hnot2]

theorem validUtf8StagedCell_gen (pbytes : Nat → UInt8) (n : Nat) (c : Cell) :
    (validUtf8StagedCell pbytes n c).gen = c.gen := rfl

theorem validUtf8StagedCell_extent (pbytes : Nat → UInt8) (n : Nat)
    (c : Cell) :
    (validUtf8StagedCell pbytes n c).extent = c.extent := rfl

theorem validUtf8StagedCell_owner (pbytes : Nat → UInt8) (n : Nat) (c : Cell) :
    (validUtf8StagedCell pbytes n c).owner = c.owner := rfl

theorem validUtf8StagedCell_refs (pbytes : Nat → UInt8) (n : Nat) (c : Cell) :
    (validUtf8StagedCell pbytes n c).refs = c.refs := rfl

theorem validUtf8StagedCell_borrows (pbytes : Nat → UInt8) (n : Nat)
    (c : Cell) :
    (validUtf8StagedCell pbytes n c).borrows = c.borrows := rfl

theorem validUtf8StagedByte_beyond (pbytes : Nat → UInt8) (n : Nat)
    {k : Nat} (hk : validUtf8Total n ≤ k) :
    validUtf8StagedByte pbytes n k = 0 := by
  have hle : validUtf8PadBefore + n ≤ validUtf8Total n := by
    unfold validUtf8Total; omega
  exact validUtf8StagedByte_suffix pbytes n (Nat.le_trans hle hk)

/-- The stack buffer after the three source staging statements in order has
the exact prefix, body and suffix bytes and initialization. -/
theorem validUtf8StackBuf_prefix (pbytes : Nat → UInt8) (n : Nat) {k : Nat}
    (hk : k < validUtf8PadBefore) :
    (validUtf8StackBuf pbytes n).bytes k = 0 ∧
      (validUtf8StackBuf pbytes n).init k = true := by
  have hnot_le : ¬ validUtf8PadBefore ≤ k := Nat.not_le_of_lt hk
  have hlt_body : k < validUtf8PadBefore + n :=
    Nat.lt_of_lt_of_le hk (Nat.le_add_right validUtf8PadBefore n)
  have hnot_suffix : ¬ (validUtf8PadBefore + n ≤ k ∧
      k < validUtf8Total n) := fun h => Nat.not_le_of_lt hlt_body h.1
  have hnot_copy : ¬ (validUtf8PadBefore ≤ k ∧
      k < validUtf8PadBefore + n) := fun h => hnot_le h.1
  simp [validUtf8StackBuf, validUtf8BufferMemset, validUtf8BufferMemcpy,
    validUtf8StackInitial, validUtf8Total, hk, hnot_le, hlt_body,
    hnot_suffix, hnot_copy]

theorem validUtf8StackBuf_body (pbytes : Nat → UInt8) (n : Nat) {k : Nat}
    (hk1 : validUtf8PadBefore ≤ k) (hk2 : k < validUtf8PadBefore + n) :
    (validUtf8StackBuf pbytes n).bytes k =
        pbytes (k - validUtf8PadBefore) ∧
      (validUtf8StackBuf pbytes n).init k = true := by
  have hnot_prefix : ¬ k < validUtf8PadBefore := Nat.not_lt.mpr hk1
  have hle : validUtf8PadBefore + n ≤ validUtf8Total n := by
    unfold validUtf8Total; omega
  have htotal : k < validUtf8Total n := Nat.lt_of_lt_of_le hk2 hle
  have hnot_suffix : ¬ (validUtf8PadBefore + n ≤ k ∧
      k < validUtf8PadBefore + n + validUtf8PadAfter) :=
    fun h => Nat.not_le_of_lt hk2 h.1
  have htotal' : k < validUtf8PadBefore + n + validUtf8PadAfter := htotal
  simp [validUtf8StackBuf, validUtf8BufferMemset, validUtf8BufferMemcpy,
    validUtf8StackInitial, hnot_prefix, hk1, hk2, hnot_suffix, htotal']

theorem validUtf8StackBuf_suffix (pbytes : Nat → UInt8) (n : Nat) {k : Nat}
    (hk1 : validUtf8PadBefore + n ≤ k) (hk2 : k < validUtf8Total n) :
    (validUtf8StackBuf pbytes n).bytes k = 0 ∧
      (validUtf8StackBuf pbytes n).init k = true := by
  have hleA : validUtf8PadBefore ≤ k :=
    Nat.le_trans (Nat.le_add_right validUtf8PadBefore n) hk1
  have hnot_prefix : ¬ k < validUtf8PadBefore := Nat.not_lt.mpr hleA
  have hnot_body : ¬ k < validUtf8PadBefore + n := Nat.not_lt.mpr hk1
  have hnot_copy : ¬ (validUtf8PadBefore ≤ k ∧
      k < validUtf8PadBefore + n) := fun h => hnot_body h.2
  have hk2' : k < validUtf8PadBefore + n + validUtf8PadAfter := hk2
  simp [validUtf8StackBuf, validUtf8BufferMemset, validUtf8BufferMemcpy,
    validUtf8StackInitial, hnot_prefix, hk1, hk2, hk2', hnot_copy]

theorem validUtf8StackBuf_bytes_lt (pbytes : Nat → UInt8) (n : Nat)
    {k : Nat} (hk : k < validUtf8Total n) :
    (validUtf8StackBuf pbytes n).bytes k =
      validUtf8StagedByte pbytes n k := by
  by_cases h1 : k < validUtf8PadBefore
  · rw [(validUtf8StackBuf_prefix pbytes n h1).1,
      validUtf8StagedByte_prefix pbytes n h1]
  · have hleA : validUtf8PadBefore ≤ k := Nat.le_of_not_lt h1
    by_cases h2 : k < validUtf8PadBefore + n
    · rw [(validUtf8StackBuf_body pbytes n hleA h2).1,
        validUtf8StagedByte_body pbytes n hleA h2]
    · have hleB : validUtf8PadBefore + n ≤ k := Nat.le_of_not_lt h2
      rw [(validUtf8StackBuf_suffix pbytes n hleB hk).1,
        validUtf8StagedByte_suffix pbytes n hleB]

theorem validUtf8StackBuf_init_lt (pbytes : Nat → UInt8) (n : Nat)
    {k : Nat} (hk : k < validUtf8Total n) :
    (validUtf8StackBuf pbytes n).init k = true := by
  by_cases h1 : k < validUtf8PadBefore
  · exact (validUtf8StackBuf_prefix pbytes n h1).2
  · have hleA : validUtf8PadBefore ≤ k := Nat.le_of_not_lt h1
    by_cases h2 : k < validUtf8PadBefore + n
    · exact (validUtf8StackBuf_body pbytes n hleA h2).2
    · have hleB : validUtf8PadBefore + n ≤ k := Nat.le_of_not_lt h2
      exact (validUtf8StackBuf_suffix pbytes n hleB hk).2

theorem validUtf8StackBuf_bytes_init_ge (pbytes : Nat → UInt8) (n : Nat)
    {k : Nat} (hk : validUtf8Total n ≤ k) :
    (validUtf8StackBuf pbytes n).bytes k = 0 ∧
      (validUtf8StackBuf pbytes n).init k = false := by
  have hleA : validUtf8PadBefore ≤ validUtf8Total n := by
    unfold validUtf8Total; omega
  have hleB : validUtf8PadBefore + n ≤ validUtf8Total n := by
    unfold validUtf8Total; omega
  have hnot_prefix : ¬ k < validUtf8PadBefore :=
    Nat.not_lt.mpr (Nat.le_trans hleA hk)
  have hnot_body : ¬ k < validUtf8PadBefore + n :=
    Nat.not_lt.mpr (Nat.le_trans hleB hk)
  have hnot_suffix : ¬ (validUtf8PadBefore + n ≤ k ∧
      k < validUtf8Total n) :=
    fun h => Nat.not_lt.mpr hk h.2
  have hnot_copy : ¬ (validUtf8PadBefore ≤ k ∧
      k < validUtf8PadBefore + n) := fun h => hnot_body h.2
  have hnot_prefixRange : ¬ (0 ≤ k ∧ k < validUtf8PadBefore) :=
    fun h => hnot_prefix h.2
  unfold validUtf8StackBuf validUtf8BufferMemcpy validUtf8BufferMemset
    validUtf8StackInitial
  dsimp only
  simp only [if_neg hnot_copy, if_neg hnot_suffix, if_neg hnot_prefixRange]
  simp

/-- The stack buffer bytes exposed to the check oracle are exactly the staged
raw bytes. -/
theorem validUtf8StackRaw_eq (pbytes : Nat → UInt8) (n : Nat) :
    validUtf8StackRaw pbytes n = validUtf8StagedRaw pbytes n := by
  funext k
  by_cases hk : k < validUtf8Total n
  · exact validUtf8StackBuf_bytes_lt pbytes n hk
  · have hge : validUtf8Total n ≤ k := Nat.le_of_not_lt hk
    simp [validUtf8StackRaw, validUtf8StagedRaw,
      (validUtf8StackBuf_bytes_init_ge pbytes n hge).1,
      validUtf8StagedByte_beyond pbytes n hge]

/-- The heap cell after applying the two memsets and the memcpy in source order
has the staged bytes and initialization for every `k < total`. -/
theorem validUtf8StagedCell_bytes_init (pbytes : Nat → UInt8) (n : Nat)
    (c : Cell) {k : Nat} (hk : k < validUtf8Total n) :
    (validUtf8StagedCell pbytes n c).bytes k =
        validUtf8StagedByte pbytes n k ∧
      (validUtf8StagedCell pbytes n c).init k = true := by
  by_cases h1 : k < validUtf8PadBefore
  · have hnot_le : ¬ validUtf8PadBefore ≤ k := Nat.not_le_of_lt h1
    have hlt_body : k < validUtf8PadBefore + n :=
      Nat.lt_of_lt_of_le h1 (Nat.le_add_right validUtf8PadBefore n)
    have hnot_suffix : ¬ (validUtf8PadBefore + n ≤ k ∧
        k < validUtf8PadBefore + n + validUtf8PadAfter) :=
      fun h => Nat.not_le_of_lt hlt_body h.1
    have hnot_copy : ¬ (validUtf8PadBefore ≤ k ∧
        k < validUtf8PadBefore + n) := fun h => hnot_le h.1
    simp [validUtf8StagedCell, validUtf8CellMemset, validUtf8CellMemcpy,
      validUtf8StagedByte, h1, hnot_le, hlt_body, hnot_suffix, hnot_copy]
  · have hleA : validUtf8PadBefore ≤ k := Nat.le_of_not_lt h1
    by_cases h2 : k < validUtf8PadBefore + n
    · have hnot_suffix : ¬ (validUtf8PadBefore + n ≤ k ∧
          k < validUtf8PadBefore + n + validUtf8PadAfter) :=
        fun h => Nat.not_le_of_lt h2 h.1
      simp [validUtf8StagedCell, validUtf8CellMemset, validUtf8CellMemcpy,
        validUtf8StagedByte, h1, hleA, h2, hnot_suffix]
    · have hleB : validUtf8PadBefore + n ≤ k := Nat.le_of_not_lt h2
      have hnot_copy : ¬ (validUtf8PadBefore ≤ k ∧
          k < validUtf8PadBefore + n) := fun h => h2 h.2
      have hk' : k < validUtf8PadBefore + n + validUtf8PadAfter := hk
      simp [validUtf8StagedCell, validUtf8CellMemset, validUtf8CellMemcpy,
        validUtf8StagedByte, h1, hleA, h2, hleB, hk, hk', hnot_copy]

theorem validUtf8StagedCell_bytes (pbytes : Nat → UInt8) (n : Nat)
    (c : Cell) {k : Nat} (hk : k < validUtf8Total n) :
    (validUtf8StagedCell pbytes n c).bytes k =
      validUtf8StagedByte pbytes n k :=
  (validUtf8StagedCell_bytes_init pbytes n c hk).1

theorem validUtf8StagedCell_init (pbytes : Nat → UInt8) (n : Nat)
    (c : Cell) {k : Nat} (hk : k < validUtf8Total n) :
    (validUtf8StagedCell pbytes n c).init k = true :=
  (validUtf8StagedCell_bytes_init pbytes n c hk).2

theorem validUtf8StageHeap_eq_setCell {p : Ptr} {pbytes : Nat → UInt8}
    {n : Nat} {m : Mem} {c : Cell}
    (hc : m.cells p.prov.id = some c) :
    validUtf8StageHeap p pbytes n m =
      m.setCell p.prov.id (validUtf8StagedCell pbytes n c) := by
  unfold validUtf8StageHeap
  rw [hc]

/-- The heap staging result exposes exactly the staged raw bytes to the check
oracle. -/
theorem validUtf8HeapRaw_eq (p : Ptr) (pbytes : Nat → UInt8) (n : Nat)
    (m1 : Mem) :
    validUtf8HeapRaw p pbytes n m1 = validUtf8StagedRaw pbytes n := by
  funext k
  by_cases hk : k < validUtf8Total n
  · unfold validUtf8HeapRaw validUtf8StagedRaw
    rw [if_pos hk]
    cases h0 : m1.cells p.prov.id with
    | none =>
        have hcell : (validUtf8StageHeap p pbytes n m1).cells p.prov.id =
            none := by
          simp [validUtf8StageHeap, h0]
        simp [hcell]
    | some c0 =>
        have hst := validUtf8StageHeap_eq_setCell (p := p)
          (pbytes := pbytes) (n := n) (m := m1) (c := c0) h0
        have hcell : (validUtf8StageHeap p pbytes n m1).cells p.prov.id =
            some (validUtf8StagedCell pbytes n c0) := by
          rw [hst]
          simp [Mem.setCell]
        rw [hcell]
        exact validUtf8StagedCell_bytes pbytes n c0 hk
  · unfold validUtf8HeapRaw validUtf8StagedRaw
    rw [if_neg hk]
    exact (validUtf8StagedByte_beyond pbytes n
      (Nat.le_of_not_lt hk)).symm

/-- The shifted window view of the canonical staged raw buffer is exactly the
canonical window view for every integer offset. -/
theorem validUtf8StagedRaw_window_eq_canonical (pbytes : Nat → UInt8)
    (n : Nat) (k : Int) :
    validUtf8WindowView (validUtf8StagedRaw pbytes n) k =
      validUtf8CanonicalWindow pbytes n k := by
  unfold validUtf8WindowView validUtf8CanonicalWindow
  by_cases h : 0 ≤ 3 + k
  · rw [if_pos h]
    by_cases hlt : Int.toNat (3 + k) < validUtf8Total n
    · rw [if_pos ⟨h, hlt⟩]
      rfl
    · rw [if_neg (fun h' => hlt h'.2)]
      exact validUtf8StagedByte_beyond pbytes n (Nat.le_of_not_lt hlt)
  · rw [if_neg h, if_neg (fun h' => h h'.1)]

/-- On the oracle read domain `-3 ≤ k < n + 64` (raw indices
`0 ≤ 3 + k < total`), the stack buffer's shifted window view is exactly the
canonical staged window. -/
theorem validUtf8_stack_window (pbytes : Nat → UInt8) (n : Nat) {k : Int}
    (hk1 : -3 ≤ k) (hk2 : k < ((n + 64 : Nat) : Int)) :
    validUtf8WindowView (validUtf8StackRaw pbytes n) k =
      validUtf8CanonicalWindow pbytes n k := by
  rw [validUtf8StackRaw_eq pbytes n]
  exact validUtf8StagedRaw_window_eq_canonical pbytes n k

/-- On the oracle read domain `-3 ≤ k < n + 64`, the staged heap buffer's
shifted window view is exactly the canonical staged window. -/
theorem validUtf8_heap_window (p : Ptr) (pbytes : Nat → UInt8) (n : Nat)
    (m1 : Mem) {k : Int}
    (hk1 : -3 ≤ k) (hk2 : k < ((n + 64 : Nat) : Int)) :
    validUtf8WindowView (validUtf8HeapRaw p pbytes n m1) k =
      validUtf8CanonicalWindow pbytes n k := by
  rw [validUtf8HeapRaw_eq p pbytes n m1]
  exact validUtf8StagedRaw_window_eq_canonical pbytes n k

/-- Both staged buffers expose exactly `validUtf8StagedRaw` to the check
oracle, and their shifted window views agree with the canonical staged window
on the oracle read domain `-3 ≤ k < n + 64`. -/
theorem validUtf8_staging_check_inputs_exact (p : Ptr)
    (pbytes : Nat → UInt8) (n : Nat) (m1 : Mem) :
    validUtf8StackRaw pbytes n = validUtf8StagedRaw pbytes n ∧
      validUtf8HeapRaw p pbytes n m1 = validUtf8StagedRaw pbytes n ∧
      (∀ k : Int, -3 ≤ k ∧ k < ((n + 64 : Nat) : Int) →
        validUtf8WindowView (validUtf8StackRaw pbytes n) k =
          validUtf8CanonicalWindow pbytes n k) ∧
      (∀ k : Int, -3 ≤ k ∧ k < ((n + 64 : Nat) : Int) →
        validUtf8WindowView (validUtf8HeapRaw p pbytes n m1) k =
          validUtf8CanonicalWindow pbytes n k) :=
  ⟨validUtf8StackRaw_eq pbytes n, validUtf8HeapRaw_eq p pbytes n m1,
    fun k hk => validUtf8_stack_window pbytes n hk.1 hk.2,
    fun k hk => validUtf8_heap_window p pbytes n m1 hk.1 hk.2⟩

/-- `E.read_bounded` forces an oracle's result to depend only on the window
bytes in the read domain `-3 ≤ k < n + 64`. -/
theorem validUtf8_check_read_domain (E : Utf8CheckOp)
    (f g : Int → UInt8) (n : Nat)
    (h : ∀ k : Int, -3 ≤ k ∧ k < ((n + 64 : Nat) : Int) → f k = g k) :
    E.check f n = E.check g n :=
  E.read_bounded f g n h

/-- On the stack path the check result is the check of the canonical staged
window, independent of bytes outside the read domain. -/
theorem validUtf8_stack_check_eq_canonical (E : Utf8CheckOp)
    (pbytes : Nat → UInt8) (n : Nat) :
    E.check (validUtf8WindowView (validUtf8StackRaw pbytes n)) n =
      E.check (validUtf8CanonicalWindow pbytes n) n :=
  E.read_bounded _ _ n
    (fun k hk => validUtf8_stack_window pbytes n hk.1 hk.2)

/-- On the heap path the check result is the check of the canonical staged
window, independent of bytes outside the read domain. -/
theorem validUtf8_heap_check_eq_canonical (E : Utf8CheckOp) (p : Ptr)
    (pbytes : Nat → UInt8) (n : Nat) (m1 : Mem) :
    E.check (validUtf8WindowView (validUtf8HeapRaw p pbytes n m1)) n =
      E.check (validUtf8CanonicalWindow pbytes n) n :=
  E.read_bounded _ _ n
    (fun k hk => validUtf8_heap_window p pbytes n m1 hk.1 hk.2)

/-! ## Staged-window tail coupling -/

/-- On the document body `i < n`, the shifted window view of the complete
staged raw buffer reads the document byte `pbytes i`. -/
theorem validUtf8_window_body_eq_doc (pbytes : Nat → UInt8) (n : Nat)
    {i : Nat} (hi : i < n) :
    validUtf8WindowView (validUtf8StagedRaw pbytes n) (i : Int) =
      pbytes i := by
  unfold validUtf8WindowView validUtf8StagedRaw
  have hcast : (3 : Int) + (i : Int) = ((3 + i : Nat) : Int) := by omega
  have hto : Int.toNat (3 + (i : Int)) = 3 + i := by
    rw [hcast, Int.toNat_natCast]
  have hcond : 0 ≤ 3 + (i : Int) := by omega
  rw [if_pos hcond, hto]
  have hsub : 3 + i - validUtf8PadBefore = i := by
    unfold validUtf8PadBefore
    omega
  have hbody := validUtf8StagedByte_body pbytes n (k := 3 + i)
    (by unfold validUtf8PadBefore; omega)
    (by unfold validUtf8PadBefore; omega)
  rw [hsub] at hbody
  exact hbody

private theorem utf8TailLoopAux_fst_le (pbytes : Nat → UInt8) :
    ∀ (k i cont : Nat), (utf8TailLoopAux pbytes k i cont).1 ≤ i
  | 0, i, _ => Nat.le_refl i
  | k + 1, i, cont => by
      unfold utf8TailLoopAux
      split
      · rename_i h
        have ih := utf8TailLoopAux_fst_le pbytes k (i - 1) (cont + 1)
        omega
      · exact Nat.le_refl i

private theorem utf8TailLoopAux_congr (f g : Nat → UInt8) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    ∀ (k i cont : Nat), i < n →
      utf8TailLoopAux f k i cont = utf8TailLoopAux g k i cont
  | 0, _, _, _ => rfl
  | k + 1, i, cont, hi => by
      unfold utf8TailLoopAux
      have hfi : f i = g i := h i hi
      by_cases hc : i > 0 ∧ ((f i).toNat &&& 0xC0) = 0x80 ∧ cont < 3
      · have hcg : i > 0 ∧ ((g i).toNat &&& 0xC0) = 0x80 ∧ cont < 3 := by
          rw [← hfi]
          exact hc
        rw [if_pos hc, if_pos hcg]
        exact utf8TailLoopAux_congr f g n h k (i - 1) (cont + 1) (by omega)
      · have hcg : ¬ (i > 0 ∧ ((g i).toNat &&& 0xC0) = 0x80 ∧ cont < 3) := by
          intro hg
          apply hc
          rw [hfi]
          exact hg
        rw [if_neg hc, if_neg hcg]

private theorem utf8TailScan_congr (f g : Nat → UInt8) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    utf8TailScan f n = utf8TailScan g n := by
  unfold utf8TailScan
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn]
    exact congrArg Prod.fst
      (utf8TailLoopAux_congr f g n h 3 (n - 1) 0 (by omega))

private theorem utf8TailScan_lt (pbytes : Nat → UInt8) (n : Nat)
    (hn : n ≠ 0) :
    utf8TailScan pbytes n < n := by
  unfold utf8TailScan
  rw [if_neg hn]
  have hle := utf8TailLoopAux_fst_le pbytes 3 (n - 1) 0
  omega

/-- `utf8TailCompleteModel` depends only on the document bytes `0..n-1`. -/
theorem utf8TailCompleteModel_read_congr {f g : Nat → UInt8} {n : Nat}
    (h : ∀ i, i < n → f i = g i) :
    utf8TailCompleteModel f n = utf8TailCompleteModel g n := by
  unfold utf8TailCompleteModel
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn]
    have hscan : utf8TailScan f n = utf8TailScan g n :=
      utf8TailScan_congr f g n h
    have hi : utf8TailScan g n < n := by
      rw [← hscan]
      exact utf8TailScan_lt f n hn
    have hbyte : f (utf8TailScan g n) = g (utf8TailScan g n) :=
      h (utf8TailScan g n) hi
    dsimp only
    rw [hscan, hbyte]

/-- The staged raw buffer's shifted window agrees with the document on the
body, so the closed tail model over the staged window equals the model over
the document. -/
theorem validUtf8_staged_tail_model_eq (pbytes : Nat → UInt8) (n : Nat) :
    utf8TailCompleteModel
      (fun i => validUtf8WindowView (validUtf8StagedRaw pbytes n) (i : Int)) n =
    utf8TailCompleteModel pbytes n := by
  apply utf8TailCompleteModel_read_congr
  intro i hi
  exact validUtf8_window_body_eq_doc pbytes n hi

/-- The stack buffer's shifted window has the same closed tail model as the
document. -/
theorem validUtf8_stack_tail_model_eq (pbytes : Nat → UInt8) (n : Nat) :
    utf8TailCompleteModel
      (fun i => validUtf8WindowView (validUtf8StackRaw pbytes n) (i : Int)) n =
    utf8TailCompleteModel pbytes n := by
  rw [validUtf8StackRaw_eq pbytes n]
  exact validUtf8_staged_tail_model_eq pbytes n

/-- The staged heap cell's shifted window has the same closed tail model as the
document. -/
theorem validUtf8_heap_tail_model_eq (p : Ptr) (pbytes : Nat → UInt8) (n : Nat)
    (m1 : Mem) :
    utf8TailCompleteModel
      (fun i => validUtf8WindowView (validUtf8HeapRaw p pbytes n m1) (i : Int)) n =
    utf8TailCompleteModel pbytes n := by
  rw [validUtf8HeapRaw_eq p pbytes n m1]
  exact validUtf8_staged_tail_model_eq pbytes n

/-- Every u64 input lies in exactly one of the four source control regions:
short, total-overflow, non-overflow stack, and non-overflow heap. -/
theorem validUtf8_u64_partition (n : Nat) (hn : n < 2 ^ 64) :
    (n ≤ 64 ∧ validUtf8Total n < 2 ^ 64) ∨
    (64 < n ∧ 2 ^ 64 ≤ validUtf8Total n) ∨
    (64 < n ∧ validUtf8Total n < 2 ^ 64 ∧ validUtf8Total n ≤ 512) ∨
    (64 < n ∧ validUtf8Total n < 2 ^ 64 ∧ 512 < validUtf8Total n) := by
  have hpow : (512 : Nat) < 2 ^ 64 := by decide
  unfold validUtf8Total validUtf8PadBefore validUtf8PadAfter
  by_cases h1 : n ≤ 64
  · left
    exact ⟨h1, by omega⟩
  · by_cases h2 : 2 ^ 64 ≤ 3 + n + 64
    · right; left
      exact ⟨by omega, h2⟩
    · have hlt : 3 + n + 64 < 2 ^ 64 := Nat.lt_of_not_le h2
      by_cases h3 : 3 + n + 64 ≤ 512
      · right; right; left
        exact ⟨by omega, hlt, h3⟩
      · right; right; right
        exact ⟨by omega, hlt, by omega⟩

/-- Any u64 input whose mathematical total reaches `2^64` takes the explicit
overflow/UB outcome with memory unchanged. -/
theorem validUtf8_total_overflow {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    (hn : n < 2 ^ 64) (hov : 2 ^ 64 ≤ validUtf8Total n) :
    validUtf8Source A E pbytes n m = .overflow m := by
  have hpow : (131 : Nat) < 2 ^ 64 := by decide
  have hnot : ¬ n ≤ 64 := by
    unfold validUtf8Total validUtf8PadBefore validUtf8PadAfter at hov
    omega
  simp [validUtf8Source, hnot, hov]

/-! ## Characteristic theorems -/

/-- Short path (`n <= 64`): delegate to the closed `shortUtf8Model` in place,
with no allocation, no free and unchanged memory. -/
theorem validUtf8_short_path {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem} (hshort : n ≤ 64) :
    validUtf8Source A E pbytes n m =
      .ok (shortUtf8Model pbytes n) m 0 := by
  simp [validUtf8Source, hshort]

/-- Stack staging (`64 < n`, `total ≤ 512`): the 512-byte stack buffer holds
exactly the zero prefix, the document body and the zero suffix, and every
byte below `total` is initialized.  The non-overflow premise is derived from
`total ≤ 512 < 2^64` rather than assumed. -/
theorem validUtf8_stack_staging_exact (pbytes : Nat → UInt8) (n : Nat)
    (hgt : 64 < n) (hstack : validUtf8Total n ≤ 512) :
    (validUtf8StackBuf pbytes n).extent = 512 ∧
      (∀ k, k < validUtf8PadBefore →
        (validUtf8StackBuf pbytes n).bytes k = 0 ∧
          (validUtf8StackBuf pbytes n).init k = true) ∧
      (∀ k, validUtf8PadBefore ≤ k ∧ k < validUtf8PadBefore + n →
        (validUtf8StackBuf pbytes n).bytes k =
            pbytes (k - validUtf8PadBefore) ∧
          (validUtf8StackBuf pbytes n).init k = true) ∧
      (∀ k, validUtf8PadBefore + n ≤ k ∧ k < validUtf8Total n →
        (validUtf8StackBuf pbytes n).bytes k = 0 ∧
          (validUtf8StackBuf pbytes n).init k = true) ∧
      (∀ k, k < validUtf8Total n →
        (validUtf8StackBuf pbytes n).init k = true) ∧
      (∀ k, validUtf8Total n ≤ k →
        (validUtf8StackBuf pbytes n).init k = false) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact validUtf8StackBuf_prefix pbytes n hk
  · intro k hk
    obtain ⟨hk1, hk2⟩ := hk
    exact validUtf8StackBuf_body pbytes n hk1 hk2
  · intro k hk
    obtain ⟨hk1, hk2⟩ := hk
    exact validUtf8StackBuf_suffix pbytes n hk1 hk2
  · intro k hk
    exact validUtf8StackBuf_init_lt pbytes n hk
  · intro k hk
    exact (validUtf8StackBuf_bytes_init_ge pbytes n hk).2

/-- Stack path (`64 < n`, `total ≤ 512`): no heap allocation and no free; the
result is `false` when the UTF-8 check on the shifted window view reports
nonzero and otherwise the closed `utf8TailCompleteModel`. -/
theorem validUtf8_stack_path {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    (hgt : 64 < n) (hstack : validUtf8Total n ≤ 512) :
    validUtf8Source A E pbytes n m =
      .ok (if E.check
              (validUtf8WindowView (validUtf8StackRaw pbytes n)) n ≠ 0
           then false
           else utf8TailCompleteModel pbytes n) m 0 := by
  have hnot : ¬ n ≤ 64 := by omega
  have hpow : (512 : Nat) < 2 ^ 64 := by decide
  have hnoov : ¬ 2 ^ 64 ≤ validUtf8Total n := by omega
  simp [validUtf8Source, hnot, hnoov, hstack]

/-- With a zero check result the stack path equals the closed
`utf8TailCompleteModel`, matching the landed `utf8TailComplete` denotation. -/
theorem validUtf8_stack_matches_closed_tail {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    (hgt : 64 < n)
    (hstack : validUtf8Total n ≤ 512)
    (hcheck :
      E.check (validUtf8WindowView (validUtf8StackRaw pbytes n)) n = 0) :
    validUtf8Source A E pbytes n m =
        .ok (utf8TailCompleteModel pbytes n) m 0 ∧
      (∃ v st, call utf8TailCompleteProgram ExternOracle.never 512 0
          [utf8TailPVal, utf8TailNVal n] (utf8TailStartState pbytes n) =
            .ok v st ∧
          v = .scalar (.bool (utf8TailCompleteModel pbytes n))) := by
  constructor
  · rw [validUtf8_stack_path (A := A) (E := E) (pbytes := pbytes)
      (n := n) (m := m) hgt hstack]
    simp [hcheck]
  · have hpow : (512 : Nat) < 2 ^ 64 := by decide
    have hn64 : n < 2 ^ 64 := by
      unfold validUtf8Total validUtf8PadBefore validUtf8PadAfter at hstack
      omega
    exact utf8TailComplete_program_denotation pbytes n hn64

/-- Heap allocation failure (`64 < n`, `512 < total`, `A.alloc = none`): the
`error.NoMemory` return occurs before the defer is registered; memory is
unchanged and no free call is executed. -/
theorem validUtf8_heap_no_memory {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    (hgt : 64 < n) (hnoov : validUtf8Total n < 2 ^ 64)
    (hlarge : 512 < validUtf8Total n)
    (hnone : A.alloc m (validUtf8Total n) = none) :
    validUtf8Source A E pbytes n m = .noMemory m := by
  have hnot : ¬ n ≤ 64 := by omega
  have hnoOverflow : ¬ 2 ^ 64 ≤ validUtf8Total n := by omega
  have hnotStack : ¬ validUtf8Total n ≤ 512 := by omega
  simp [validUtf8Source, hnot, hnoOverflow, hnotStack, hnone]

/-- Heap success (`64 < n`, `512 < total`, admissible allocator and
well-formed memory): the allocated cell is staged with all `total` bytes
initialized, the conditional defer frees it once, the freed cell is gone,
every other cell is unchanged, and well-formedness is preserved. -/
theorem validUtf8_heap_success {A : AllocOp} {E : Utf8CheckOp}
    {pbytes : Nat → UInt8} {n : Nat} {m : Mem} {p : Ptr} {m1 : Mem}
    (hA : A.Admissible) (hwf : m.WF)
    (hgt : 64 < n) (hnoov : validUtf8Total n < 2 ^ 64)
    (hlarge : 512 < validUtf8Total n)
    (halloc : A.alloc m (validUtf8Total n) = some (p, m1)) :
    validUtf8Source A E pbytes n m =
        .ok (if E.check
                (validUtf8WindowView (validUtf8HeapRaw p pbytes n m1)) n ≠ 0
             then false
             else utf8TailCompleteModel pbytes n)
          (rawFree (validUtf8StageHeap p pbytes n m1) p) 1 ∧
      (∃ c : Cell,
        (validUtf8StageHeap p pbytes n m1).cells p.prov.id = some c ∧
        c.extent = validUtf8Total n ∧
        (∀ k, k < validUtf8Total n →
          c.bytes k = validUtf8StagedByte pbytes n k) ∧
        (∀ k, k < validUtf8Total n → c.init k = true) ∧
        c.gen = p.prov.gen ∧ c.owner = .zig ∧ c.refs = 0 ∧ c.borrows = 0) ∧
      (validUtf8StageHeap p pbytes n m1).WF ∧
      (rawFree (validUtf8StageHeap p pbytes n m1) p).WF ∧
      (rawFree (validUtf8StageHeap p pbytes n m1) p).cells p.prov.id = none ∧
      (∀ id, id ≠ p.prov.id →
        (validUtf8StageHeap p pbytes n m1).cells id = m1.cells id) ∧
      (∀ id, id ≠ p.prov.id →
        (rawFree (validUtf8StageHeap p pbytes n m1) p).cells id =
          m1.cells id) ∧
      (∀ id, id ≠ p.prov.id →
        (rawFree (validUtf8StageHeap p pbytes n m1) p).cells id =
          m.cells id) := by
  have hnot : ¬ n ≤ 64 := by omega
  have hnoOverflow : ¬ 2 ^ 64 ≤ validUtf8Total n := by omega
  have hnotStack : ¬ validUtf8Total n ≤ 512 := by omega
  have hsrc : validUtf8Source A E pbytes n m =
      .ok (if E.check
              (validUtf8WindowView (validUtf8HeapRaw p pbytes n m1)) n ≠ 0
           then false
           else utf8TailCompleteModel pbytes n)
        (rawFree (validUtf8StageHeap p pbytes n m1) p) 1 := by
    unfold validUtf8Source
    rw [if_neg hnot, if_neg hnoOverflow, if_neg hnotStack]
    simp [halloc]
  obtain ⟨hm1wf, hoff, hwid, hconst, hborp, hfresh,
    ⟨c0, hc0, hgen0, hown0, hext0, hrefs0, hbor0⟩, hotherAlloc,
    hgens0, hgensOther⟩ :=
    hA m (validUtf8Total n) p m1 hwf halloc
  let m2 := validUtf8StageHeap p pbytes n m1
  let sc := validUtf8StagedCell pbytes n c0
  have hm2eq : m2 = m1.setCell p.prov.id sc := by
    simp only [m2, sc]
    exact validUtf8StageHeap_eq_setCell (p := p) (pbytes := pbytes)
      (n := n) (m := m1) (c := c0) hc0
  have hm2cells : m2.cells p.prov.id = some sc := by
    rw [hm2eq]
    simp [Mem.setCell]
  have hm2other : ∀ id, id ≠ p.prov.id → m2.cells id = m1.cells id := by
    intro id hid
    rw [hm2eq]
    simp [Mem.setCell, hid]
  have hm2wf : m2.WF := by
    rw [hm2eq]
    exact Mem.setCell_wf hm1wf hc0 rfl
  have hsc_extent : sc.extent = validUtf8Total n :=
    (validUtf8StagedCell_extent pbytes n c0).trans hext0
  have hsc_gen : sc.gen = p.prov.gen :=
    (validUtf8StagedCell_gen pbytes n c0).trans hgen0
  have hsc_owner : sc.owner = .zig :=
    (validUtf8StagedCell_owner pbytes n c0).trans hown0
  have hsc_refs : sc.refs = 0 :=
    (validUtf8StagedCell_refs pbytes n c0).trans hrefs0
  have hsc_borrows : sc.borrows = 0 :=
    (validUtf8StagedCell_borrows pbytes n c0).trans hbor0
  have hsc_bytes : ∀ k, k < validUtf8Total n →
      sc.bytes k = validUtf8StagedByte pbytes n k := by
    intro k hk
    exact validUtf8StagedCell_bytes pbytes n c0 hk
  have hsc_init : ∀ k, k < validUtf8Total n → sc.init k = true := by
    intro k hk
    exact validUtf8StagedCell_init pbytes n c0 hk
  have hfree := rawFree_of_cell hm2cells hsc_gen hsc_owner hsc_refs
    hsc_borrows hoff hborp
  have hraw_wf : (rawFree m2 p).WF := by
    rw [hfree.2]
    exact Mem.free_wf hm2wf hfree.1
  have hraw_kills : (rawFree m2 p).cells p.prov.id = none := by
    rw [hfree.2]
    exact Mem.free_kills hfree.1
  have hraw_other_m2 : ∀ id, id ≠ p.prov.id →
      (rawFree m2 p).cells id = m2.cells id := by
    intro id hid
    rw [hfree.2]
    exact Mem.free_other hfree.1 hid
  have hraw_other_m1 : ∀ id, id ≠ p.prov.id →
      (rawFree m2 p).cells id = m1.cells id := by
    intro id hid
    rw [hraw_other_m2 id hid, hm2other id hid]
  have hraw_other_m : ∀ id, id ≠ p.prov.id →
      (rawFree m2 p).cells id = m.cells id := by
    intro id hid
    rw [hraw_other_m1 id hid, hotherAlloc id hid]
  refine ⟨hsrc, ⟨sc, hm2cells, hsc_extent, hsc_bytes, hsc_init, hsc_gen,
      hsc_owner, hsc_refs, hsc_borrows⟩, hm2wf, hraw_wf, hraw_kills,
    hm2other, hraw_other_m1, hraw_other_m⟩

/-! ## Control-branch classification -/

def validUtf8BranchTag (A : AllocOp) (n : Nat) (m : Mem) : Nat :=
  if n ≤ 64 then 0
  else if 2 ^ 64 ≤ validUtf8Total n then 1
  else if validUtf8Total n ≤ 512 then 2
  else
    match A.alloc m (validUtf8Total n) with
    | none => 3
    | some _ => 4

/-- The five source control branches over the full u64 domain (`n <= 64`,
total-overflow/UB, non-overflow stack, heap-malloc failure, heap-malloc
success) are exhaustive and disjoint; the distinct tags `0..4` select exactly
one branch per state.  Each non-overflow branch carries `validUtf8Total n < 2^64`. -/
theorem validUtf8_source_branch_complete (A : AllocOp) (E : Utf8CheckOp)
    (pbytes : Nat → UInt8) (n : Nat) (m : Mem)
    (hn : n < 2 ^ 64) :
    (validUtf8BranchTag A n m = 0 ∧ n ≤ 64 ∧
      validUtf8Source A E pbytes n m =
        .ok (shortUtf8Model pbytes n) m 0) ∨
    (validUtf8BranchTag A n m = 1 ∧ 64 < n ∧ 2 ^ 64 ≤ validUtf8Total n ∧
      validUtf8Source A E pbytes n m = .overflow m) ∨
    (validUtf8BranchTag A n m = 2 ∧ 64 < n ∧ validUtf8Total n < 2 ^ 64 ∧
      validUtf8Total n ≤ 512 ∧
      validUtf8Source A E pbytes n m =
        .ok (if E.check
                (validUtf8WindowView (validUtf8StackRaw pbytes n)) n ≠ 0
             then false else utf8TailCompleteModel pbytes n) m 0) ∨
    (validUtf8BranchTag A n m = 3 ∧ 64 < n ∧ validUtf8Total n < 2 ^ 64 ∧
      512 < validUtf8Total n ∧ A.alloc m (validUtf8Total n) = none ∧
      validUtf8Source A E pbytes n m = .noMemory m) ∨
    (validUtf8BranchTag A n m = 4 ∧ 64 < n ∧ validUtf8Total n < 2 ^ 64 ∧
      512 < validUtf8Total n ∧
      ∃ p m1, A.alloc m (validUtf8Total n) = some (p, m1) ∧
        validUtf8Source A E pbytes n m =
          .ok (if E.check
                  (validUtf8WindowView
                    (validUtf8HeapRaw p pbytes n m1)) n ≠ 0
               then false
               else utf8TailCompleteModel pbytes n)
            (rawFree (validUtf8StageHeap p pbytes n m1) p) 1) := by
  by_cases h1 : n ≤ 64
  · left
    refine ⟨?_, h1, validUtf8_short_path h1⟩
    simp [validUtf8BranchTag, h1]
  · have hgt : 64 < n := by omega
    by_cases hov : 2 ^ 64 ≤ validUtf8Total n
    · right; left
      refine ⟨?_, hgt, hov,
        validUtf8_total_overflow (A := A) (E := E) (pbytes := pbytes)
          (n := n) (m := m) hn hov⟩
      simp [validUtf8BranchTag, h1, hov]
    · have hlt : validUtf8Total n < 2 ^ 64 := Nat.lt_of_not_le hov
      by_cases h2 : validUtf8Total n ≤ 512
      · right; right; left
        refine ⟨?_, hgt, hlt, h2, validUtf8_stack_path hgt h2⟩
        simp [validUtf8BranchTag, h1, hov, h2]
      · have hlarge : 512 < validUtf8Total n := by omega
        cases ha : A.alloc m (validUtf8Total n) with
        | none =>
            right; right; right; left
            refine ⟨?_, hgt, hlt, hlarge, rfl,
              validUtf8_heap_no_memory hgt hlt hlarge ha⟩
            simp [validUtf8BranchTag, h1, hov, h2, ha]
        | some pm =>
            cases pm with
            | mk p m1 =>
                right; right; right; right
                have hsrc : validUtf8Source A E pbytes n m =
                    .ok (if E.check
                          (validUtf8WindowView
                            (validUtf8HeapRaw p pbytes n m1)) n ≠ 0
                         then false else utf8TailCompleteModel pbytes n)
                      (rawFree (validUtf8StageHeap p pbytes n m1) p) 1 := by
                  unfold validUtf8Source
                  rw [if_neg h1, if_neg hov, if_neg h2]
                  simp [ha]
                refine ⟨?_, hgt, hlt, hlarge, p, m1, rfl, hsrc⟩
                simp [validUtf8BranchTag, h1, hov, h2, ha]

/-! ## Non-vacuity witnesses -/

def validUtf8AsciiBytes : Nat → UInt8 := fun _ => 0x41

def validUtf8TwoByteAscii : Nat → UInt8 :=
  fun k => if k = 0 then 0x41 else if k = 1 then 0x42 else 0

def validUtf8TwoByteBad : Nat → UInt8 :=
  fun k => if k = 0 then 0x80 else 0x41

def validUtf8TrailingLead : Nat → UInt8 :=
  fun k => if k = 64 then 0xC2 else 0x41

def validUtf8ZeroCheck : Utf8CheckOp :=
  { check := fun _ _ => 0
    read_bounded := by intro _ _ _ _; rfl }

def validUtf8NonzeroCheck : Utf8CheckOp :=
  { check := fun _ _ => 1
    read_bounded := by intro _ _ _ _; rfl }

def validUtf8NoAlloc : AllocOp :=
  ⟨fun _ _ => none⟩

/-- Canonical staged window values for the padded ASCII witness: the three
negative prefix offsets read zero. -/
theorem validUtf8CanonicalWindow_ascii_prefix (n : Nat) {k : Int}
    (hk1 : -3 ≤ k) (hk2 : k < 0) :
    validUtf8CanonicalWindow validUtf8AsciiBytes n k = 0 := by
  have hk : k = -3 ∨ k = -2 ∨ k = -1 := by omega
  rcases hk with h | h | h <;>
    simp [h, validUtf8CanonicalWindow, validUtf8StagedByte, validUtf8Total,
      validUtf8PadBefore, validUtf8PadAfter, validUtf8AsciiBytes]

/-- Canonical staged window value at body offset `i < n`: the document byte
`0x41`. -/
theorem validUtf8CanonicalWindow_ascii_body (n : Nat) {i : Nat} (hi : i < n) :
    validUtf8CanonicalWindow validUtf8AsciiBytes n (i : Int) = 0x41 := by
  have hto : Int.toNat (3 + (i : Int)) = 3 + i := by
    have hcast : (3 : Int) + (i : Int) = ((3 + i : Nat) : Int) := by omega
    rw [hcast, Int.toNat_natCast]
  unfold validUtf8CanonicalWindow
  have hcond : 0 ≤ 3 + (i : Int) ∧
      Int.toNat (3 + (i : Int)) < validUtf8Total n := by
    constructor
    · omega
    · rw [hto]
      unfold validUtf8Total validUtf8PadBefore validUtf8PadAfter
      omega
  rw [if_pos hcond, hto]
  have hnot : ¬ 3 + i < 3 := by omega
  have hlt : 3 + i < 3 + n := by omega
  have hsub : 3 + i - 3 = i := by omega
  simp [validUtf8StagedByte, validUtf8PadBefore, hnot, hlt, hsub,
    validUtf8AsciiBytes]

/-- Canonical staged window value at suffix offset `n + j` for `j < 64`: zero. -/
theorem validUtf8CanonicalWindow_ascii_suffix (n : Nat) {j : Nat} (hj : j < 64) :
    validUtf8CanonicalWindow validUtf8AsciiBytes n ((n + j : Nat) : Int) = 0 := by
  have hto : Int.toNat (3 + ((n + j : Nat) : Int)) = 3 + n + j := by
    have hcast : (3 : Int) + ((n + j : Nat) : Int) =
        ((3 + (n + j) : Nat) : Int) := by omega
    rw [hcast, Int.toNat_natCast, Nat.add_assoc]
  unfold validUtf8CanonicalWindow
  have hcond : 0 ≤ 3 + ((n + j : Nat) : Int) ∧
      Int.toNat (3 + ((n + j : Nat) : Int)) < validUtf8Total n := by
    constructor
    · omega
    · rw [hto]
      unfold validUtf8Total validUtf8PadBefore validUtf8PadAfter
      omega
  rw [if_pos hcond, hto]
  have hnot : ¬ 3 + n + j < 3 := by omega
  have hnotBody : ¬ 3 + n + j < 3 + n := by omega
  simp [validUtf8StagedByte, validUtf8PadBefore, hnot, hnotBody]

/-- A nonconstant shifted-window oracle for the concrete ASCII witnesses: it
inspects the negative prefix offsets `-3, -2, -1`, every body offset `0..n-1`
and every suffix offset `n..n+63`, expecting the padded ASCII document bytes,
and returns nonzero on any mismatch.  All inspected offsets lie in the read
domain `-3 ≤ k < n + 64`, so agreement on that domain gives equal results. -/
def validUtf8WindowOffsetOracle : Utf8CheckOp :=
  { check := fun win n =>
      let prefixOk := [-3, -2, -1].all (fun k => decide (win k = 0))
      let bodyOk :=
        (List.range n).all (fun k => decide (win (k : Int) = 0x41))
      let suffixOk :=
        (List.range 64).all (fun k => decide (win ((n + k : Nat) : Int) = 0))
      if prefixOk && bodyOk && suffixOk then 0 else 1
    read_bounded := by
      intro f g n h
      have hall : ∀ (l : List Nat) (p q : Nat → Bool),
          (∀ a ∈ l, p a = q a) → l.all p = l.all q := by
        intro l
        induction l with
        | nil => intro _ _ _; rfl
        | cons a t ih =>
            intro p q hpq
            simp only [List.all_cons, hpq a (by simp)]
            rw [ih p q (fun b hb => hpq b (by simp [hb]))]
      have hpre : ([-3, -2, -1].all (fun k => decide (f k = 0))) =
          ([-3, -2, -1].all (fun k => decide (g k = 0))) := by
        have h3 : f (-3) = g (-3) := h (-3) (by omega)
        have h2 : f (-2) = g (-2) := h (-2) (by omega)
        have h1 : f (-1) = g (-1) := h (-1) (by omega)
        simp only [List.all_cons, List.all_nil]
        simp [h3, h2, h1]
      have hbody :
          (List.range n).all (fun k => decide (f (k : Int) = 0x41)) =
            (List.range n).all (fun k => decide (g (k : Int) = 0x41)) := by
        apply hall
        intro a ha
        have hlt : a < n := List.mem_range.mp ha
        have heq : f (a : Int) = g (a : Int) := h (a : Int) (by omega)
        simp [heq]
      have hsuffix :
          (List.range 64).all
              (fun k => decide (f ((n : Int) + (k : Int)) = 0)) =
            (List.range 64).all
              (fun k => decide (g ((n : Int) + (k : Int)) = 0)) := by
        apply hall
        intro a ha
        have hlt : a < 64 := List.mem_range.mp ha
        have hc : ((n + a : Nat) : Int) = (n : Int) + (a : Int) := by
          omega
        have heq : f ((n : Int) + (a : Int)) =
            g ((n : Int) + (a : Int)) := by
          rw [← hc]
          exact h ((n + a : Nat) : Int) (by omega)
        simp [heq]
      dsimp only
      simp [hpre, hbody, hsuffix] }

/-- The offset oracle returns zero whenever the window agrees with the
canonical staged ASCII window on its read domain. -/
theorem validUtf8WindowOffsetOracle_eq_zero (win : Int → UInt8) (n : Nat)
    (hwin : ∀ k : Int, -3 ≤ k → k < ((n + 64 : Nat) : Int) →
      win k = validUtf8CanonicalWindow validUtf8AsciiBytes n k) :
    validUtf8WindowOffsetOracle.check win n = 0 := by
  have hpre : [-3, -2, -1].all (fun k => decide (win k = 0)) = true := by
    have e1 : win (-3) = 0 :=
      (hwin (-3) (by omega) (by omega)).trans
        (validUtf8CanonicalWindow_ascii_prefix n (by omega) (by omega))
    have e2 : win (-2) = 0 :=
      (hwin (-2) (by omega) (by omega)).trans
        (validUtf8CanonicalWindow_ascii_prefix n (by omega) (by omega))
    have e3 : win (-1) = 0 :=
      (hwin (-1) (by omega) (by omega)).trans
        (validUtf8CanonicalWindow_ascii_prefix n (by omega) (by omega))
    simp [List.all, e1, e2, e3]
  have hbody : (List.range n).all
      (fun k => decide (win (k : Int) = 0x41)) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hilt : i < n := List.mem_range.mp hi
    have hb : win (i : Int) =
        validUtf8CanonicalWindow validUtf8AsciiBytes n (i : Int) :=
      hwin (i : Int) (by omega) (by omega)
    simp [hb, validUtf8CanonicalWindow_ascii_body n hilt]
  have hsuffix : (List.range 64).all
      (fun k => decide (win ((n + k : Nat) : Int) = 0)) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hjl : j < 64 := List.mem_range.mp hj
    have hcast : ((n + j : Nat) : Int) = (n : Int) + (j : Int) := by simp
    have hb : win ((n : Int) + (j : Int)) =
        validUtf8CanonicalWindow validUtf8AsciiBytes n
          ((n : Int) + (j : Int)) := by
      rw [← hcast]
      exact hwin ((n + j : Nat) : Int) (by omega) (by omega)
    have hval : validUtf8CanonicalWindow validUtf8AsciiBytes n
        ((n : Int) + (j : Int)) = 0 := by
      rw [← hcast]
      exact validUtf8CanonicalWindow_ascii_suffix n hjl
    simp [hb, hval]
  unfold validUtf8WindowOffsetOracle
  dsimp only
  have hcond :
      (([-3, -2, -1].all (fun k => decide (win k = 0))) &&
        ((List.range n).all (fun k => decide (win (k : Int) = 0x41))) &&
        ((List.range 64).all
          (fun k => decide (win ((n + k : Nat) : Int) = 0)))) = true := by
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hpre, hbody⟩, hsuffix⟩
  rw [if_pos hcond]

/-- Pre-existing M1 memory holding one `.cpython` cell at identity 0. -/
def validUtf8BaseMem : Mem :=
  (Mem.empty.alloc 10 .cpython).2

def validUtf8BasePtr : Ptr :=
  (Mem.empty.alloc 10 .cpython).1

/-- The heap allocation at `n = 446` (`total = 513`) from `validUtf8BaseMem`
under the concrete `m1Alloc`. -/
def validUtf8HeapM1 : Mem :=
  (validUtf8BaseMem.alloc 513 .zig).2

def validUtf8HeapPtr : Ptr :=
  (validUtf8BaseMem.alloc 513 .zig).1

theorem validUtf8BaseMem_wf : validUtf8BaseMem.WF :=
  Mem.alloc_wf Mem.empty_WF 10 .cpython

theorem witness_validUtf8_short_zero :
    shortUtf8Model validUtf8AsciiBytes 0 = true ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8AsciiBytes 0
          Mem.empty =
        .ok true Mem.empty 0 := by
  have hmodel : shortUtf8Model validUtf8AsciiBytes 0 = true := by
    unfold shortUtf8Model shortUtf8LoopAux
    rfl
  refine ⟨hmodel, ?_⟩
  rw [validUtf8_short_path (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 0) (m := Mem.empty) (by omega)]
  simp [hmodel]

theorem witness_validUtf8_short_two_ascii :
    shortUtf8Model validUtf8TwoByteAscii 2 = true ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8TwoByteAscii 2
          Mem.empty =
        .ok true Mem.empty 0 := by
  have hmodel : shortUtf8Model validUtf8TwoByteAscii 2 = true := by
    decide
  refine ⟨hmodel, ?_⟩
  rw [validUtf8_short_path (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8TwoByteAscii) (n := 2) (m := Mem.empty) (by omega)]
  simp [hmodel]

theorem witness_validUtf8_short_two_bad :
    shortUtf8Model validUtf8TwoByteBad 2 = false ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8TwoByteBad 2
          Mem.empty =
        .ok false Mem.empty 0 := by
  have hmodel : shortUtf8Model validUtf8TwoByteBad 2 = false := by
    decide
  refine ⟨hmodel, ?_⟩
  rw [validUtf8_short_path (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8TwoByteBad) (n := 2) (m := Mem.empty) (by omega)]
  simp [hmodel]

theorem witness_validUtf8_stack_65_zero :
    validUtf8Total 65 = 132 ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8AsciiBytes 65
          Mem.empty =
        .ok true Mem.empty 0 := by
  have htail : utf8TailCompleteModel validUtf8AsciiBytes 65 = true := by
    decide
  refine ⟨by decide, ?_⟩
  rw [validUtf8_stack_path (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 65) (m := Mem.empty)
    (by decide) (by decide)]
  simp [validUtf8ZeroCheck, htail]

theorem witness_validUtf8_stack_65_nonzero :
    validUtf8Source m1Alloc validUtf8NonzeroCheck validUtf8AsciiBytes 65
        Mem.empty =
      .ok false Mem.empty 0 := by
  rw [validUtf8_stack_path (A := m1Alloc) (E := validUtf8NonzeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 65) (m := Mem.empty)
    (by decide) (by decide)]
  simp [validUtf8NonzeroCheck]

theorem witness_validUtf8_stack_445_zero :
    validUtf8Total 445 = 512 ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8AsciiBytes 445
          Mem.empty =
        .ok true Mem.empty 0 := by
  have htail : utf8TailCompleteModel validUtf8AsciiBytes 445 = true := by
    decide
  refine ⟨by decide, ?_⟩
  rw [validUtf8_stack_path (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 445) (m := Mem.empty)
    (by decide) (by decide)]
  simp [validUtf8ZeroCheck, htail]

theorem witness_validUtf8_stack_445_nonzero :
    validUtf8Source m1Alloc validUtf8NonzeroCheck validUtf8AsciiBytes 445
        Mem.empty =
      .ok false Mem.empty 0 := by
  rw [validUtf8_stack_path (A := m1Alloc) (E := validUtf8NonzeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 445) (m := Mem.empty)
    (by decide) (by decide)]
  simp [validUtf8NonzeroCheck]

theorem witness_validUtf8_stack_trailing_lead :
    utf8TailCompleteModel validUtf8TrailingLead 65 = false ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8TrailingLead 65
          Mem.empty =
        .ok false Mem.empty 0 := by
  have htail : utf8TailCompleteModel validUtf8TrailingLead 65 = false := by
    decide
  refine ⟨htail, ?_⟩
  rw [validUtf8_stack_path (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8TrailingLead) (n := 65) (m := Mem.empty)
    (by decide) (by decide)]
  simp [validUtf8ZeroCheck, htail]

theorem witness_validUtf8_heap_no_memory :
    validUtf8Source validUtf8NoAlloc validUtf8ZeroCheck
        validUtf8AsciiBytes 446 Mem.empty =
      .noMemory Mem.empty := by
  exact validUtf8_heap_no_memory (A := validUtf8NoAlloc)
    (E := validUtf8ZeroCheck) (pbytes := validUtf8AsciiBytes) (n := 446)
    (m := Mem.empty) (by decide) (by decide) (by decide) rfl

theorem witness_validUtf8_heap_success_zero :
    let base := validUtf8BaseMem
    let p := validUtf8HeapPtr
    let m1 := validUtf8HeapM1
    validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8AsciiBytes 446 base =
        .ok true (rawFree (validUtf8StageHeap p validUtf8AsciiBytes 446 m1) p) 1 ∧
      (rawFree (validUtf8StageHeap p validUtf8AsciiBytes 446 m1) p).cells
          p.prov.id = none ∧
      (rawFree (validUtf8StageHeap p validUtf8AsciiBytes 446 m1) p).WF ∧
      (rawFree (validUtf8StageHeap p validUtf8AsciiBytes 446 m1) p).cells
          validUtf8BasePtr.prov.id =
        base.cells validUtf8BasePtr.prov.id := by
  have htail : utf8TailCompleteModel validUtf8AsciiBytes 446 = true := by
    decide
  have hh := validUtf8_heap_success (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 446) (m := validUtf8BaseMem)
    (p := validUtf8HeapPtr) (m1 := validUtf8HeapM1)
    m1Alloc_admissible validUtf8BaseMem_wf (by decide) (by decide)
    (by decide) rfl
  obtain ⟨hsrc, _, _, hraw_wf, hraw_kill, _, _, hraw_other_m⟩ := hh
  have hsrc' : validUtf8Source m1Alloc validUtf8ZeroCheck
      validUtf8AsciiBytes 446 validUtf8BaseMem =
      .ok true
        (rawFree (validUtf8StageHeap validUtf8HeapPtr validUtf8AsciiBytes 446
          validUtf8HeapM1) validUtf8HeapPtr) 1 := by
    simpa [validUtf8ZeroCheck, htail] using hsrc
  have hneq : validUtf8BasePtr.prov.id ≠ validUtf8HeapPtr.prov.id := by
    decide
  have hbase : (rawFree (validUtf8StageHeap validUtf8HeapPtr
      validUtf8AsciiBytes 446 validUtf8HeapM1) validUtf8HeapPtr).cells
        validUtf8BasePtr.prov.id =
      validUtf8BaseMem.cells validUtf8BasePtr.prov.id :=
    hraw_other_m validUtf8BasePtr.prov.id hneq
  exact ⟨hsrc', hraw_kill, hraw_wf, hbase⟩

theorem witness_validUtf8_heap_success_nonzero :
    let base := validUtf8BaseMem
    let p := validUtf8HeapPtr
    let m1 := validUtf8HeapM1
    validUtf8Source m1Alloc validUtf8NonzeroCheck validUtf8AsciiBytes 446
        base =
        .ok false
          (rawFree (validUtf8StageHeap p validUtf8AsciiBytes 446 m1) p) 1 ∧
      (rawFree (validUtf8StageHeap p validUtf8AsciiBytes 446 m1) p).cells
        p.prov.id = none := by
  have hh := validUtf8_heap_success (A := m1Alloc) (E := validUtf8NonzeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 446) (m := validUtf8BaseMem)
    (p := validUtf8HeapPtr) (m1 := validUtf8HeapM1)
    m1Alloc_admissible validUtf8BaseMem_wf (by decide) (by decide)
    (by decide) rfl
  obtain ⟨hsrc, _, _, _, hraw_kill, _, _, _⟩ := hh
  have hsrc' : validUtf8Source m1Alloc validUtf8NonzeroCheck
      validUtf8AsciiBytes 446 validUtf8BaseMem =
      .ok false
        (rawFree (validUtf8StageHeap validUtf8HeapPtr validUtf8AsciiBytes 446
          validUtf8HeapM1) validUtf8HeapPtr) 1 := by
    simpa [validUtf8NonzeroCheck] using hsrc
  exact ⟨hsrc', hraw_kill⟩

/-- Stack nonconstant-window witness at `n = 65`: the offset oracle inspecting
negative prefix, body and suffix offsets accepts the shifted stack window and
the source returns `true`. -/
theorem witness_validUtf8_stack_window_oracle :
    validUtf8WindowOffsetOracle.check
        (validUtf8WindowView (validUtf8StackRaw validUtf8AsciiBytes 65)) 65 = 0 ∧
      validUtf8Source m1Alloc validUtf8WindowOffsetOracle
          validUtf8AsciiBytes 65 Mem.empty =
        .ok true Mem.empty 0 := by
  have hcheck : validUtf8WindowOffsetOracle.check
      (validUtf8WindowView (validUtf8StackRaw validUtf8AsciiBytes 65)) 65 = 0 :=
    validUtf8WindowOffsetOracle_eq_zero _ 65
      (fun k h1 h2 => validUtf8_stack_window validUtf8AsciiBytes 65 h1 h2)
  have htail : utf8TailCompleteModel validUtf8AsciiBytes 65 = true := by
    decide
  refine ⟨hcheck, ?_⟩
  rw [validUtf8_stack_path (A := m1Alloc) (E := validUtf8WindowOffsetOracle)
    (pbytes := validUtf8AsciiBytes) (n := 65) (m := Mem.empty)
    (by decide) (by decide)]
  simp [hcheck, htail]

/-- Heap nonconstant-window witness at `n = 446`: the offset oracle accepts
the shifted heap window and the source returns `true` after freeing the cell. -/
theorem witness_validUtf8_heap_window_oracle :
    validUtf8WindowOffsetOracle.check
        (validUtf8WindowView (validUtf8HeapRaw validUtf8HeapPtr
          validUtf8AsciiBytes 446 validUtf8HeapM1)) 446 = 0 ∧
      validUtf8Source m1Alloc validUtf8WindowOffsetOracle
          validUtf8AsciiBytes 446 validUtf8BaseMem =
        .ok true
          (rawFree (validUtf8StageHeap validUtf8HeapPtr validUtf8AsciiBytes 446
            validUtf8HeapM1) validUtf8HeapPtr) 1 := by
  have hcheck : validUtf8WindowOffsetOracle.check
      (validUtf8WindowView (validUtf8HeapRaw validUtf8HeapPtr
        validUtf8AsciiBytes 446 validUtf8HeapM1)) 446 = 0 :=
    validUtf8WindowOffsetOracle_eq_zero _ 446
      (fun k h1 h2 => validUtf8_heap_window validUtf8HeapPtr
        validUtf8AsciiBytes 446 validUtf8HeapM1 h1 h2)
  have htail : utf8TailCompleteModel validUtf8AsciiBytes 446 = true := by
    decide
  have hh := validUtf8_heap_success (A := m1Alloc)
    (E := validUtf8WindowOffsetOracle)
    (pbytes := validUtf8AsciiBytes) (n := 446) (m := validUtf8BaseMem)
    (p := validUtf8HeapPtr) (m1 := validUtf8HeapM1)
    m1Alloc_admissible validUtf8BaseMem_wf (by decide) (by decide)
    (by decide) rfl
  obtain ⟨hsrc, _, _, _, _, _, _, _⟩ := hh
  refine ⟨hcheck, ?_⟩
  simpa [hcheck, htail] using hsrc

/-- The offset oracle rejects a window that carries nonzero bytes in the
negative prefix offsets `-3..-1`, witnessing that the negative-offset check is
live. -/
theorem witness_validUtf8_window_oracle_rejects_prefix :
    validUtf8WindowOffsetOracle.check (fun _ => 0x41) 65 = 1 := by
  decide

/-- The offset oracle rejects an all-zero window at body offset `0`, witnessing
that the shifted body offset check is live. -/
theorem witness_validUtf8_window_oracle_rejects_zero :
    validUtf8WindowOffsetOracle.check (fun _ => 0) 65 = 1 := by
  decide

/-- The exact overflow boundary `n = 2^64 - 67` has total `2^64` and takes the
explicit overflow/UB outcome with memory unchanged. -/
theorem witness_validUtf8_overflow_boundary :
    validUtf8Total (2 ^ 64 - 67) = 2 ^ 64 ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8AsciiBytes
        (2 ^ 64 - 67) Mem.empty = .overflow Mem.empty := by
  have htot := validUtf8Total_overflow_boundary
  have hle : 2 ^ 64 ≤ validUtf8Total (2 ^ 64 - 67) := by
    rw [htot]
    omega
  have hn : (2 ^ 64 - 67) < 2 ^ 64 := by decide
  refine ⟨htot, ?_⟩
  exact validUtf8_total_overflow (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 2 ^ 64 - 67) (m := Mem.empty)
    hn hle

/-- The top u64 input `n = 2^64 - 1` has total at least `2^64` and takes the
explicit overflow/UB outcome with memory unchanged. -/
theorem witness_validUtf8_overflow_top :
    2 ^ 64 ≤ validUtf8Total (2 ^ 64 - 1) ∧
      validUtf8Source m1Alloc validUtf8ZeroCheck validUtf8AsciiBytes
        (2 ^ 64 - 1) Mem.empty = .overflow Mem.empty := by
  have htot : validUtf8Total (2 ^ 64 - 1) = 2 ^ 64 + 66 := by decide
  have hle : 2 ^ 64 ≤ validUtf8Total (2 ^ 64 - 1) := by
    rw [htot]
    omega
  have hn : (2 ^ 64 - 1) < 2 ^ 64 := by decide
  refine ⟨hle, ?_⟩
  exact validUtf8_total_overflow (A := m1Alloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 2 ^ 64 - 1) (m := Mem.empty)
    hn hle

/-- The largest non-overflow input `n = 2^64 - 68` has total `2^64 - 1` and
takes the heap allocation-failure path, guarding the overflow boundary from an
off-by-one that would absorb it. -/
theorem witness_validUtf8_max_total_no_overflow :
    validUtf8Total (2 ^ 64 - 68) < 2 ^ 64 ∧
      validUtf8Source validUtf8NoAlloc validUtf8ZeroCheck
        validUtf8AsciiBytes (2 ^ 64 - 68) Mem.empty = .noMemory Mem.empty := by
  have htot := validUtf8Total_max_no_overflow
  have hlt : validUtf8Total (2 ^ 64 - 68) < 2 ^ 64 := by
    rw [htot]
    decide
  have hlarge : 512 < validUtf8Total (2 ^ 64 - 68) := by
    rw [htot]
    decide
  refine ⟨hlt, ?_⟩
  exact validUtf8_heap_no_memory (A := validUtf8NoAlloc) (E := validUtf8ZeroCheck)
    (pbytes := validUtf8AsciiBytes) (n := 2 ^ 64 - 68) (m := Mem.empty)
    (by decide) hlt hlarge rfl

#print axioms validUtf8Total_max_no_overflow
#print axioms validUtf8Total_overflow_boundary
#print axioms validUtf8_u64_partition
#print axioms validUtf8_total_overflow
#print axioms validUtf8_window_body_eq_doc
#print axioms utf8TailCompleteModel_read_congr
#print axioms validUtf8_staged_tail_model_eq
#print axioms validUtf8_stack_tail_model_eq
#print axioms validUtf8_heap_tail_model_eq
#print axioms validUtf8_source_pin
#print axioms validUtf8BaseMem_wf
#print axioms validUtf8StagedByte_prefix
#print axioms validUtf8StagedByte_body
#print axioms validUtf8StagedByte_suffix
#print axioms validUtf8StagedByte_beyond
#print axioms validUtf8StagedCell_gen
#print axioms validUtf8StagedCell_extent
#print axioms validUtf8StagedCell_owner
#print axioms validUtf8StagedCell_refs
#print axioms validUtf8StagedCell_borrows
#print axioms validUtf8StagedCell_bytes_init
#print axioms validUtf8StagedCell_bytes
#print axioms validUtf8StagedCell_init
#print axioms validUtf8StageHeap_eq_setCell
#print axioms validUtf8StackBuf_prefix
#print axioms validUtf8StackBuf_body
#print axioms validUtf8StackBuf_suffix
#print axioms validUtf8StackBuf_bytes_lt
#print axioms validUtf8StackBuf_init_lt
#print axioms validUtf8StackBuf_bytes_init_ge
#print axioms validUtf8_short_path
#print axioms validUtf8_stack_staging_exact
#print axioms validUtf8StackRaw_eq
#print axioms validUtf8HeapRaw_eq
#print axioms validUtf8_staging_check_inputs_exact
#print axioms validUtf8_stack_path
#print axioms validUtf8_stack_matches_closed_tail
#print axioms validUtf8_heap_no_memory
#print axioms validUtf8_heap_success
#print axioms validUtf8_source_branch_complete
#print axioms witness_validUtf8_short_zero
#print axioms witness_validUtf8_short_two_ascii
#print axioms witness_validUtf8_short_two_bad
#print axioms witness_validUtf8_stack_65_zero
#print axioms witness_validUtf8_stack_65_nonzero
#print axioms witness_validUtf8_stack_445_zero
#print axioms witness_validUtf8_stack_445_nonzero
#print axioms witness_validUtf8_stack_trailing_lead
#print axioms witness_validUtf8_heap_no_memory
#print axioms witness_validUtf8_heap_success_zero
#print axioms witness_validUtf8_heap_success_nonzero
#print axioms validUtf8StagedRaw_window_eq_canonical
#print axioms validUtf8_stack_window
#print axioms validUtf8_heap_window
#print axioms validUtf8_check_read_domain
#print axioms validUtf8_stack_check_eq_canonical
#print axioms validUtf8_heap_check_eq_canonical
#print axioms validUtf8CanonicalWindow_ascii_prefix
#print axioms validUtf8CanonicalWindow_ascii_body
#print axioms validUtf8CanonicalWindow_ascii_suffix
#print axioms validUtf8WindowOffsetOracle_eq_zero
#print axioms witness_validUtf8_stack_window_oracle
#print axioms witness_validUtf8_heap_window_oracle
#print axioms witness_validUtf8_window_oracle_rejects_prefix
#print axioms witness_validUtf8_window_oracle_rejects_zero
#print axioms witness_validUtf8_overflow_boundary
#print axioms witness_validUtf8_overflow_top
#print axioms witness_validUtf8_max_total_no_overflow
#print axioms validUtf8WindowOffsetOracle

end Zjson.ParserProof.FusedRefinement
