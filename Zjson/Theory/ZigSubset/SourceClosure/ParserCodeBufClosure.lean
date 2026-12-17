/-
Source-level closure of the shipped parser code-point scratch window
(`python/src/zigolean_fused_ext.zig:465-469`):

* `Parser.codeBuf` asks `Scratch.ensure` for `need * @sizeOf(u32)` bytes,
  propagates a `Fail` reservation failure, casts the returned byte pointer to
  `[*]u32` through `@ptrCast(@alignCast(bytes.ptr))`, and returns the
  `need`-element slice.

`Scratch.ensure` is pinned in `Zjson.MemoryBridge.SourceSlices`
(`python/src/zigolean_dom.zig:199-214`) and modeled by
`Zjson.MemoryBridge.scratchEnsure` with `scratchEnsure_ok_spec`.  The exact
`codeBuf` source slice is pinned below and checked against the working file.
`@sizeOf(u32)` is four bytes; `need ≤ maxUsize / 4` is the defined-domain
precondition for the `usize` product.  The `@alignCast` alignment observation
is exposed as an input rather than silently assuming allocator or inline-frame
alignment, matching the explicit alignment preconditions of
`SourceClosure.StdPointerClosure`.  The characteristic theorem gives the exact
source outcome: `.fail` on a reservation failure, `.ok` with the returned
pointer slot, element length `need`, updated scratch state and memory on an
aligned window, `.alignmentFault` when the cast target is not four-byte
aligned, and `.overflow` outside the defined product domain.  The witnesses
cover inline fit, heap reuse, heap growth, reservation failure, misalignment
and multiplication overflow.
-/
import Zjson.MemoryBridge.LocalAlloc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Core (AllocId)

/-- Exact text of `Parser.codeBuf`
(`python/src/zigolean_fused_ext.zig:465-469`),
sha256 `e07673d3d79f50becc22c0fe17344225aedfefa17955190fbe627b57f68bc01c`. -/
def codeBufFusedSourceText : String :=
  "    fn codeBuf(self: *Parser, need: usize) Fail![]u32 {\n" ++
  "        const bytes = try self.snk.scratch.ensure(need * @sizeOf(u32));\n" ++
  "        const p: [*]u32 = @ptrCast(@alignCast(bytes.ptr));\n" ++
  "        return p[0..need];\n" ++
  "    }\n"

def codeBufFusedSha256 : String :=
  "e07673d3d79f50becc22c0fe17344225aedfefa17955190fbe627b57f68bc01c"

theorem codeBufSource_pin_shape :
    codeBufFusedSha256.length = 64 ∧ codeBufFusedSourceText.length > 0 := by
  decide

/-! The frozen source slice occurs verbatim in the shipped working file. -/
#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  if codeBufFusedSourceText.length == 0 ||
      (src.splitOn codeBufFusedSourceText).length ≤ 1 then
    throw (IO.userError "parser codeBuf source pin missing: Parser.codeBuf")

/-! ## Source model -/

/-- `@sizeOf(u32)`, the byte size of the element type of the returned slice. -/
def codeBufElemSize : Nat := 4

/-- The source outcome of `Parser.codeBuf`: the returned `[]u32` pointer slot
and element length on success, the propagated `Scratch.ensure` failure, the
alignment observation for the `@alignCast` target, or the domain failure for
the `usize` product. -/
inductive CodeBufOutcome where
  | ok (slot : Option Ptr) (len : Nat) (state : ScratchState) (mem : Mem)
  | fail (mem : Mem)
  | alignmentFault
  | overflow

/-- Whether the `@alignCast` target pointer is four-byte aligned.  The inline
frame buffer's alignment is supplied by its declaration (`align(8)`); a heap
pointer's address is supplied by the platform allocator (X5), so both are
explicit inputs rather than consequences of the M1 offset model. -/
def codeBufAligned (inlineAligned : Bool) (addr : Ptr → Nat) :
    Option Ptr → Bool
  | none => inlineAligned
  | some p => decide (addr p % codeBufElemSize = 0)

/-- The source `Parser.codeBuf` body: multiply `need` by `@sizeOf(u32)` in the
defined `usize` domain, call `Scratch.ensure`, propagate its failure, cast the
returned byte pointer to `[*]u32`, and return the `need`-element slice. -/
def codeBufSource (A : AllocOp) (m : Mem) (s : ScratchState)
    (need : Nat) (inlineAligned : Bool) (addr : Ptr → Nat) :
    CodeBufOutcome :=
  if need ≤ maxUsize / codeBufElemSize then
    match scratchEnsure A m s (need * codeBufElemSize) with
    | .fail m' => .fail m'
    | .ok slot s' m' =>
        if codeBufAligned inlineAligned addr slot then
          .ok slot need s' m'
        else .alignmentFault
  else .overflow

/-- The characteristic source outcome: on the defined product domain, the
`try` of `Scratch.ensure` yields its failure unchanged; success yields the
returned pointer slot, length `need`, scratch state and memory when the cast
target is four-byte aligned, and the alignment observation otherwise. -/
theorem codeBufSource_characteristic
    (A : AllocOp) (m : Mem) (s : ScratchState) (need : Nat)
    (inlineAligned : Bool) (addr : Ptr → Nat)
    (hNeed : need ≤ maxUsize / codeBufElemSize) :
    codeBufSource A m s need inlineAligned addr =
      match scratchEnsure A m s (need * codeBufElemSize) with
      | .fail m' => .fail m'
      | .ok slot s' m' =>
          if codeBufAligned inlineAligned addr slot then
            .ok slot need s' m'
          else .alignmentFault := by
  simp only [codeBufSource, if_pos hNeed]

/-- Outside the defined `usize` multiplication domain, the source slice claims
no result; the model records the domain failure. -/
theorem codeBufSource_overflow
    (A : AllocOp) (m : Mem) (s : ScratchState) (need : Nat)
    (inlineAligned : Bool) (addr : Ptr → Nat)
    (hNeed : ¬ need ≤ maxUsize / codeBufElemSize) :
    codeBufSource A m s need inlineAligned addr = .overflow := by
  simp only [codeBufSource, if_neg hNeed]

/-- A propagated `Scratch.ensure` failure leaves memory unchanged. -/
theorem codeBufSource_fail_unchanged {A : AllocOp} {m m' : Mem}
    {s : ScratchState} {need : Nat} {inlineAligned : Bool}
    {addr : Ptr → Nat}
    (h : codeBufSource A m s need inlineAligned addr = .fail m') :
    m' = m := by
  unfold codeBufSource at h
  by_cases hNeed : need ≤ maxUsize / codeBufElemSize
  · rw [if_pos hNeed] at h
    cases he : scratchEnsure A m s (need * codeBufElemSize) with
    | fail m1 =>
        simp only [he] at h
        injection h with hm
        rw [← hm]
        exact scratchEnsure_fail_unchanged he
    | ok slot s1 m1 =>
        simp only [he] at h
        by_cases ha : codeBufAligned inlineAligned addr slot = true
        · rw [if_pos ha] at h
          cases h
        · rw [if_neg ha] at h
          cases h
  · rw [if_neg hNeed] at h
    cases h

/-- An `.ok` outcome names its `Scratch.ensure` success and aligned cast
target. -/
theorem codeBufSource_ok_cases {A : AllocOp} {m m' : Mem}
    {s s' : ScratchState} {slot : Option Ptr} {need len : Nat}
    {inlineAligned : Bool} {addr : Ptr → Nat}
    (h : codeBufSource A m s need inlineAligned addr =
      .ok slot len s' m') :
    len = need ∧
      scratchEnsure A m s (need * codeBufElemSize) = .ok slot s' m' ∧
      codeBufAligned inlineAligned addr slot = true := by
  unfold codeBufSource at h
  by_cases hNeed : need ≤ maxUsize / codeBufElemSize
  · rw [if_pos hNeed] at h
    cases he : scratchEnsure A m s (need * codeBufElemSize) with
    | fail m1 =>
        simp only [he] at h
        cases h
    | ok slot1 s1 m1 =>
        simp only [he] at h
        by_cases ha : codeBufAligned inlineAligned addr slot1 = true
        · rw [if_pos ha] at h
          injection h with hslot hlen hstate hmem
          refine ⟨hlen.symm, ?_, ?_⟩
          · simpa [hslot, hstate, hmem] using he
          · simpa [hslot] using ha
        · rw [if_neg ha] at h
          cases h
  · rw [if_neg hNeed] at h
    cases h

/-- Successful `Parser.codeBuf` over a well-formed scratch and admissible local
allocator preserves memory and scratch well-formedness and yields the exact
slice and allocation facts of `Scratch.ensure`: either the inline window is
reused, or the heap pointer is aligned, width-one, writable, unborrowed,
backed by a live zero-reference `.zig` cell of extent `s'.cap`, and either
reuses the resident allocation or installs a fresh cell and frees the old one
while framing every unrelated cell. -/
theorem codeBufSource_ok_spec {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {s s' : ScratchState} {slot : Option Ptr}
    {need len : Nat} {inlineAligned : Bool} {addr : Ptr → Nat}
    (hwf : m.WF) (hswf : s.WF m)
    (h : codeBufSource A m s need inlineAligned addr =
      .ok slot len s' m') :
    len = need ∧ m'.WF ∧ s'.WF m' ∧
      codeBufAligned inlineAligned addr slot = true ∧
      ((slot = none ∧ s.ptr = none ∧ s' = s ∧ m' = m ∧
          need * codeBufElemSize ≤ scratchInlineCap) ∨
       (∃ p : Ptr,
          slot = some p ∧ s' = ⟨some p, s'.cap⟩ ∧
          need * codeBufElemSize ≤ s'.cap ∧ s'.cap ≤ maxUsize ∧
          p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧
          p.borrowed = false ∧
          (∃ c : Cell, m'.cells p.prov.id = some c ∧
            c.gen = p.prov.gen ∧ c.owner = .zig ∧
            c.extent = s'.cap ∧ c.refs = 0 ∧ c.borrows = 0) ∧
          ((s.ptr = some p ∧ s' = s ∧ m' = m) ∨
           (s.ptr ≠ some p ∧
             match s.ptr with
             | none => ∀ id : AllocId, id ≠ p.prov.id →
                 m'.cells id = m.cells id
             | some old =>
                 old.prov.id ≠ p.prov.id ∧ m'.cells old.prov.id = none ∧
                 ∀ id : AllocId, id ≠ old.prov.id → id ≠ p.prov.id →
                   m'.cells id = m.cells id)))) := by
  obtain ⟨hlen, he, halign⟩ := codeBufSource_ok_cases h
  obtain ⟨hwf', hswf', hcases⟩ := scratchEnsure_ok_spec hA hwf hswf he
  refine ⟨hlen, hwf', hswf', halign, ?_⟩
  rcases hcases with ⟨hnone, hsptr, hs's, hm'm, hcap⟩ |
    ⟨p, hslot, hs's, hcap, hmax, hcell, hreuse⟩
  · exact Or.inl ⟨hnone, hsptr, hs's, hm'm, hcap⟩
  · have hptr : s'.ptr = some p := by
      rw [hs's]
    have hwfSome := ScratchState.WF_some hswf' hptr
    obtain ⟨_, _, hoff, hwid, hcon, hbor, _⟩ := hwfSome
    exact Or.inr ⟨p, hslot, hs's, hcap, hmax, hoff, hwid, hcon, hbor,
      hcell, hreuse⟩

/-! ## Non-vacuity witnesses -/

/-- An allocator that never reserves, to witness the propagated `Fail`. -/
def codeBufNoAlloc : AllocOp :=
  { alloc := fun _ _ => none }

/-- A zero address for every pointer, witnessing an aligned cast. -/
def codeBufZeroAddr : Ptr → Nat := fun _ => 0

/-- An address one past a four-byte boundary, witnessing the alignment
observation. -/
def codeBufMisalignedAddr : Ptr → Nat := fun _ => 1

private def codeBufSamplePtr : Ptr := ⟨⟨0, 0⟩, 0, 1, false, false⟩

private def codeBufSampleScratch : ScratchState :=
  ⟨some codeBufSamplePtr, 512⟩

private theorem growCapAux_codeBuf_grow :
    growCapAux 261 256 260 = some 512 := by
  decide

/-- A `16`-element window fits the inline frame buffer: no allocation and the
empty scratch state is unchanged. -/
theorem witness_codeBuf_inline :
    codeBufSource m1Alloc Mem.empty ScratchState.empty 16 true codeBufZeroAddr =
      .ok none 16 ScratchState.empty Mem.empty := by
  rw [codeBufSource_characteristic _ _ _ 16 true codeBufZeroAddr (by decide)]
  have he : scratchEnsure m1Alloc Mem.empty ScratchState.empty
      (16 * codeBufElemSize) =
      .ok none ScratchState.empty Mem.empty := by
    unfold scratchEnsure
    simp [codeBufElemSize, ScratchState.empty, ScratchState.residentCap,
      scratchInlineCap]
  rw [he]
  simp [codeBufAligned]

/-- A heap-resident window of `65` elements reuses the resident scratch buffer
at the aligned arena address and returns its `u32` pointer slot. -/
theorem witness_codeBuf_heap_aligned :
    codeBufSource m1Alloc Mem.empty codeBufSampleScratch 65 true
        codeBufZeroAddr =
      .ok (some codeBufSamplePtr) 65 codeBufSampleScratch Mem.empty := by
  rw [codeBufSource_characteristic _ _ _ 65 true codeBufZeroAddr (by decide)]
  have he : scratchEnsure m1Alloc Mem.empty codeBufSampleScratch
      (65 * codeBufElemSize) =
      .ok (some codeBufSamplePtr) codeBufSampleScratch Mem.empty := by
    unfold scratchEnsure
    simp [codeBufElemSize, codeBufSampleScratch, codeBufSamplePtr,
      ScratchState.residentCap]
  rw [he]
  simp [codeBufAligned, codeBufZeroAddr, codeBufSamplePtr]

/-- A `65`-element window exceeds the inline frame capacity and allocates a
`512`-byte scratch buffer through the admissible local allocator. -/
theorem witness_codeBuf_heap_growth :
    let pm := Mem.alloc Mem.empty 512 .zig
    codeBufSource m1Alloc Mem.empty ScratchState.empty 65 true
        codeBufZeroAddr =
      .ok (some pm.1) 65 ⟨some pm.1, 512⟩ pm.2 := by
  dsimp only
  rw [codeBufSource_characteristic _ _ _ 65 true codeBufZeroAddr (by decide)]
  have he : scratchEnsure m1Alloc Mem.empty ScratchState.empty
      (65 * codeBufElemSize) =
      .ok (some (Mem.alloc Mem.empty 512 .zig).1)
        ⟨some (Mem.alloc Mem.empty 512 .zig).1, 512⟩
        (Mem.alloc Mem.empty 512 .zig).2 := by
    unfold scratchEnsure
    simp [codeBufElemSize, ScratchState.empty, ScratchState.residentCap,
      scratchInlineCap, growCapAux_codeBuf_grow, m1Alloc]
  rw [he]
  simp [codeBufAligned, codeBufZeroAddr]

/-- A reservation failure propagates as `Fail` and leaves memory unchanged,
even on the growth path above the inline frame capacity. -/
theorem witness_codeBuf_no_memory :
    codeBufSource codeBufNoAlloc Mem.empty ScratchState.empty 65 true
        codeBufZeroAddr = .fail Mem.empty := by
  rw [codeBufSource_characteristic _ _ _ 65 true codeBufZeroAddr (by decide)]
  have he : scratchEnsure codeBufNoAlloc Mem.empty ScratchState.empty
      (65 * codeBufElemSize) = .fail Mem.empty := by
    unfold scratchEnsure
    simp [codeBufElemSize, ScratchState.empty, ScratchState.residentCap,
      scratchInlineCap, growCapAux_codeBuf_grow, codeBufNoAlloc]
  rw [he]

/-- A misaligned cast target is recorded rather than silently treated as a
valid `[*]u32` window. -/
theorem witness_codeBuf_alignment_fault :
    codeBufSource m1Alloc Mem.empty codeBufSampleScratch 65 true
        codeBufMisalignedAddr = .alignmentFault := by
  rw [codeBufSource_characteristic _ _ _ 65 true codeBufMisalignedAddr
    (by decide)]
  have he : scratchEnsure m1Alloc Mem.empty codeBufSampleScratch
      (65 * codeBufElemSize) =
      .ok (some codeBufSamplePtr) codeBufSampleScratch Mem.empty := by
    unfold scratchEnsure
    simp [codeBufElemSize, codeBufSampleScratch, codeBufSamplePtr,
      ScratchState.residentCap]
  rw [he]
  simp [codeBufAligned, codeBufMisalignedAddr, codeBufSamplePtr,
    codeBufElemSize]

/-- A request beyond `maxUsize / @sizeOf(u32)` is recorded outside the defined
`usize` multiplication domain. -/
theorem witness_codeBuf_overflow :
    codeBufSource m1Alloc Mem.empty ScratchState.empty
        (maxUsize / codeBufElemSize + 1) true codeBufZeroAddr =
      .overflow := by
  apply codeBufSource_overflow
  exact Nat.not_succ_le_self _

end Zjson.Theory.ZigSubset.SourceClosure
