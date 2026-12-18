/-
Memory access for the subset, over the existing `Zjson.Semantics.Model`
heap, allocation, slice, and pointer model.

The model's `Slice` and `PtrDesc` are byte-oriented. A subset value pairs its
descriptor with a logical element `Ty`; `scale` is the only place element width
enters, and every access routes through the model's checked byte reads and
writes. Loads and stores are little-endian. Representable pointer-valued
elements and optional pointers are packed into a 32.32 allocation/offset
address for field slots; one-level plain-struct field values are read and
written through the field helpers with their supplied layout table, and
unmodeled element types (including error unions and nested aggregates) are
refused with `unsupportedLayout` rather than approximated.
-/

import Zjson.Semantics.Model.Basic
import Zjson.Theory.ZigSubset.Values

namespace Zjson.Theory.ZigSubset

open Zjson.Core (SliceDesc PtrDesc)
open Zjson.Semantics.Model

/-- A checked access failure: a model memory fault, or an element type the
subset does not model in memory. -/
inductive AccessFault where
  | mem (f : MemFault)
  | unsupportedLayout
  | overlap
  | lengthMismatch
deriving Repr, DecidableEq

/-! ## Byte assembly over slices -/

namespace SliceOps

/-- Read one byte through the model's checked slice read. -/
def byteAt? (s : Slice) (h : Heap) (k : Nat) : Except AccessFault UInt8 :=
  match Slice.read? s h k with
  | .ok b => .ok b
  | .error f => .error (.mem f)

/-- The little-endian natural of `n` bytes at byte index `base`. The range is
checked against the slice's byte length first. -/
def readNatAux (s : Slice) (h : Heap) (base n k : Nat) : Except AccessFault Nat :=
  if k < n then
    match byteAt? s h (base + k) with
    | .ok b =>
        match readNatAux s h base n (k + 1) with
        | .ok rest => .ok (Nat.shiftLeft b.toNat (8 * k) ||| rest)
        | .error f => .error f
    | .error f => .error f
  else .ok 0
termination_by n - k

def readNat? (s : Slice) (h : Heap) (base n : Nat) : Except AccessFault Nat :=
  if base + n ≤ s.length then readNatAux s h base n 0
  else .error (.mem .outOfBounds)

/-- Write the low `n` bytes of `v` at byte index `base`, left to right. Every
written byte is initialized by `Slice.write?`. -/
def writeNatAux (s : Slice) (h : Heap) (base v n k : Nat) : Except AccessFault Heap :=
  if k < n then
    match Slice.write? s h (base + k) (UInt8.ofNat (Nat.shiftRight v (8 * k))) with
    | .ok h' => writeNatAux s h' base v n (k + 1)
    | .error f => .error (.mem f)
  else .ok h
termination_by n - k

def writeNat? (s : Slice) (h : Heap) (base v n : Nat) : Except AccessFault Heap :=
  if base + n ≤ s.length then writeNatAux s h base v n 0
  else .error (.mem .outOfBounds)

/-- The number of elements a slice descriptor holds at `elem`, or `none` for a
zero-byte or unmodeled element type. -/
def elemCount? (d : SliceDesc) (elem : Ty) : Option Nat :=
  match elem.byteSize? with
  | some 0 => none
  | some sz => some (d.length / sz)
  | none => none

/-- Read element `i` at `elem`. The slice's `length` is a byte length; the
element count is `length / elem.byteSize`. -/
def readElem? (s : Slice) (elem : Ty) (h : Heap) (i : Nat) : Except AccessFault Val :=
  if ptrFieldOK elem then .error .unsupportedLayout else
  match elem.byteSize? with
  | some 0 => .error .unsupportedLayout
  | some sz =>
      if i * sz + sz ≤ s.length then
        match readNat? s h (i * sz) sz with
        | .ok n =>
            match Val.ofIntAt? elem n with
            | some v => .ok v
            | none => .error .unsupportedLayout
        | .error f => .error f
      else .error (.mem .outOfBounds)
  | none => .error .unsupportedLayout

/-- Write element `i` at `elem`, requiring a writable view and an in-range
integer representation. -/
def writeElem? (s : Slice) (elem : Ty) (h : Heap) (i : Nat) (v : Val) :
    Except AccessFault Heap :=
  if s.writable then
    if ptrFieldOK elem then .error .unsupportedLayout else
    match elem.byteSize?, v.asNat? with
    | some 0, _ => .error .unsupportedLayout
    | some sz, some n =>
        match elem.maxValue? with
        | some m =>
            if n ≤ m && i * sz + sz ≤ s.length then writeNat? s h (i * sz) n sz
            else if n > m then .error .unsupportedLayout else .error (.mem .outOfBounds)
        | none => .error .unsupportedLayout
    | _, _ => .error .unsupportedLayout
  else .error (.mem .readOnlyWrite)

/-- Fill `len` bytes starting at `base` with repeated little-endian copies of
the low `sz` bytes of `n`, initializing each written byte and preserving all
other bytes and initialization bits. The caller checks that `0 < sz` and
`len % sz = 0`. -/
def fillAlloc (a : Alloc) (base len n sz : Nat) : Alloc :=
  { a with
    bytes := fun x =>
      if base ≤ x ∧ x < base + len then
        UInt8.ofNat (Nat.shiftRight n (8 * ((x - base) % sz)))
      else a.bytes x,
    init := fun x =>
      if base ≤ x ∧ x < base + len then true else a.init x }

/-- Copy `len` bytes from `sa` at `srcBase` to `da` at `dstBase`,
initializing the destination range and preserving all other destination bytes
and initialization bits. The caller checks source liveness, bounds, and
initialization. -/
def copyAlloc (da sa : Alloc) (dstBase srcBase len : Nat) : Alloc :=
  { da with
    bytes := fun x =>
      if dstBase ≤ x ∧ x < dstBase + len then
        sa.bytes (srcBase + (x - dstBase))
      else da.bytes x,
    init := fun x =>
      if dstBase ≤ x ∧ x < dstBase + len then true else da.init x }

/-- Fill a writable slice with a repeating element value. Fault order: slice
bounds, writability, then a modeled positive-width element range with a whole
number of elements and an in-range value. -/
def memset? (s : Slice) (elem : Ty) (h : Heap) (v : Val) :
    Except AccessFault Heap :=
  match s.boundsFault? h with
  | some f => .error (.mem f)
  | none =>
      if !s.writable then .error (.mem .readOnlyWrite)
      else
        match elem.byteSize?, elem.maxValue?, v.asNat? with
        | some sz, some m, some n =>
            if decide (0 < sz ∧ s.length % sz = 0 ∧ n ≤ m) then
              match h.lookup s.alloc with
              | some a => .ok (h.setAlloc s.alloc (fillAlloc a s.offset s.length n sz))
              | none => .error (.mem .deadAllocation)
            else .error .unsupportedLayout
        | _, _, _ => .error .unsupportedLayout

/-- Copy a source slice into a disjoint writable destination slice of the same
byte length. Fault order: destination bounds, source bounds, destination
writability, length equality, disjointness, modeled element shape, then source
liveness and initialization; the heap is replaced only after every check
succeeds. -/
def memcpy? (dst src : Slice) (elem : Ty) (h : Heap) :
    Except AccessFault Heap :=
  match dst.boundsFault? h with
  | some f => .error (.mem f)
  | none =>
      match src.boundsFault? h with
      | some f => .error (.mem f)
      | none =>
          if !dst.writable then .error (.mem .readOnlyWrite)
          else if dst.length ≠ src.length then .error .lengthMismatch
          else if !Slice.disjoint dst src then .error .overlap
          else
            match elem.byteSize? with
            | none => .error .unsupportedLayout
            | some sz =>
                if decide (0 < sz ∧ dst.length % sz = 0) then
                  match h.lookup src.alloc with
                  | none => .error (.mem .deadAllocation)
                  | some sa =>
                      match Ptr.uninit? sa src.offset src.length with
                      | some f => .error (.mem f)
                      | none =>
                          match h.lookup dst.alloc with
                          | some da =>
                              .ok (h.setAlloc dst.alloc
                                (copyAlloc da sa dst.offset src.offset src.length))
                          | none => .error (.mem .deadAllocation)
                else .error .unsupportedLayout

end SliceOps

/-! ## Pointer helpers -/

namespace PtrOps

/-- The byte address of element `i`. -/
def scale (p : PtrDesc) (i : Nat) : Nat := p.offset + i * p.elem.bytes

/-- Pointer addition by `n` elements, checking that the byte offset stays within
the pinned `usize` range. -/
def add? (p : PtrDesc) (n : Nat) : Option PtrDesc :=
  let off := p.offset + n * p.elem.bytes
  if off ≤ SliceDesc.maxUsize then some { p with offset := off } else none

/-- Pointer subtraction by `n` elements, checking underflow and the pinned
`usize` range. -/
def sub? (p : PtrDesc) (n : Nat) : Option PtrDesc :=
  let d := n * p.elem.bytes
  if d ≤ p.offset then
    let off := p.offset - d
    if off ≤ SliceDesc.maxUsize then some { p with offset := off } else none
  else none

/-- Slice a many-item pointer from element `lo` up to element `hi`, using the
logical element type's byte size. The element width must match the descriptor's
byte width, `hi < lo` is an out-of-bounds range, and the exclusive end offset
must fit the pinned `usize` range. The result is read-only exactly when the
pointer is const. -/
def subslice? (d : PtrDesc) (elem : Ty) (lo hi : Nat) :
    Except AccessFault SliceDesc :=
  match elem.byteSize? with
  | none => .error .unsupportedLayout
  | some sz =>
      if sz ≠ d.elem.bytes then .error .unsupportedLayout
      else if hi < lo then .error (.mem .outOfBounds)
      else if d.offset + hi * sz ≤ SliceDesc.maxUsize then
        .ok ⟨d.alloc, d.offset + lo * sz, (hi - lo) * sz,
              if d.isConst then .readOnly else .writable⟩
      else .error (.mem .outOfBounds)

/-- View a pointer as a slice of `len` bytes. -/
def toSlice? (p : PtrDesc) (len : Nat) : Option Slice :=
  if p.offset + len ≤ SliceDesc.maxUsize then
    some ⟨p.alloc, p.offset, len, if p.isConst then .readOnly else .writable⟩
  else none

/-- Read element `i` of a pointer as a value at `elem`. The element width must
match the descriptor's byte width. -/
def readVal? (p : PtrDesc) (elem : Ty) (h : Heap) (i : Nat) : Except AccessFault Val :=
  match elem.byteSize? with
  | some sz =>
      if sz = p.elem.bytes then
        match Ptr.read? p h i with
        | .ok n =>
            match Val.ofIntAt? elem n with
            | some v => .ok v
            | none => .error .unsupportedLayout
        | .error f => .error (.mem f)
      else .error .unsupportedLayout
  | none => .error .unsupportedLayout

/-- Pack a pointer descriptor's allocation identity and byte offset into a
64-bit address when both fit their 32-bit halves. -/
def ptrAddr? (d : PtrDesc) : Option Nat :=
  if d.alloc < 2 ^ 32 ∧ d.offset < 2 ^ 32 then
    some (d.alloc * 2 ^ 32 + d.offset)
  else none

/-- The in-memory natural representation of a value at `elem`: a raw numeral
for scalar fields, and a packed address for pointer and optional-pointer
fields (optional null is 0, and a present optional is address + 1). -/
def packedAt? (elem : Ty) (v : Val) : Option Nat :=
  match elem with
  | .ptr _ _ =>
      match v with
      | .singlePtr d _ => ptrAddr? d
      | _ => none
  | .manyPtr _ _ | .sentinelPtr _ _ =>
      match v with
      | .manyPtr d _ => ptrAddr? d
      | _ => none
  | .optional e =>
      match e with
      | .ptr _ _ | .manyPtr _ _ | .sentinelPtr _ _ =>
          match v with
          | .opt _ none => some 0
          | .opt _ (some w) => (packedAt? e w).map (fun n => n + 1)
          | _ => none
      | .errorUnion errs _ =>
          match v with
          | .opt ty none => if ty == e then some 0 else none
          | .opt ty (some (.err t n)) =>
              if ty == e && t == e && errs.contains n then some (n + 1) else none
          | _ => none
      | _ => v.asNat?
  | _ => v.asNat?

/-- Write element `i` of a pointer from a value. Constness, bounds, and
initialisation are the model's checks; scalar values must be in range and
pointer-shaped values pack their allocation identity and byte offset. -/
def writeVal? (p : PtrDesc) (elem : Ty) (h : Heap) (i : Nat) (v : Val) :
    Except AccessFault Heap :=
  match elem with
  | .ptr _ _ | .manyPtr _ _ =>
      if ptrFieldOK elem then
        match elem.byteSize?, packedAt? elem v with
        | some sz, some n =>
            if sz = p.elem.bytes then
              if n ≤ 2 ^ 64 - 1 then
                match Ptr.write? p h i n with
                | .ok h' => .ok h'
                | .error f => .error (.mem f)
              else .error .unsupportedLayout
            else .error .unsupportedLayout
        | _, _ => .error .unsupportedLayout
      else .error .unsupportedLayout
  | .optional e =>
      match e with
      | .ptr _ _ | .manyPtr _ _ =>
          if ptrFieldOK elem then
            match elem.byteSize?, packedAt? elem v with
            | some sz, some n =>
                if sz = p.elem.bytes then
                  if n ≤ 2 ^ 64 - 1 then
                    match Ptr.write? p h i n with
                    | .ok h' => .ok h'
                    | .error f => .error (.mem f)
                  else .error .unsupportedLayout
                else .error .unsupportedLayout
            | _, _ => .error .unsupportedLayout
          else .error .unsupportedLayout
      | .errorUnion _ _ =>
          match elem.byteSize?, packedAt? elem v with
          | some sz, some n =>
              if sz = p.elem.bytes then
                if n ≤ 2 ^ 64 - 1 then
                  match Ptr.write? p h i n with
                  | .ok h' => .ok h'
                  | .error f => .error (.mem f)
                else .error .unsupportedLayout
              else .error .unsupportedLayout
          | _, _ => .error .unsupportedLayout
      | _ =>
          match elem.byteSize?, v.asNat? with
          | some sz, some n =>
              if sz = p.elem.bytes then
                match elem.maxValue? with
                | some m =>
                    if n ≤ m then
                      match Ptr.write? p h i n with
                      | .ok h' => .ok h'
                      | .error f => .error (.mem f)
                    else .error .unsupportedLayout
                | none => .error .unsupportedLayout
              else .error .unsupportedLayout
          | _, _ => .error .unsupportedLayout
  | _ =>
      match elem.byteSize?, v.asNat? with
      | some sz, some n =>
          if sz = p.elem.bytes then
            match elem.maxValue? with
            | some m =>
                if n ≤ m then
                  match Ptr.write? p h i n with
                  | .ok h' => .ok h'
                  | .error f => .error (.mem f)
                else .error .unsupportedLayout
            | none => .error .unsupportedLayout
          else .error .unsupportedLayout
      | _, _ => .error .unsupportedLayout

/-- Read `lanes` bytes as a vector value. The pointer's descriptor is viewed
as a byte pointer, so the load addresses the contiguous bytes starting at the
descriptor's offset. Only `@Vector(N, u8)` is modeled. -/
def readVecU8Aux (bp : PtrDesc) (h : Heap) (lanes k : Nat) :
    Except AccessFault (List Val) :=
  if k < lanes then
    match Ptr.read? bp h k with
    | .error f => .error (.mem f)
    | .ok n =>
        match readVecU8Aux bp h lanes (k + 1) with
        | .error f => .error f
        | .ok rest => .ok (.scalar (.int false 8 n) :: rest)
  else .ok []
termination_by lanes - k

def readVec? (p : PtrDesc) (lanes : Nat) (laneTy : Ty) (h : Heap) :
    Except AccessFault Val :=
  match laneTy with
  | .int false 8 =>
      let bp : PtrDesc := { p with elem := Zjson.Core.Ty.u8 }
      match readVecU8Aux bp h lanes 0 with
      | .error f => .error f
      | .ok xs => .ok (.vector laneTy xs)
  | _ => .error .unsupportedLayout

/-- Read one element at a pointer's current offset: vector elements load their
contiguous byte lanes, and all other elements use the checked scalar read. -/
def readElem? (p : PtrDesc) (elem : Ty) (h : Heap) :
    Except AccessFault Val :=
  match elem with
  | .vector lanes laneTy => readVec? p lanes laneTy h
  | _ => readVal? p elem h 0

/-- Read a NUL-terminated byte sequence from a byte pointer. The scan is bounded
by the allocation extent; a missing NUL is `outOfBounds`. -/
def cstring? (p : PtrDesc) (h : Heap) : Except AccessFault (List UInt8) :=
  match h.lookup p.alloc with
  | none => .error (.mem .deadAllocation)
  | some a =>
      let fuel := a.extent
      let rec go (k : Nat) : Except AccessFault (List UInt8) :=
        if k ≥ fuel then .error (.mem .outOfBounds)
        else
          match Ptr.read? p h k with
          | .error f => .error (.mem f)
          | .ok n =>
              if n % 256 = 0 then .ok []
              else
                match go (k + 1) with
                | .ok rest => .ok (UInt8.ofNat (n % 256) :: rest)
                | .error f => .error f
      go 0

end PtrOps

end Zjson.Theory.ZigSubset

/-! ## Ledger lemmas in the model namespaces -/

open Zjson.Core (SliceDesc PtrDesc)
open Zjson.Semantics.Model

namespace Zjson.Semantics.Model.Ptr

/-- A write through a const pointer is the model's read-only fault. -/
theorem write?_const {p : PtrDesc} (hc : p.isConst = true) (h : Heap) (i v : Nat) :
    Ptr.write? p h i v = .error .readOnlyWrite := by
  simp [Ptr.write?, Ptr.writeFault?, hc]

end Zjson.Semantics.Model.Ptr

namespace Zjson.Semantics.Model.Slice

/-- A successful subslicing keeps the allocation identity and computes the
offset, byte length, and mode from the bounds. -/
theorem subslice?_sound {s : Slice} {lo hi : Nat} {s' : Slice}
    (h : Slice.subslice? s lo hi = .ok s') :
    s'.alloc = s.alloc ∧ s'.offset = s.offset + lo ∧
      s'.length = hi - lo ∧ s'.mode = s.mode := by
  unfold Slice.subslice? at h
  split at h
  · cases h
    simp
  · cases h

end Zjson.Semantics.Model.Slice
