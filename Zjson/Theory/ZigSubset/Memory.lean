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
