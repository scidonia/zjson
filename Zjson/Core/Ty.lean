/-
The admitted core types, the position-relative type requirements, and the
width and byte-size facts consumed downstream.
-/

namespace Zjson.Core

/-- The admitted core types: the scalar and slice types, and the two pointer
forms. `usize` is its own constructor, not definitionally `u64`; both are 64
bits on the pinned x86-64 target. A pointer is one machine word and carries
its element type and constness; whether an element type is admitted is decided
by `Ty.wf`, not by the constructor. -/
inductive Ty where
  | bool
  | u8
  | u32
  | u64
  | usize
  | sliceConstU8
  | sliceU8
  /-- A many-item pointer `[*]T` (`isConst = false`) or `[*]const T`. -/
  | manyPtr (isConst : Bool) (elem : Ty)
  /-- A single-item pointer `*T` (`isConst = false`) or `*const T`. -/
  | ptr (isConst : Bool) (elem : Ty)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A position-relative type requirement: what an expression or declaration
position admits. -/
inductive TyReq where
  | any
  | scalar
  | unsigned
  | slice
  | readableSlice
  | writableSlice
deriving Repr, DecidableEq

/-- Bit width of a type. `bool` is one bit; a slice is a pointer and a length,
128 bits on the pinned x86-64 target. -/
def Ty.bits : Ty → Nat
  | .bool => 1
  | .u8 => 8
  | .u32 => 32
  | .u64 => 64
  | .usize => 64
  | .sliceConstU8 => 128
  | .sliceU8 => 128
  | .manyPtr _ _ => 64
  | .ptr _ _ => 64

/-- Memory byte size of a type, rounded up from its bit width. -/
def Ty.bytes (t : Ty) : Nat := (t.bits + 7) / 8

/-- Largest value representable in a type. Slices and pointers carry no scalar
value. -/
def Ty.maxValue : Ty → Nat
  | .bool => 1
  | .u8 => 255
  | .u32 => 2 ^ 32 - 1
  | .u64 => 2 ^ 64 - 1
  | .usize => 2 ^ 64 - 1
  | .sliceConstU8 => 0
  | .sliceU8 => 0
  | .manyPtr _ _ => 0
  | .ptr _ _ => 0

/-- Whether a type is a scalar type. -/
def Ty.isScalar : Ty → Bool
  | .bool | .u8 | .u32 | .u64 | .usize => true
  | .sliceConstU8 | .sliceU8 => false
  | .manyPtr _ _ | .ptr _ _ => false

/-- Whether a type is a slice type. Pointers are not slices. -/
def Ty.isSlice : Ty → Bool
  | .sliceConstU8 | .sliceU8 => true
  | _ => false

/-- Whether a type is one of the unsigned integer types. -/
def Ty.isUnsigned : Ty → Bool
  | .u8 | .u32 | .u64 | .usize => true
  | .bool | .sliceConstU8 | .sliceU8 => false
  | .manyPtr _ _ | .ptr _ _ => false

/-- Whether a type is a pointer type, many-item or single-item. -/
def Ty.isPointer : Ty → Bool
  | .manyPtr _ _ | .ptr _ _ => true
  | _ => false

/-- Whether a type is a many-item pointer. -/
def Ty.isManyPtr : Ty → Bool
  | .manyPtr _ _ => true
  | _ => false

/-- The element type of a pointer, if the type is a pointer. -/
def Ty.ptrElem? : Ty → Option Ty
  | .manyPtr _ e => some e
  | .ptr _ e => some e
  | _ => none

/-- The constness of a pointer, if the type is a pointer. -/
def Ty.ptrConst? : Ty → Option Bool
  | .manyPtr c _ => some c
  | .ptr c _ => some c
  | _ => none

/-- Whether a type is a single-item pointer. -/
def Ty.isSinglePtr : Ty → Bool
  | .ptr _ _ => true
  | _ => false

/-- Whether a type is a readable `[]const u8` or `[]u8`. -/
def Ty.isReadableSlice : Ty → Bool
  | .sliceConstU8 | .sliceU8 => true
  | _ => false

/-- Whether a type is the writable slice `[]u8`. -/
def Ty.isWritableSlice : Ty → Bool
  | .sliceU8 => true
  | _ => false

/-- Decidable well-formedness of a type at a required position. Because `Ty`
is the closed inductive of the admitted types, admission is relative to the
position the type occupies. -/
def Ty.wf (r : TyReq) (t : Ty) : Bool :=
  match r, t with
  | .any, t => t.isScalar || t.isSlice || t.isPointer
  | .scalar, t => t.isScalar
  | .unsigned, t => t.isUnsigned
  | .slice, t => t.isSlice
  | .readableSlice, t => t.isReadableSlice
  | .writableSlice, t => t.isWritableSlice

/-- Width and byte-size facts for the admitted types. -/
@[simp] theorem Ty.bits_u8 : Ty.bits .u8 = 8 := rfl
@[simp] theorem Ty.bytes_u8 : Ty.bytes .u8 = 1 := rfl
@[simp] theorem Ty.bits_u32 : Ty.bits .u32 = 32 := rfl
@[simp] theorem Ty.bytes_u32 : Ty.bytes .u32 = 4 := rfl
@[simp] theorem Ty.bits_u64 : Ty.bits .u64 = 64 := rfl
@[simp] theorem Ty.bytes_u64 : Ty.bytes .u64 = 8 := rfl
@[simp] theorem Ty.bits_usize : Ty.bits .usize = 64 := rfl
@[simp] theorem Ty.bytes_usize : Ty.bytes .usize = 8 := rfl
@[simp] theorem Ty.bits_bool : Ty.bits .bool = 1 := rfl
@[simp] theorem Ty.bytes_bool : Ty.bytes .bool = 1 := rfl
@[simp] theorem Ty.bytes_slice : Ty.bytes .sliceConstU8 = 16 := rfl
@[simp] theorem Ty.bytes_sliceU8 : Ty.bytes .sliceU8 = 16 := rfl

end Zjson.Core
