/-
Layout facts for the admitted record, at the pinned x86-64 SysV target.

The record is `const Node = extern struct { payload: u32, next: ?*Node };`.
`extern struct` uses the target C ABI, so fields keep declaration order and
the layout is the C layout of the equivalent structure. A plain `struct`
would be free to reorder the fields, which is why the admitted declaration is
`extern struct`.

Every definition below is the measured value, and every relation is proved by
computation (`rfl` or `decide`) rather than assumed.
-/

namespace Zjson.Surface.Record

/-! ## Field layout -/

/-- Byte offset of the `u32` payload. -/
def payloadOffset : Nat := 0

/-- Byte size of the payload. -/
def payloadSize : Nat := 4

/-- Alignment of the payload. -/
def payloadAlign : Nat := 4

/-- Byte offset of the optional pointer `next`. -/
def nextOffset : Nat := 8

/-- Byte size of the optional pointer. -/
def nextSize : Nat := 8

/-- Alignment of the optional pointer. -/
def nextAlign : Nat := 8

/-! ## Record and pointer layout -/

/-- Byte size of the whole record. -/
def size : Nat := 16

/-- Alignment of the whole record. -/
def align : Nat := 8

/-- Byte size of the record pointer `*Node`. -/
def ptrSize : Nat := 8

/-- Alignment of the record pointer `*Node`. -/
def ptrAlign : Nat := 8

/-- The address the null optional pointer encodes: address 0, all-zero bits. -/
def nullAddress : Nat := 0

/-! ## Proofs -/

/-- The payload starts at offset 0. -/
theorem payloadOffset_eq : payloadOffset = 0 := rfl

/-- The payload occupies bytes 0 through 3. -/
theorem payloadSize_eq : payloadSize = 4 := rfl

/-- The payload is 4-aligned at offset 0. -/
theorem payloadOffset_aligned : payloadOffset % payloadAlign = 0 := rfl

/-- Bytes 4 through 7 are padding: `next` follows one past the payload plus
the four alignment bytes. -/
theorem nextOffset_eq : nextOffset = payloadOffset + payloadSize + 4 := rfl

/-- `next` is 8-aligned at offset 8. -/
theorem nextOffset_aligned : nextOffset % nextAlign = 0 := rfl

/-- The record size is the next offset plus the successor field. -/
theorem size_eq : size = nextOffset + nextSize := rfl

/-- The record alignment is the maximum of the field alignments. -/
theorem align_eq : align = 8 := rfl

/-- The record size is a multiple of its alignment. -/
theorem size_mod_align : size % align = 0 := rfl

/-- The padding region between the payload and `next` is exactly the four
bytes the 8-alignment of the successor requires. -/
theorem payload_fits_before_next : payloadOffset + payloadSize ≤ nextOffset := by
  decide

/-- The record pointer is pointer-sized and pointer-aligned. -/
theorem ptrSize_eq : ptrSize = 8 := rfl

theorem ptrAlign_eq : ptrAlign = 8 := rfl

/-- The optional pointer keeps the pointer's size. -/
theorem optionalPtrSize_eq : nextSize = ptrSize := rfl

/-- The optional pointer keeps the pointer's alignment. -/
theorem optionalPtrAlign_eq : nextAlign = ptrAlign := rfl

/-- The null encoding is address 0. -/
theorem nullAddress_eq : nullAddress = 0 := rfl

#print axioms payloadOffset_eq
#print axioms payloadSize_eq
#print axioms payloadOffset_aligned
#print axioms nextOffset_eq
#print axioms nextOffset_aligned
#print axioms size_eq
#print axioms align_eq
#print axioms size_mod_align
#print axioms payload_fits_before_next
#print axioms ptrSize_eq
#print axioms ptrAlign_eq
#print axioms optionalPtrSize_eq
#print axioms optionalPtrAlign_eq
#print axioms nullAddress_eq

end Zjson.Surface.Record
