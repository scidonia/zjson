/-
Heap, model, and operational-unfolding facts shared by the source-encoded
parser slices `Parser.skipWs`, `Parser.tailClose`, and the tiny `skipWs`
slice. The Parser and Tiny records are plain structs whose exact field slots
are the externally supplied layout facts in `parserErrorLayout` and
`tinyLayout`; this module supplies their initialized document heaps and the
read and write lemmas those denotations need.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ErrorFlow
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

/-- The shared span assigned to every source-encoded node. -/
def scSpan : Span := ⟨0, 100⟩

/-! ## Document heaps and source models -/

/-- The initialized `n`-byte document allocation at identity 1. -/
def docAlloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n
    bytes := fun j => if j < n then pbytes j else 0
    init := fun j => decide (j < n) }

/-- The 72-byte `Parser` allocation at identity 0: the packed document
pointer (`alloc 1, offset 0`), `n`, and `i0` in the first three eight-byte
slots, zero elsewhere, wholly initialized. -/
def parserDocAlloc (pbytes : Nat → UInt8) (n i0 : Nat) : Alloc :=
  { extent := 72
    bytes := fun j =>
      if j < 8 then UInt8.ofNat (Nat.shiftRight (2 ^ 32) (8 * j))
      else if j < 16 then UInt8.ofNat (Nat.shiftRight n (8 * (j - 8)))
      else if j < 24 then UInt8.ofNat (Nat.shiftRight i0 (8 * (j - 16)))
      else 0
    init := fun j => decide (j < 72) }

/-- The 24-byte `Tiny` allocation at identity 0 with the same first three
field slots, wholly initialized. -/
def tinyDocAlloc (pbytes : Nat → UInt8) (n i0 : Nat) : Alloc :=
  { extent := 24
    bytes := fun j =>
      if j < 8 then UInt8.ofNat (Nat.shiftRight (2 ^ 32) (8 * j))
      else if j < 16 then UInt8.ofNat (Nat.shiftRight n (8 * (j - 8)))
      else if j < 24 then UInt8.ofNat (Nat.shiftRight i0 (8 * (j - 16)))
      else 0
    init := fun j => decide (j < 24) }

/-- A parser-view heap: the initialized `Parser` at identity 0 and its
initialized document at identity 1. -/
def parserDocHeap (pbytes : Nat → UInt8) (n i0 : Nat) : Heap :=
  (Heap.empty.setAlloc 0 (parserDocAlloc pbytes n i0)).setAlloc 1
    (docAlloc pbytes n)

/-- A tiny-view heap: the initialized `Tiny` at identity 0 and its initialized
document at identity 1. -/
def tinyDocHeap (pbytes : Nat → UInt8) (n i0 : Nat) : Heap :=
  (Heap.empty.setAlloc 0 (tinyDocAlloc pbytes n i0)).setAlloc 1
    (docAlloc pbytes n)

def parserDocStartState (pbytes : Nat → UInt8) (n i0 : Nat) : State :=
  { initialState with heap := parserDocHeap pbytes n i0 }

def tinyDocStartState (pbytes : Nat → UInt8) (n i0 : Nat) : State :=
  { initialState with heap := tinyDocHeap pbytes n i0 }

/-- The document many-pointer value decoded from the packed address `2^32`. -/
def docPtrDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u8, isConst := true, many := true }

def docVal : Val := .manyPtr docPtrDesc Ty.u8

/-- Fuel-indexed whitespace scan over the document bytes. -/
def skipWsModelAux (d : Nat → UInt8) (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fm + 1, i =>
      if i < n ∧ Zjson.ParserProof.Core.isWsSpace (d i).toNat
      then skipWsModelAux d n fm (i + 1) else i

def skipWsModel (d : Nat → UInt8) (n : Nat) (i0 : Nat) : Nat :=
  skipWsModelAux d n (n - i0 + 1) i0

def skipWsFuel (n : Nat) : Nat := 256 * (n + 2)

/-- A lower bound on the whitespace fuel. -/
theorem le_skipWsFuel (n c : Nat) (hc : c ≤ 512) : n + c ≤ skipWsFuel n := by
  have h1 : n ≤ 256 * n := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ 256 by decide)
    simpa [Nat.mul_comm] using h
  have h2 : skipWsFuel n = 256 * n + 512 := by
    simp [skipWsFuel, Nat.mul_add]
  omega

/-! ## Heap lookups and byte facts -/

theorem parserDocHeap_lookup0 (pbytes : Nat → UInt8) (n i0 : Nat) :
    (parserDocHeap pbytes n i0).lookup 0 = some (parserDocAlloc pbytes n i0) := by
  simp [parserDocHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

theorem parserDocHeap_lookup1 (pbytes : Nat → UInt8) (n i0 : Nat) :
    (parserDocHeap pbytes n i0).lookup 1 = some (docAlloc pbytes n) := by
  simp [parserDocHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

theorem tinyDocHeap_lookup0 (pbytes : Nat → UInt8) (n i0 : Nat) :
    (tinyDocHeap pbytes n i0).lookup 0 = some (tinyDocAlloc pbytes n i0) := by
  simp [tinyDocHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

theorem tinyDocHeap_lookup1 (pbytes : Nat → UInt8) (n i0 : Nat) :
    (tinyDocHeap pbytes n i0).lookup 1 = some (docAlloc pbytes n) := by
  simp [tinyDocHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

theorem parserDocAlloc_readable (pbytes : Nat → UInt8) (n i0 : Nat)
    (j : Nat) (hj : j < 72) :
    (parserDocAlloc pbytes n i0).readable j = true := by
  simp [parserDocAlloc, Alloc.readable, Alloc.inBounds, hj]

theorem tinyDocAlloc_readable (pbytes : Nat → UInt8) (n i0 : Nat)
    (j : Nat) (hj : j < 24) :
    (tinyDocAlloc pbytes n i0).readable j = true := by
  simp [tinyDocAlloc, Alloc.readable, Alloc.inBounds, hj]

theorem docAlloc_readable (pbytes : Nat → UInt8) (n j : Nat) (hj : j < n) :
    (docAlloc pbytes n).readable j = true := by
  simp [docAlloc, Alloc.readable, Alloc.inBounds, hj]

theorem uninit?_none_of_readable (a : Alloc)
    (hread : ∀ j, j < a.extent → a.readable j = true)
    (base n : Nat) (h : base + n ≤ a.extent) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk : base + k < a.extent := by omega
      simp [Ptr.uninit?, hread (base + k) hk, ih base (by omega)]

theorem parserDocAlloc_uninit (pbytes : Nat → UInt8) (n i0 : Nat)
    (base k : Nat) (h : base + k ≤ 72) :
    Ptr.uninit? (parserDocAlloc pbytes n i0) base k = none :=
  uninit?_none_of_readable _ (parserDocAlloc_readable pbytes n i0) base k h

theorem tinyDocAlloc_uninit (pbytes : Nat → UInt8) (n i0 : Nat)
    (base k : Nat) (h : base + k ≤ 24) :
    Ptr.uninit? (tinyDocAlloc pbytes n i0) base k = none :=
  uninit?_none_of_readable _ (tinyDocAlloc_readable pbytes n i0) base k h

theorem parserDocAlloc_bytesNat_doc (pbytes : Nat → UInt8) (n i0 : Nat) :
    Ptr.bytesNat (parserDocAlloc pbytes n i0) 0 8 = 2 ^ 32 := by
  simp [Ptr.bytesNat, parserDocAlloc, Nat.shiftLeft_eq]

theorem tinyDocAlloc_bytesNat_doc (pbytes : Nat → UInt8) (n i0 : Nat) :
    Ptr.bytesNat (tinyDocAlloc pbytes n i0) 0 8 = 2 ^ 32 := by
  simp [Ptr.bytesNat, tinyDocAlloc, Nat.shiftLeft_eq]

theorem parserDocAlloc_bytesNat_n (pbytes : Nat → UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) :
    Ptr.bytesNat (parserDocAlloc pbytes n i0) 8 8 = n := by
  simp [Ptr.bytesNat, parserDocAlloc, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem tinyDocAlloc_bytesNat_n (pbytes : Nat → UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) :
    Ptr.bytesNat (tinyDocAlloc pbytes n i0) 8 8 = n := by
  simp [Ptr.bytesNat, tinyDocAlloc, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem parserDocAlloc_bytesNat_i (pbytes : Nat → UInt8) (n i0 : Nat)
    (hi : i0 < 2 ^ 64) :
    Ptr.bytesNat (parserDocAlloc pbytes n i0) 16 8 = i0 := by
  simp [Ptr.bytesNat, parserDocAlloc, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem tinyDocAlloc_bytesNat_i (pbytes : Nat → UInt8) (n i0 : Nat)
    (hi : i0 < 2 ^ 64) :
    Ptr.bytesNat (tinyDocAlloc pbytes n i0) 16 8 = i0 := by
  simp [Ptr.bytesNat, tinyDocAlloc, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-! ## Checked read and write lemmas -/

theorem readVal_u64_at (h : Heap) (alloc off val : Nat) (a : Alloc)
    (ic : Bool)
    (hlook : h.lookup alloc = some a)
    (hbound : off + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a off 8 = none)
    (hbytes : Ptr.bytesNat a off 8 = val)
    (hval : val < 2 ^ 64) :
    PtrOps.readVal?
        { alloc := alloc, offset := off, elem := .u64, isConst := ic,
          many := false } Ty.u64 h 0 =
      .ok (.scalar (.int false 64 val)) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := off, elem := .u64, isConst := ic,
      many := false }
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hle : decide (off + 8 ≤ a.extent) = true := decide_eq_true hbound
  have hfault : Ptr.readFault? fd h 0 = none := by
    unfold Ptr.readFault?
    simp [fd, hlook, hcore, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok val := by
    unfold Ptr.read?
    simp [fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? Ty.u64 val =
      some (.scalar (.int false 64 val)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64, hval]
  unfold PtrOps.readVal?
  simp [fd, Ty.u64, Ty.byteSize?, hcore, hread, hof]

theorem readVal_docPtr_at (h : Heap) (alloc off : Nat) (a : Alloc)
    (ic : Bool) (hlook : h.lookup alloc = some a)
    (hbound : off + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a off 8 = none)
    (hbytes : Ptr.bytesNat a off 8 = 2 ^ 32) :
    PtrOps.readVal?
        { alloc := alloc, offset := off,
          elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
          isConst := ic, many := false } (.manyPtr true Ty.u8) h 0 =
      .ok docVal := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := off,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := ic, many := false }
  have hcore : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hle : decide (off + 8 ≤ a.extent) = true := decide_eq_true hbound
  have hfault : Ptr.readFault? fd h 0 = none := by
    unfold Ptr.readFault?
    simp [fd, hlook, hcore, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok (2 ^ 32) := by
    unfold Ptr.read?
    simp [fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? (.manyPtr true Ty.u8) (2 ^ 32) = some docVal := by
    simp [Val.ofIntAt?, Val.decodePackedPtr?, docVal, docPtrDesc, Ty.u8,
      Ty.toCoreTy?]
  unfold PtrOps.readVal?
  simp [fd, Ty.byteSize?, Ty.toCoreTy?, hcore, hread, hof, docVal]

theorem readDocByte (h : Heap) (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n)
    (hlook : h.lookup 1 = some (docAlloc pbytes n)) :
    PtrOps.readVal? docPtrDesc Ty.u8 h i =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hcore : (Zjson.Core.Ty.u8).bytes = 1 := rfl
  have hreadable : (docAlloc pbytes n).readable i = true :=
    docAlloc_readable pbytes n i hi
  have huninit : Ptr.uninit? (docAlloc pbytes n) i 1 = none := by
    simp [Ptr.uninit?, hreadable]
  have hbound : i + 1 ≤ (docAlloc pbytes n).extent := by
    simp [docAlloc]; omega
  have hle : decide (i + 1 ≤ (docAlloc pbytes n).extent) = true :=
    decide_eq_true hbound
  have hfault : Ptr.readFault? docPtrDesc h i = none := by
    unfold Ptr.readFault?
    simp [docPtrDesc, hlook, hcore, hle, huninit]
  have hbytes : Ptr.bytesNat (docAlloc pbytes n) i 1 = (pbytes i).toNat := by
    simp [Ptr.bytesNat, docAlloc, hi]
  have hlook' : h.lookup docPtrDesc.alloc = some (docAlloc pbytes n) := by
    simpa [docPtrDesc] using hlook
  have hread : Ptr.read? docPtrDesc h i = .ok (pbytes i).toNat := by
    unfold Ptr.read?
    rw [hfault]
    rw [hlook']
    simp [docPtrDesc, hbytes]
  have hof : Val.ofIntAt? Ty.u8 (pbytes i).toNat =
      some (.scalar (.int false 8 (pbytes i).toNat)) := by
    have hlt := (pbytes i).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  have hcore' : docPtrDesc.elem.bytes = 1 := rfl
  unfold PtrOps.readVal?
  simp [Ty.u8, Ty.byteSize?, hcore', hread, hof]

theorem evalIndex_docByte (h : Heap) (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n)
    (hlook : h.lookup 1 = some (docAlloc pbytes n)) :
    evalIndex h docVal (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hrv := readDocByte h pbytes n i hi hlook
  simp [evalIndex, Val.asNat?, docVal, hrv, liftAccessExcept]

theorem writeVal_u64_at (h : Heap) (alloc base val : Nat) (a : Alloc)
    (hlook : h.lookup alloc = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := alloc, offset := base, elem := .u64, isConst := false,
          many := false } Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (parserHeapWrite h alloc base val 8) := by
  let fd : PtrDesc :=
    { alloc := alloc, offset := base, elem := .u64, isConst := false,
      many := false }
  have hmax : val ≤ 2 ^ 64 - 1 := by omega
  have hbytes : Ty.u64.byteSize? = some 8 := rfl
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault : Ptr.writeFault? fd h 0 = none := by
    unfold Ptr.writeFault?
    simp [fd, hlook, hcore, hbound]
  have hwrite : Ptr.write? fd h 0 val =
      .ok (Ptr.storeLoop h alloc base val 8 0) := by
    unfold Ptr.write?
    simp [fd, hcore, hfault]
  have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    h alloc a hlook base val 8 0 (by omega)
  have hloop' : Ptr.storeLoop h alloc base val 8 0 =
      parserHeapWrite h alloc base val 8 := by
    rw [hloop]
    simp [parserHeapWrite, hlook]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?]
  rw [if_pos hcore.symm]
  simp only [Ty.u64, Ty.maxValue?]
  rw [if_pos hmax]
  have hwrite' :
      Ptr.write?
        { alloc := alloc, offset := base, elem := .u64, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h alloc base val 8 0) := by
    simpa [fd] using hwrite
  rw [hwrite']
  simp [hloop']

theorem readPtrField_u64_at
    (p : Program) (d : PtrDesc) (sn : String) (fts : List (String × Ty))
    (entry : LayoutEntry) (name : String) (h : Heap) (a : Alloc)
    (off val : Nat)
    (hlayout : p.layout.lookup sn = some entry)
    (hfield : lookupPair? fts name = some Ty.u64)
    (hoff : lookupPair? entry.offsets name = some off)
    (hoffSize : off + 8 ≤ entry.size)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + off + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (d.offset + off) 8 = none)
    (hbytes : Ptr.bytesNat a (d.offset + off) 8 = val)
    (hval : val < 2 ^ 64) :
    readPtrField? p d (.strct sn false fts) name h =
      .ok (.scalar (.int false 64 val)) := by
  let fd : PtrDesc :=
    { alloc := d.alloc, offset := d.offset + off, elem := .u64,
      isConst := d.isConst, many := false }
  have hvalRead : PtrOps.readVal? fd Ty.u64 h 0 =
      .ok (.scalar (.int false 64 val)) :=
    readVal_u64_at h d.alloc (d.offset + off) val a d.isConst hlook hbound
      huninit hbytes hval
  unfold readPtrField?
  simp [hfield, hlayout, hoff, hoffSize, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, fd, hvalRead]

theorem readPtrField_docPtr_at
    (p : Program) (d : PtrDesc) (sn : String) (fts : List (String × Ty))
    (entry : LayoutEntry) (name : String) (h : Heap) (a : Alloc)
    (off : Nat)
    (hlayout : p.layout.lookup sn = some entry)
    (hfield : lookupPair? fts name = some (.manyPtr true Ty.u8))
    (hoff : lookupPair? entry.offsets name = some off)
    (hoffSize : off + 8 ≤ entry.size)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + off + 8 ≤ a.extent)
    (huninit : Ptr.uninit? a (d.offset + off) 8 = none)
    (hbytes : Ptr.bytesNat a (d.offset + off) 8 = 2 ^ 32) :
    readPtrField? p d (.strct sn false fts) name h = .ok docVal := by
  let fd : PtrDesc :=
    { alloc := d.alloc, offset := d.offset + off,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := d.isConst, many := false }
  have hvalRead : PtrOps.readVal? fd (.manyPtr true Ty.u8) h 0 = .ok docVal :=
    readVal_docPtr_at h d.alloc (d.offset + off) a d.isConst hlook hbound
      huninit hbytes
  unfold readPtrField?
  simp [hfield, hlayout, hoff, hoffSize, Ty.manyPtr, Ty.toCoreTy?,
    Ty.byteSize?, ptrFieldOK, liftAccessExcept, fd, hvalRead]

theorem storePtrField_u64_at
    (p : Program) (d : PtrDesc) (sn : String) (fts : List (String × Ty))
    (entry : LayoutEntry) (name : String) (h : Heap) (a : Alloc)
    (off val : Nat)
    (hlayout : p.layout.lookup sn = some entry)
    (hfield : lookupPair? fts name = some Ty.u64)
    (hoff : lookupPair? entry.offsets name = some off)
    (hoffSize : off + 8 ≤ entry.size)
    (hconst : d.isConst = false)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + off + 8 ≤ a.extent)
    (hval : val < 2 ^ 64) :
    storePtrField? p d (.strct sn false fts) name
        (.scalar (.int false 64 val)) h =
      .ok (parserHeapWrite h d.alloc (d.offset + off) val 8) := by
  let fd : PtrDesc :=
    { alloc := d.alloc, offset := d.offset + off, elem := .u64,
      isConst := false, many := false }
  have hwrite : PtrOps.writeVal? fd Ty.u64 h 0
      (.scalar (.int false 64 val)) =
      .ok (parserHeapWrite h d.alloc (d.offset + off) val 8) :=
    writeVal_u64_at h d.alloc (d.offset + off) val a hlook hval
      (by omega)
  unfold storePtrField?
  simp [hfield, hlayout, hoff, hoffSize, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, fd, hconst, hwrite]

/-! ## Parser and Tiny field wrappers -/

def parserFieldTypes : List (String × Ty) :=
  [("doc", .manyPtr true Ty.u8), ("n", Ty.u64), ("i", Ty.u64),
   ("snk", .ptr false .opaque), ("saw_high", .bool),
   ("refusal", refusalTy), ("cache_on", .bool)]

theorem parserTy_eq_fields :
    parserTy = .strct "Parser" false parserFieldTypes := rfl

theorem parserLayout_lookup (p : Program)
    (hlayout : p.layout = parserErrorLayout) :
    p.layout.lookup "Parser" = some parserLayoutEntry := by
  rw [hlayout]
  simp [parserErrorLayout, LayoutTable.lookup, lookupPair?]

def tinyFieldTypes : List (String × Ty) :=
  [("doc", .manyPtr true Ty.u8), ("n", Ty.u64), ("i", Ty.u64)]

theorem tinyTy_eq_fields :
    tinyTy = .strct "Tiny" false tinyFieldTypes := rfl

def tinyPtrDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

theorem parserDocField_read (p : Program)
    (hlayout : p.layout = parserErrorLayout)
    (pbytes : Nat → UInt8) (n i0 : Nat) :
    readPtrField? p parserPtr parserTy "doc"
        (parserDocHeap pbytes n i0) =
      .ok docVal := by
  have h := readPtrField_docPtr_at p parserPtr "Parser" parserFieldTypes
    parserLayoutEntry "doc" (parserDocHeap pbytes n i0)
    (parserDocAlloc pbytes n i0) 0
    (parserLayout_lookup p hlayout)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    (parserDocHeap_lookup0 pbytes n i0)
    (by simp [parserPtr, parserDocAlloc])
    (parserDocAlloc_uninit pbytes n i0 0 8 (by decide))
    (parserDocAlloc_bytesNat_doc pbytes n i0)
  rwa [parserTy_eq_fields]

theorem parserNField_read (p : Program)
    (hlayout : p.layout = parserErrorLayout)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hn : n < 2 ^ 64) :
    readPtrField? p parserPtr parserTy "n"
        (parserDocHeap pbytes n i0) =
      .ok (.scalar (.int false 64 n)) := by
  have h := readPtrField_u64_at p parserPtr "Parser" parserFieldTypes
    parserLayoutEntry "n" (parserDocHeap pbytes n i0)
    (parserDocAlloc pbytes n i0) 8 n
    (parserLayout_lookup p hlayout)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    (parserDocHeap_lookup0 pbytes n i0)
    (by simp [parserPtr, parserDocAlloc])
    (parserDocAlloc_uninit pbytes n i0 8 8 (by decide))
    (parserDocAlloc_bytesNat_n pbytes n i0 hn)
    hn
  rwa [parserTy_eq_fields]

theorem parserIField_read (p : Program)
    (hlayout : p.layout = parserErrorLayout)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hi : i0 < 2 ^ 64) :
    readPtrField? p parserPtr parserTy "i"
        (parserDocHeap pbytes n i0) =
      .ok (.scalar (.int false 64 i0)) := by
  have h := readPtrField_u64_at p parserPtr "Parser" parserFieldTypes
    parserLayoutEntry "i" (parserDocHeap pbytes n i0)
    (parserDocAlloc pbytes n i0) 16 i0
    (parserLayout_lookup p hlayout)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    (parserDocHeap_lookup0 pbytes n i0)
    (by simp [parserPtr, parserDocAlloc])
    (parserDocAlloc_uninit pbytes n i0 16 8 (by decide))
    (parserDocAlloc_bytesNat_i pbytes n i0 hi)
    hi
  rwa [parserTy_eq_fields]

theorem parserIField_store (p : Program)
    (hlayout : p.layout = parserErrorLayout)
    (pbytes : Nat → UInt8) (n i0 val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? p parserPtr parserTy "i"
        (.scalar (.int false 64 val))
        (parserDocHeap pbytes n i0) =
      .ok (parserHeapWrite (parserDocHeap pbytes n i0) 0 16 val 8) := by
  have h := storePtrField_u64_at p parserPtr "Parser" parserFieldTypes
    parserLayoutEntry "i" (parserDocHeap pbytes n i0)
    (parserDocAlloc pbytes n i0) 16 val
    (parserLayout_lookup p hlayout)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    rfl
    (parserDocHeap_lookup0 pbytes n i0)
    (by simp [parserPtr, parserDocAlloc])
    hval
  rwa [parserTy_eq_fields]

theorem tinyDField_read (p : Program)
    (hlayout : p.layout = tinyLayout)
    (pbytes : Nat → UInt8) (n i0 : Nat) :
    readPtrField? p (tinyPtrDesc) tinyTy "doc"
        (tinyDocHeap pbytes n i0) =
      .ok docVal := by
  have h := readPtrField_docPtr_at p tinyPtrDesc "Tiny" tinyFieldTypes
    tinyLayoutEntry "doc" (tinyDocHeap pbytes n i0)
    (tinyDocAlloc pbytes n i0) 0
    (by rw [hlayout]; simp [tinyLayout, LayoutTable.lookup, lookupPair?])
    (by simp [tinyFieldTypes, lookupPair?])
    (by simp [tinyLayoutEntry, lookupPair?])
    (by simp [tinyLayoutEntry])
    (tinyDocHeap_lookup0 pbytes n i0)
    (by simp [tinyPtrDesc, tinyDocAlloc])
    (tinyDocAlloc_uninit pbytes n i0 0 8 (by decide))
    (tinyDocAlloc_bytesNat_doc pbytes n i0)
  rwa [tinyTy_eq_fields]

theorem tinyNField_read (p : Program)
    (hlayout : p.layout = tinyLayout)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hn : n < 2 ^ 64) :
    readPtrField? p tinyPtrDesc tinyTy "n"
        (tinyDocHeap pbytes n i0) =
      .ok (.scalar (.int false 64 n)) := by
  have h := readPtrField_u64_at p tinyPtrDesc "Tiny" tinyFieldTypes
    tinyLayoutEntry "n" (tinyDocHeap pbytes n i0)
    (tinyDocAlloc pbytes n i0) 8 n
    (by rw [hlayout]; simp [tinyLayout, LayoutTable.lookup, lookupPair?])
    (by simp [tinyFieldTypes, lookupPair?])
    (by simp [tinyLayoutEntry, lookupPair?])
    (by simp [tinyLayoutEntry])
    (tinyDocHeap_lookup0 pbytes n i0)
    (by simp [tinyPtrDesc, tinyDocAlloc])
    (tinyDocAlloc_uninit pbytes n i0 8 8 (by decide))
    (tinyDocAlloc_bytesNat_n pbytes n i0 hn)
    hn
  rwa [tinyTy_eq_fields]

theorem tinyIField_read (p : Program)
    (hlayout : p.layout = tinyLayout)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hi : i0 < 2 ^ 64) :
    readPtrField? p tinyPtrDesc tinyTy "i"
        (tinyDocHeap pbytes n i0) =
      .ok (.scalar (.int false 64 i0)) := by
  have h := readPtrField_u64_at p tinyPtrDesc "Tiny" tinyFieldTypes
    tinyLayoutEntry "i" (tinyDocHeap pbytes n i0)
    (tinyDocAlloc pbytes n i0) 16 i0
    (by rw [hlayout]; simp [tinyLayout, LayoutTable.lookup, lookupPair?])
    (by simp [tinyFieldTypes, lookupPair?])
    (by simp [tinyLayoutEntry, lookupPair?])
    (by simp [tinyLayoutEntry])
    (tinyDocHeap_lookup0 pbytes n i0)
    (by simp [tinyPtrDesc, tinyDocAlloc])
    (tinyDocAlloc_uninit pbytes n i0 16 8 (by decide))
    (tinyDocAlloc_bytesNat_i pbytes n i0 hi)
    hi
  rwa [tinyTy_eq_fields]

theorem tinyIField_store (p : Program)
    (hlayout : p.layout = tinyLayout)
    (pbytes : Nat → UInt8) (n i0 val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? p tinyPtrDesc tinyTy "i"
        (.scalar (.int false 64 val))
        (tinyDocHeap pbytes n i0) =
      .ok (parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 val 8) := by
  have h := storePtrField_u64_at p tinyPtrDesc "Tiny" tinyFieldTypes
    tinyLayoutEntry "i" (tinyDocHeap pbytes n i0)
    (tinyDocAlloc pbytes n i0) 16 val
    (by rw [hlayout]; simp [tinyLayout, LayoutTable.lookup, lookupPair?])
    (by simp [tinyFieldTypes, lookupPair?])
    (by simp [tinyLayoutEntry, lookupPair?])
    (by simp [tinyLayoutEntry])
    rfl
    (tinyDocHeap_lookup0 pbytes n i0)
    (by simp [tinyPtrDesc, tinyDocAlloc])
    hval
  rwa [tinyTy_eq_fields]

/-! ## Value and expression evaluation helpers -/

theorem sc_val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true := by
      change Val.eq (Val.scalar (.int false w x))
        (Val.scalar (.int false w x)) = true
      exact Val.eq_refl _
    rw [hrefl]
    simp
  · have hne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse :
        (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hne
    rw [hfalse, decide_eq_false h]

theorem sc_evalBin_eq_int (w x y : Nat) :
    evalBin .eq (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x = y)))) := by
  simp [evalBin, sc_val_int_eq_decide]

theorem sc_evalBin_lt_int (w x y : Nat) :
    evalBin .lt (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x < y)))) := by
  simp [evalBin, Val.asNat?]

theorem sc_evalBin_or_bool (a b : Bool) :
    evalBin .or (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a || b))) := by
  simp [evalBin, Val.asBool?]

theorem sc_evalBin_and_bool (a b : Bool) :
    evalBin .and (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a && b))) := by
  simp [evalBin, Val.asBool?]

theorem sc_evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

theorem sc_evalCast_intCast_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi]

theorem sc_expr_local (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (x : LocalId) (ty : Ty) (b : Binding)
    (h : Env.lookup st.env x = some b) :
    runTask p o F (.expr st (.local scSpan x ty)) = .ev (.ok b.val st) := by
  have h' := runTask_expr_local p o (F - 1) st scSpan x ty b h
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_intLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (n : Nat) (v : Val)
    (hv : Val.ofIntAt? ty n = some v) :
    runTask p o F (.expr st (.intLit scSpan ty n)) = .ev (.ok v st) := by
  have h' := runTask_expr_intLit p o (F - 1) st scSpan ty n v hv
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_boolLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (b : Bool) :
    runTask p o F (.expr st (.boolLit scSpan b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

theorem sc_expr_errLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (name : Nat) :
    runTask p o F (.expr st (.errLit scSpan ty name)) =
      .ev (.ok (.err ty name) st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

theorem sc_expr_comptimeConst (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (name : String) (g : GlobalDecl)
    (v : Val)
    (hfind : p.globals.find? (fun d => d.name == name) = some g)
    (hty : g.ty = ty)
    (hval : Val.ofIntAt? g.ty g.value = some v) :
    runTask p o F (.expr st (.comptimeConst scSpan ty name)) =
      .ev (.ok v st) := by
  have h' := comptimeConst_eval_global p o (F - 1) st scSpan ty name g v
    hfind hty hval
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_cast (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (k : CastKind) (ty : Ty) (a : Expr)
    (va v : Val)
    (ha : runTask p o (F - 1) (.expr st a) = .ev (.ok va st))
    (hc : evalCast k ty va = .ok v) :
    runTask p o F (.expr st (.cast scSpan k ty a)) = .ev (.ok v st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hc]

theorem sc_expr_index (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (base idx : Expr)
    (vb vi v : Val)
    (hb : runTask p o (F - 1) (.expr st base) = .ev (.ok vb st))
    (hi : runTask p o (F - 1) (.expr st idx) = .ev (.ok vi st))
    (hev : evalIndex st.heap vb vi = .ok v) :
    runTask p o F (.expr st (.index scSpan ty base idx)) =
      .ev (.ok v st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, hi, hev]

theorem sc_expr_unop (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (op : UnOp) (a : Expr)
    (va v : Val)
    (ha : runTask p o (F - 1) (.expr st a) = .ev (.ok va st))
    (hu : evalUn op va = .ok v) :
    runTask p o F (.expr st (.unop scSpan ty op a)) = .ev (.ok v st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hu]

theorem sc_expr_field_ptr (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (x : LocalId) (bty : Ty)
    (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o (F - 1) (.expr st (.local scSpan x bty)) =
      .ev (.ok (.singlePtr d elemTy) st))
    (hread : readPtrField? p d elemTy name st.heap = .ok v) :
    runTask p o F (.expr st (.field scSpan ty (.local scSpan x bty) name)) =
      .ev (.ok v st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

theorem sc_expr_structLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty)
    (fields : List (String × Expr)) (vs : List Val) (st' : State)
    (hargs : runTask p o (F - 1)
        (.args st (fields.map (fun (_, e) => e))) = .evArgs (.ok vs st')) :
    runTask p o F (.expr st (.structLit scSpan ty fields)) =
      .ev (.ok (.strct ty
        ((fields.map (fun (n, _) => n)).zip vs)) st') := by
  have h' := runTask_expr_structLit p o (F - 1) st scSpan ty fields vs st' hargs
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_binop (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (op : BinOp) (a b : Expr)
    (va vb r : Val)
    (ha : runTask p o (F - 1) (.expr st a) = .ev (.ok va st))
    (hb : runTask p o (F - 1) (.expr st b) = .ev (.ok vb st))
    (hr : evalBin op va vb = .ok r) :
    runTask p o F (.expr st (.binop scSpan ty op a b)) = .ev (.ok r st) := by
  have h' := runTask_expr_binop p o (F - 1) st scSpan ty op a b va vb r
    ha hb hr
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_and_false (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' : State) (ty : Ty) (a b : Expr)
    (ha : runTask p o (F - 1) (.expr st a) =
      .ev (.ok (.scalar (.bool false)) st')) :
    runTask p o F (.expr st (.binop scSpan ty .and a b)) =
      .ev (.ok (.scalar (.bool false)) st') := by
  have h' := runTask_binop_and_false p o (F - 1) st st' scSpan ty a b ha
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_and_true (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' st'' : State) (ty : Ty) (a b : Expr) (y : Bool)
    (ha : runTask p o (F - 1) (.expr st a) =
      .ev (.ok (.scalar (.bool true)) st'))
    (hb : runTask p o (F - 1) (.expr st' b) =
      .ev (.ok (.scalar (.bool y)) st'')) :
    runTask p o F (.expr st (.binop scSpan ty .and a b)) =
      .ev (.ok (.scalar (.bool y)) st'') := by
  have h' := runTask_binop_and_true p o (F - 1) st st' st'' scSpan ty a b y
    ha hb
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_or_true (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' : State) (ty : Ty) (a b : Expr)
    (ha : runTask p o (F - 1) (.expr st a) =
      .ev (.ok (.scalar (.bool true)) st')) :
    runTask p o F (.expr st (.binop scSpan ty .or a b)) =
      .ev (.ok (.scalar (.bool true)) st') := by
  have h' := runTask_binop_or_true p o (F - 1) st st' scSpan ty a b ha
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_or_false (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' st'' : State) (ty : Ty) (a b : Expr) (y : Bool)
    (ha : runTask p o (F - 1) (.expr st a) =
      .ev (.ok (.scalar (.bool false)) st'))
    (hb : runTask p o (F - 1) (.expr st' b) =
      .ev (.ok (.scalar (.bool y)) st'')) :
    runTask p o F (.expr st (.binop scSpan ty .or a b)) =
      .ev (.ok (.scalar (.bool y)) st'') := by
  have h' := runTask_binop_or_false p o (F - 1) st st' st'' scSpan ty a b y
    ha hb
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_args_nil (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.args st []) = .evArgs (.ok [] st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

theorem sc_args_cons (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (e : Expr) (rest : List Expr) (v : Val)
    (st1 : State) (vs : List Val) (st2 : State)
    (he : runTask p o (F - 1) (.expr st e) = .ev (.ok v st1))
    (hr : runTask p o (F - 1) (.args st1 rest) = .evArgs (.ok vs st2)) :
    runTask p o F (.args st (e :: rest)) = .evArgs (.ok (v :: vs) st2) := by
  have h' := runTask_args_cons p o (F - 1) st e rest v st1 vs st2 he hr
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_expr_call (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (st1 : State) (v : Val) (st2 : State)
    (hargs : runTask p o (F - 1) (.args st args) = .evArgs (.ok vs st1))
    (hcall : (runTask p o (F - 1) (.call fid vs st1)).asRun = .ok v st2) :
    runTask p o F (.expr st (.call scSpan fid ty args)) =
      .ev (.ok v st2) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

/-! ## Statement and loop unfolding helpers -/

theorem sc_stmt_skip (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.stmt st (.skip scSpan)) = .ex (.normal st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

theorem sc_stmt_seq (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o (F - 1) (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o (F - 1) (.stmt st1 b) = r) :
    runTask p o F (.stmt st (.seq scSpan a b)) = r := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

theorem sc_stmt_seq_returned (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (a b : Stmt) (v : Val) (st1 : State)
    (ha : runTask p o (F - 1) (.stmt st a) = .ex (.returned v st1)) :
    runTask p o F (.stmt st (.seq scSpan a b)) =
      .ex (.returned v st1) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem sc_stmt_seq_continued (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (a b : Stmt) (st1 : State)
    (ha : runTask p o (F - 1) (.stmt st a) = .ex (.continued st1)) :
    runTask p o F (.stmt st (.seq scSpan a b)) =
      .ex (.continued st1) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem sc_stmt_seq_broke (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (a b : Stmt) (st' : State)
    (ha : runTask p o (F - 1) (.stmt st a) = .ex (.broke st')) :
    runTask p o F (.stmt st (.seq scSpan a b)) = .ex (.broke st') := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

theorem sc_stmt_decl (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o (F - 1) (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o (F - 1)
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o F (.stmt st (.decl scSpan m x ty init body)) = r := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

theorem sc_stmt_assign (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o (F - 1) (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o F (.stmt st (.assign scSpan x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

theorem sc_stmt_ite_true (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o (F - 1) (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o (F - 1) (.stmt st tB) = r) :
    runTask p o F (.stmt st (.ite scSpan condE tB eB)) = r := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

theorem sc_stmt_ite_false (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o (F - 1) (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o (F - 1) (.stmt st eB) = r) :
    runTask p o F (.stmt st (.ite scSpan condE tB eB)) = r := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

theorem sc_stmt_ret (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o (F - 1) (.expr st e) = .ev (.ok v st')) :
    runTask p o F (.stmt st (.ret scSpan e)) =
      .ex (.returned v st') := by
  have h' := runTask_stmt_ret p o (F - 1) st scSpan e v st' h
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_stmt_cont (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.stmt st (.cont scSpan)) = .ex (.continued st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

theorem sc_stmt_break (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.stmt st (.brk scSpan)) = .ex (.broke st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

theorem sc_stmt_while (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (cond : Expr) (cont : Option Expr)
    (body : Stmt) :
    runTask p o F (.stmt st (.while scSpan cond cont body)) =
      runTask p o (F - 1) (.loop st cond cont body) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  rw [show K + 1 - 1 = K by omega]
  rw [runTask.eq_def]

theorem sc_stmt_storeField_ptr (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (x : LocalId) (bty : Ty) (field : String)
    (rhs : Expr) (d : PtrDesc) (elemTy : Ty) (vv : Val)
    (st1 st2 : State) (b : Binding) (h' : Heap)
    (hbase : runTask p o (F - 1) (.expr st (.local scSpan x bty)) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hrhs : runTask p o (F - 1) (.expr st1 rhs) = .ev (.ok vv st2))
    (hlook : Env.lookup st2.env x = some b)
    (hstore : storePtrField? p d elemTy field vv st2.heap = .ok h') :
    runTask p o F
        (.stmt st (.storeField scSpan (.local scSpan x bty) field rhs)) =
      .ex (.normal { st2 with heap := h' }) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hrhs, hlook, hstore]

theorem sc_loop_false (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o (F - 1) (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st)) :
    runTask p o F (.loop st cond none body) = .ex (.normal st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond]

theorem sc_loop_returned (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' : State) (cond : Expr) (body : Stmt)
    (v : Val)
    (hcond : runTask p o (F - 1) (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o (F - 1) (.stmt st body) =
      .ex (.returned v st')) :
    runTask p o F (.loop st cond none body) =
      .ex (.returned v st') := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem sc_loop_normal (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o (F - 1) (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o (F - 1) (.stmt st body) =
      .ex (.normal st')) :
    runTask p o F (.loop st cond none body) =
      runTask p o (F - 1) (.loop st' cond none body) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem sc_loop_continued (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o (F - 1) (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o (F - 1) (.stmt st body) =
      .ex (.continued st')) :
    runTask p o F (.loop st cond none body) =
      runTask p o (F - 1) (.loop st' cond none body) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

theorem sc_loop_broke (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st st' : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o (F - 1) (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o (F - 1) (.stmt st body) =
      .ex (.broke st')) :
    runTask p o F (.loop st cond none body) = .ex (.normal st') := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

/-! ## Function-call wrappers -/

theorem sc_stmt_block_returned (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 2 ≤ F) (st : State) (sp : Span) (body : Stmt)
    (v : Val) (st' : State)
    (hbody : runTask p o (F - 1)
        (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdefers : st'.defers = []) :
    runTask p o F (.stmt st (.block sp body)) =
      .ex (.returned v { st' with defers := st.defers }) := by
  have hbody' : runTask p o (F - 2 + 1)
      (.stmt { st with defers := [] } body) = .ex (.returned v st') := by
    rwa [show F - 2 + 1 = F - 1 by omega]
  have h' := runTask_stmt_block_returned p o (F - 2) st sp body v st' hbody' hdefers
  rwa [show F - 2 + 2 = F by omega] at h'

theorem sc_stmt_block_normal (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 2 ≤ F) (st : State) (sp : Span) (body : Stmt)
    (st' : State)
    (hbody : runTask p o (F - 1)
        (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdefers : st'.defers = []) :
    runTask p o F (.stmt st (.block sp body)) =
      .ex (.normal { st' with defers := st.defers }) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K (.stmt { st with defers := [] } body) =
      .ex (.normal st') := by simpa using hbody
  have hrev : st'.defers.reverse = [] := by simp [hdefers]
  have hdefK : runTask p o K (.defers { st' with defers := [] } false []) =
      .defs (.ok { st' with defers := [] }) := by
    have h := runTask_defers_nil_succ p o (K - 1)
      { st' with defers := [] } false
    rwa [show K - 1 + 1 = K by omega] at h
  rw [runTask.eq_def]
  simp only [TaskRes.asExit, hbodyK, hrev, TaskRes.asDefs, hdefK]

theorem sc_call_returned (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State) (f : Func)
    (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned v st'))
    (hty : v.hasTy f.ret = true) :
    runTask p o F (.call fid args st) =
      .run (.ok v { st' with env := st.env, defers := st.defers }) := by
  have h' := runTask_call_returned p o (F - 1) fid args st f v st'
    hfunc hlen hbody hty
  rwa [show F - 1 + 1 = F by omega] at h'

theorem sc_call_normal_unit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State) (f : Func)
    (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .unit)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.normal st')) :
    runTask p o F (.call fid args st) =
      .run (.ok (.scalar .unit)
        { st' with env := st.env, defers := st.defers }) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [hfunc, hlen, hret, ty_beq_self, TaskRes.asExit, hbody]

theorem sc_call_errorUnion_ok (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hvok : v.hasTy ok = true)
    (hnotret : v.hasTy (.errorUnion errs ok) = false)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned v st')) :
    runTask p o F (.call fid args st) =
      .run (.ok (.ok f.ret v)
        { st' with env := st.env, defers := st.defers }) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hnotret, hvok, TaskRes.asExit]

theorem sc_call_errorUnion_err (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok vty : Ty) (n : Nat) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hnotret : (.err vty n : Val).hasTy f.ret = false)
    (hnotok : (.err vty n : Val).hasTy ok = false)
    (hcontains : errs.contains n = true)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned (.err vty n) st')) :
    runTask p o F (.call fid args st) =
      .run (.ok (.err f.ret n)
        { st' with env := st.env, defers := st.defers }) := by
  have hnret : (.err vty n : Val).hasTy (.errorUnion errs ok) = false := by
    simpa [hret] using hnotret
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hret, hnret, hnotok, hcontains]

/-! ## The `isWs` leaf call -/

private def isWsExprDef : Expr :=
  .binop scSpan .bool .or
    (.binop scSpan .bool .or
      (.binop scSpan .bool .or
        (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
          (.intLit scSpan Ty.u8 0x20))
        (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
          (.intLit scSpan Ty.u8 0x0A)))
      (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
        (.intLit scSpan Ty.u8 0x0D)))
    (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
      (.intLit scSpan Ty.u8 0x09))

theorem isWsFunc_body_eq :
    isWsFunc.body = .ret scSpan isWsExprDef := rfl

theorem isWsExpr_run (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 12 ≤ F) (st : State) (c : Nat) (hc : c < 2 ^ 8)
    (hlook : Env.lookup st.env 0 =
      some ⟨0, .scalar (.int false 8 c), .const⟩) :
    runTask p o F (.expr st isWsExprDef) =
      .ev (.ok (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace c))) st) := by
  have heqAt : ∀ (G lit : Nat), 2 ≤ G → lit < 2 ^ 8 →
      runTask p o G
          (.expr st (.binop scSpan .bool .eq
            (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 lit))) =
        .ev (.ok (.scalar (.bool (decide (c = lit)))) st) := by
    intro G lit hG hlit
    have hloc : runTask p o (G - 1) (.expr st (.local scSpan 0 Ty.u8)) =
        .ev (.ok (.scalar (.int false 8 c)) st) :=
      sc_expr_local p o (G - 1) (by omega) st 0 Ty.u8
        ⟨0, .scalar (.int false 8 c), .const⟩ hlook
    have hof : Val.ofIntAt? Ty.u8 lit =
        some (.scalar (.int false 8 lit)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hlit]
    have hlitE : runTask p o (G - 1) (.expr st (.intLit scSpan Ty.u8 lit)) =
        .ev (.ok (.scalar (.int false 8 lit)) st) :=
      sc_expr_intLit p o (G - 1) (by omega) st Ty.u8 lit _ hof
    have hb := sc_expr_binop p o G (by omega) st .bool .eq
      (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 lit)
      (.scalar (.int false 8 c)) (.scalar (.int false 8 lit))
      (.scalar (.bool (decide (c = lit))))
      hloc hlitE (sc_evalBin_eq_int 8 c lit)
    simpa using hb
  have hloc20 := heqAt (F - 3) 0x20 (by omega) (by decide)
  have hloc0A := heqAt (F - 3) 0x0A (by omega) (by decide)
  have hor1 := sc_expr_binop p o (F - 2) (by omega) st .bool .or
    (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 0x20))
    (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 0x0A))
    (.scalar (.bool (decide (c = 0x20))))
    (.scalar (.bool (decide (c = 0x0A))))
    (.scalar (.bool (decide (c = 0x20) || decide (c = 0x0A))))
    hloc20 hloc0A (sc_evalBin_or_bool _ _)
  have hloc0D := heqAt (F - 2) 0x0D (by omega) (by decide)
  have hor2 := sc_expr_binop p o (F - 1) (by omega) st .bool .or
    (.binop scSpan .bool .or
      (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 0x20))
      (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 0x0A)))
    (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8) (.intLit scSpan Ty.u8 0x0D))
    (.scalar (.bool (decide (c = 0x20) || decide (c = 0x0A))))
    (.scalar (.bool (decide (c = 0x0D))))
    (.scalar (.bool ((decide (c = 0x20) || decide (c = 0x0A)) ||
      decide (c = 0x0D))))
    hor1 hloc0D (sc_evalBin_or_bool _ _)
  have hloc09 := heqAt (F - 1) 0x09 (by omega) (by decide)
  have hor3 := sc_expr_binop p o F (by omega) st .bool .or
    (.binop scSpan .bool .or
      (.binop scSpan .bool .or
        (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
          (.intLit scSpan Ty.u8 0x20))
        (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
          (.intLit scSpan Ty.u8 0x0A)))
      (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
        (.intLit scSpan Ty.u8 0x0D)))
    (.binop scSpan .bool .eq (.local scSpan 0 Ty.u8)
      (.intLit scSpan Ty.u8 0x09))
    (.scalar (.bool ((decide (c = 0x20) || decide (c = 0x0A)) ||
      decide (c = 0x0D))))
    (.scalar (.bool (decide (c = 0x09))))
    (.scalar (.bool (((decide (c = 0x20) || decide (c = 0x0A)) ||
      decide (c = 0x0D)) || decide (c = 0x09))))
    hor2 hloc09 (sc_evalBin_or_bool _ _)
  have hb_eq : ∀ (a b : Nat), (a == b) = decide (a = b) := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have hb : (a == b) = false := by
        cases hh : (a == b) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hh) h
      simp [hb, decide_eq_false h]
  have hbits : (((decide (c = 0x20) || decide (c = 0x0A)) ||
      decide (c = 0x0D)) || decide (c = 0x09)) =
      Zjson.ParserProof.Core.isWsSpace c := by
    simp [Zjson.ParserProof.Core.isWsSpace, hb_eq]
  rw [hbits] at hor3
  simpa [isWsExprDef] using hor3

theorem isWsFunc_body_run (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 16 ≤ F) (st : State) (c : Nat) (hc : c < 2 ^ 8)
    (hlook : Env.lookup st.env 0 =
      some ⟨0, .scalar (.int false 8 c), .const⟩) :
    runTask p o F (.stmt st isWsFunc.body) =
      .ex (.returned (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace c))) st) := by
  have hexpr := isWsExpr_run p o (F - 1) (by omega) st c hc hlook
  have hret := sc_stmt_ret p o F (by omega) st isWsExprDef
    (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) st hexpr
  rw [← isWsFunc_body_eq] at hret
  exact hret

theorem isWs_call_run (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 30 ≤ F) (st : State) (arg : Val) (c : Nat) (hc : c < 2 ^ 8)
    (hfunc : p.func? 0 = some isWsFunc)
    (harg : arg = .scalar (.int false 8 c)) :
    runTask p o F (.call 0 [arg] st) =
      .run (.ok (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace c))) st) := by
  let entry : State :=
    { st with env := Env.ofParams isWsFunc.params [arg], defers := [] }
  have henv : entry.env = [⟨0, arg, .const⟩] := by
    simp [entry, isWsFunc, Env.ofParams]
  have hlook0 : Env.lookup entry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [henv, Env.lookup]
  have hlook0' : Env.lookup entry.env 0 =
      some ⟨0, .scalar (.int false 8 c), .const⟩ := by
    simpa [harg] using hlook0
  have hbody : runTask p o (F - 2) (.stmt entry isWsFunc.body) =
      .ex (.returned (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace c))) entry) :=
    isWsFunc_body_run p o (F - 2) (by omega) entry c hc hlook0'
  have hblock : runTask p o (F - 1)
      (.stmt { st with env := Env.ofParams isWsFunc.params [arg], defers := [] }
        (Stmt.block isWsFunc.span isWsFunc.body)) =
      .ex (.returned (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace c))) entry) := by
    have hb : runTask p o (F - 2)
        (.stmt { { st with env := Env.ofParams isWsFunc.params [arg], defers := [] }
          with defers := [] } isWsFunc.body) =
        .ex (.returned (.scalar (.bool
          (Zjson.ParserProof.Core.isWsSpace c))) entry) := by
      simpa [entry] using hbody
    have hblk := sc_stmt_block_returned p o (F - 1) (by omega)
      { st with env := Env.ofParams isWsFunc.params [arg], defers := [] }
      isWsFunc.span isWsFunc.body
      (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) entry
      hb (by simp [entry])
    simpa [entry] using hblk
  have hlen : ([arg] : List Val).length = isWsFunc.params.length := rfl
  have hty : (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c)) : Val).hasTy
      isWsFunc.ret = true := by
    simp [isWsFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := sc_call_returned p o F (by omega) 0 [arg] st isWsFunc
    (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) entry
    hfunc hlen hblock hty
  simpa [entry] using hcall

theorem isWsCallExpr_run (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 34 ≤ F) (st : State) (argExpr : Expr) (c : Nat) (hc : c < 2 ^ 8)
    (hfunc : p.func? 0 = some isWsFunc)
    (harg : runTask p o (F - 2) (.expr st argExpr) =
      .ev (.ok (.scalar (.int false 8 c)) st)) :
    runTask p o F (.expr st (.call scSpan 0 Ty.bool [argExpr])) =
      .ev (.ok (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace c))) st) := by
  have hnil : runTask p o (F - 2) (.args st []) = .evArgs (.ok [] st) :=
    sc_args_nil p o (F - 2) (by omega) st
  have hargs : runTask p o (F - 1)
      (.args st [argExpr]) =
      .evArgs (.ok [.scalar (.int false 8 c)] st) :=
    sc_args_cons p o (F - 1) (by omega) st argExpr [] _ st [] st
      harg hnil
  have hcallTask := isWs_call_run p o (F - 1) (by omega) st
    (.scalar (.int false 8 c)) c hc hfunc rfl
  have hcallRun : (runTask p o (F - 1)
      (.call 0 [.scalar (.int false 8 c)] st)).asRun =
      .ok (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) st := by
    rw [hcallTask]
    rfl
  have hexpr := sc_expr_call p o F (by omega) st 0 Ty.bool [argExpr]
    [.scalar (.int false 8 c)] st
    (.scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) st
    hargs hcallRun
  exact hexpr

end Zjson.Theory.ZigSubset.SourceClosure
