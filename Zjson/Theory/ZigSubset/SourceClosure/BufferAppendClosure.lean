/-
Source closure of the shipped `Buffer.appendByte` slice
(`python/src/zigolean_dumps.zig:161-165`).

The slice appends one byte, growing through the `Buffer.ensure` method when the
inline storage is full.  This module pins the exact source text and
source-encodes the slice into a Z0 program whose `base` call is the
source-encoded `Buffer.base` function from `BufferBaseClosure.lean`. The
`ensure` call is the explicit `ExternOracle` boundary; its success, wrapped
error-union error, raw extern error, and unmodeled outcomes are all covered,
as are the inline and heap-backed room paths.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.BufferBaseClosure
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def appendByteSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

def appendByteSourceText : String :=
  "    pub inline fn appendByte(self: *Buffer, b: u8) EncodeError!void {\n" ++
  "        if (self.len >= self.cap) try self.ensure(1);\n" ++
  "        self.base()[self.len] = b;\n" ++
  "        self.len += 1;\n" ++
  "    }\n"

def appendByteSha256 : String :=
  "c1f644af3d796213f43bd620ac9c3c3e6d76cacc6ede7e8733f62b579b68bd89"

def appendBytePins : List SourcePin :=
  [⟨"Buffer.appendByte", "python/src/zigolean_dumps.zig", 161, 165,
     appendByteSourceText, appendByteSha256⟩]

private def appendByteDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem appendBytePins_count : appendBytePins.length = 1 := by
  decide

theorem appendBytePins_digests :
    appendBytePins.all (fun p => appendByteDigestShape p.sha256) = true := by
  decide

def appendEncodeErrorVoidTy : Ty := .errorUnion (List.range 12) .unit

def appendEnsureDecl : ExternDecl :=
  { id := 1000,
    params := [.ptr false bufferTy, Ty.usize],
    ret := appendEncodeErrorVoidTy,
    variadic := false,
    cCall := false }

private def appendSelfExpr : Expr := .local s100 0 (.ptr false bufferTy)
private def appendByteExpr : Expr := .local s100 1 Ty.u8

private def appendLenField : Expr :=
  .field s100 Ty.usize appendSelfExpr "len"

private def appendCapField : Expr :=
  .field s100 Ty.usize appendSelfExpr "cap"

private def appendCond : Expr :=
  .binop s100 .bool .ge appendLenField appendCapField

private def appendEnsureCall : Expr :=
  .callExtern s100 1000 appendEncodeErrorVoidTy
    [appendSelfExpr, .intLit s100 Ty.usize 1]

private def appendTryEnsure : Expr :=
  .tryE s100 .unit (List.range 12) appendEnsureCall

private def appendBaseCall : Expr :=
  .call s100 0 (.manyPtr false Ty.u8) [appendSelfExpr]

private def appendStoreByte : Stmt :=
  .store s100 appendBaseCall appendLenField appendByteExpr

private def appendIncLen : Stmt :=
  .storeField s100 appendSelfExpr "len"
    (.binop s100 Ty.usize .add appendLenField (.intLit s100 Ty.usize 1))

def appendByteFunc : Func :=
  { span := s100
    id := 1
    params := [⟨s100, 0, .ptr false bufferTy⟩, ⟨s100, 1, Ty.u8⟩]
    ret := appendEncodeErrorVoidTy
    body :=
      .seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure)
          (.skip s100))
        (.seq s100 appendStoreByte
          (.seq s100 appendIncLen (.skip s100))) }

def appendByteProgram : Program :=
  { funcs := [bufferBaseFunc, appendByteFunc],
    externs := [appendEnsureDecl],
    asserts := [], entry := 1,
    layout := bufferLayout,
    globals := [], tables := [] }

private def appendByteCtx : EncCtx :=
  { types := [("Buffer", bufferTy),
      ("EncodeError", appendEncodeErrorVoidTy)],
    baseFuncs := [bufferBaseFunc],
    funcSigs := [("base", 0, [.ptr false bufferTy], .manyPtr false Ty.u8)],
    externs := [appendEnsureDecl],
    externSigs := [("ensure", 1000, [.ptr false bufferTy, Ty.usize],
      appendEncodeErrorVoidTy)],
    layout := bufferLayout,
    spans := appendByteSpans }

#guard (match encodeSourceExt? appendByteCtx appendByteSourceText with
  | some p =>
      p.funcs == [bufferBaseFunc, appendByteFunc] &&
        p.externs == [appendEnsureDecl] &&
        p.asserts.isEmpty &&
        p.entry == appendByteProgram.entry &&
        p.layout == appendByteProgram.layout &&
        p.globals == appendByteProgram.globals &&
        p.tables.isEmpty
  | none => false)

/-! ## Canonical buffer allocation and field access -/

/-- The receiver allocation of `Buffer` at base offset `base`: the `heap` slot
`[base+512, base+520)` holds the little-endian packed pointer `slot`, `len`
`[base+552, base+560)` holds `len`, `cap` `[base+560, base+568)` holds `cap`,
and the inline `storage` `[base, base+512)` starts zeroed and uninitialized.
The three header slots are initialized. -/
def appendBufferAlloc (base slot len cap : Nat) : Alloc :=
  { extent := base + 568,
    bytes := fun j =>
      if base + 512 ≤ j ∧ j < base + 520 then
        UInt8.ofNat (Nat.shiftRight slot (8 * (j - (base + 512))))
      else if base + 552 ≤ j ∧ j < base + 560 then
        UInt8.ofNat (Nat.shiftRight len (8 * (j - (base + 552))))
      else if base + 560 ≤ j ∧ j < base + 568 then
        UInt8.ofNat (Nat.shiftRight cap (8 * (j - (base + 560))))
      else 0,
    init := fun j =>
      decide ((base + 512 ≤ j ∧ j < base + 520) ∨
              (base + 552 ≤ j ∧ j < base + 560) ∨
              (base + 560 ≤ j ∧ j < base + 568)) }

def appendBufferHeap (allocId base slot len cap : Nat) : Heap :=
  Heap.empty.setAlloc allocId (appendBufferAlloc base slot len cap)

def appendBufferState (allocId base slot len cap : Nat) : State :=
  { initialState with heap := appendBufferHeap allocId base slot len cap }

def appendBufferReceiver (allocId base : Nat) : Val :=
  .singlePtr
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false } bufferTy

def appendByteVal (b : Nat) : Val := .scalar (.int false 8 b)

private theorem appendBufferHeap_lookup (allocId base slot len cap : Nat) :
    (appendBufferHeap allocId base slot len cap).lookup allocId =
      some (appendBufferAlloc base slot len cap) := by
  simp [appendBufferHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem bytesNat_of_shiftBytes (a : Alloc) (base v : Nat) :
    ∀ n, (∀ j, j < n → a.bytes (base + j) =
        UInt8.ofNat (Nat.shiftRight v (8 * j))) →
      Ptr.bytesNat a base n = v % 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [Ptr.bytesNat, Nat.mod_one]
  | succ n ih =>
      intro hb
      simp only [Ptr.bytesNat]
      rw [hb n (Nat.lt_succ_self n)]
      rw [ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))]
      simp only [UInt8.toNat_ofNat']
      rw [show Nat.shiftRight v (8 * n) = v / 2 ^ (8 * n) from
        Nat.shiftRight_eq_div_pow v (8 * n)]
      simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rw [Nat.pow_mul, Nat.pow_mul]
      have hstep := Nat.mod_pow_succ (x := v) (b := 2 ^ 8) (k := n)
      rw [hstep]
      ac_rfl

private theorem bytesNat_eq_of_shift8 (a : Alloc) (base v : Nat)
    (h : ∀ j, j < 8 → a.bytes (base + j) =
      UInt8.ofNat (Nat.shiftRight v (8 * j)))
    (hv : v < 2 ^ 64) :
    Ptr.bytesNat a base 8 = v := by
  have hh := bytesNat_of_shiftBytes a base v 8 h
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hv] at hh
  exact hh

private theorem uninit?_none_of_readable_range (a : Alloc) (base n : Nat)
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      simp only [Ptr.uninit?, hk]
      exact ih base (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- Read the `heap` optional-pointer field from a receiver whose eight-byte
slot at `base+512` encodes `slot` and is initialized. -/
private theorem readPtrField_heap_of
    (h : Heap) (d : PtrDesc) (base slot : Nat) (a : Alloc)
    (hdoff : d.offset = base)
    (hlook : h.lookup d.alloc = some a)
    (hext : base + 520 ≤ a.extent)
    (hbytes : ∀ k, k < 8 → a.bytes (base + 512 + k) =
      UInt8.ofNat (Nat.shiftRight slot (8 * k)))
    (hinit : ∀ k, k < 8 → a.init (base + 512 + k) = true)
    (hslot : slot < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "heap" h =
      .ok (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
  let fd : PtrDesc :=
    { alloc := d.alloc, offset := base + 512,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := d.isConst, many := false }
  have hcore : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hle : decide (base + 512 + 8 ≤ a.extent) = true :=
    decide_eq_true (by omega)
  have huninit : Ptr.uninit? a (base + 512) 8 = none := by
    apply uninit?_none_of_readable_range
    intro k hk
    have hk8 : k < 8 := hk
    have hi := hinit k hk8
    have hbd : base + 512 + k < a.extent := by omega
    simp [Alloc.readable, Alloc.inBounds, hbd, hi]
  have hbytes8 : Ptr.bytesNat a (base + 512) 8 = slot := by
    apply bytesNat_eq_of_shift8 (a := a) (base := base + 512) (v := slot)
    · intro k hk
      have hk8 : k < 8 := hk
      simpa [Nat.add_assoc] using hbytes k hk8
    · exact hslot
  have hfault : Ptr.readFault? fd h 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hread : Ptr.read? fd h 0 = .ok slot := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes8]
  have hof : Val.ofIntAt? (.optional (.manyPtr false Ty.u8)) slot =
      some (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
    by_cases h0 : slot = 0
    · subst h0
      simp [Val.ofIntAt?, ptrFieldOK, Ty.toCoreTy?, hslot]
    · have hn : slot - 1 < 2 ^ 64 := by omega
      simp [Val.ofIntAt?, ptrFieldOK, Ty.toCoreTy?, Val.decodePackedPtr?,
        h0, hslot, hn]
  have hval : PtrOps.readVal? fd (.optional (.manyPtr false Ty.u8)) h 0 =
      .ok (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, hread, hof]
  unfold readPtrField?
  simp [appendByteProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?,
    ptrFieldOK, liftAccessExcept, fd, hdoff, hval]

/-- Read a `usize` header field (`len` at 552 or `cap` at 560) from a receiver
whose field slot holds `val` little-endian and is initialized. -/
private theorem readPtrField_usize_at
    (h : Heap) (d : PtrDesc) (field : String) (base off val : Nat) (a : Alloc)
    (hoff : (field = "len" ∧ off = 552) ∨ (field = "cap" ∧ off = 560))
    (hdoff : d.offset = base)
    (hlook : h.lookup d.alloc = some a)
    (hext : base + 568 ≤ a.extent)
    (hbytes : ∀ k, k < 8 → a.bytes (base + off + k) =
      UInt8.ofNat (Nat.shiftRight val (8 * k)))
    (hinit : ∀ k, k < 8 → a.init (base + off + k) = true)
    (hval : val < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy field h =
      .ok (.scalar (.int false 64 val)) := by
  rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
    have huninit : Ptr.uninit? a (base + 552) 8 = none := by
      apply uninit?_none_of_readable_range
      intro k hk
      have hk8 : k < 8 := hk
      have hi := hinit k hk8
      have hbd : base + 552 + k < a.extent := by omega
      simp [Alloc.readable, Alloc.inBounds, hbd, hi]
    have hbytes8 : Ptr.bytesNat a (base + 552) 8 = val := by
      apply bytesNat_eq_of_shift8 (a := a) (base := base + 552) (v := val)
      · intro k hk
        have hk8 : k < 8 := hk
        simpa [Nat.add_assoc] using hbytes k hk8
      · exact hval
    have hfault : Ptr.readFault?
        { alloc := d.alloc, offset := d.offset + 552, elem := .u64,
          isConst := d.isConst, many := false } h 0 = none := by
      have hbd : base + 552 + 8 ≤ a.extent := by omega
      simp [Ptr.readFault?, hcore, hlook, hdoff, hbd, huninit]
    have hread : Ptr.read?
        { alloc := d.alloc, offset := d.offset + 552, elem := .u64,
          isConst := d.isConst, many := false } h 0 = .ok val := by
      unfold Ptr.read?
      rw [hfault]
      simp [hlook, hdoff, hcore, hbytes8]
    have hof : Val.ofIntAt? Ty.usize val =
        some (.scalar (.int false 64 val)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hval]
    have hrv : PtrOps.readVal?
        { alloc := d.alloc, offset := d.offset + 552, elem := .u64,
          isConst := d.isConst, many := false } Ty.usize h 0 =
        .ok (.scalar (.int false 64 val)) := by
      simp [PtrOps.readVal?, hcore, Ty.byteSize?, Ty.usize, hread, hof]
    unfold readPtrField?
    simp [appendByteProgram, bufferTy, bufferFields, bufferLayout,
      LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?,
      liftAccessExcept, hrv]
  · have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
    have huninit : Ptr.uninit? a (base + 560) 8 = none := by
      apply uninit?_none_of_readable_range
      intro k hk
      have hk8 : k < 8 := hk
      have hi := hinit k hk8
      have hbd : base + 560 + k < a.extent := by omega
      simp [Alloc.readable, Alloc.inBounds, hbd, hi]
    have hbytes8 : Ptr.bytesNat a (base + 560) 8 = val := by
      apply bytesNat_eq_of_shift8 (a := a) (base := base + 560) (v := val)
      · intro k hk
        have hk8 : k < 8 := hk
        simpa [Nat.add_assoc] using hbytes k hk8
      · exact hval
    have hfault : Ptr.readFault?
        { alloc := d.alloc, offset := d.offset + 560, elem := .u64,
          isConst := d.isConst, many := false } h 0 = none := by
      have hbd : base + 560 + 8 ≤ a.extent := by omega
      simp [Ptr.readFault?, hcore, hlook, hdoff, hbd, huninit]
    have hread : Ptr.read?
        { alloc := d.alloc, offset := d.offset + 560, elem := .u64,
          isConst := d.isConst, many := false } h 0 = .ok val := by
      unfold Ptr.read?
      rw [hfault]
      simp [hlook, hdoff, hcore, hbytes8]
    have hof : Val.ofIntAt? Ty.usize val =
        some (.scalar (.int false 64 val)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hval]
    have hrv : PtrOps.readVal?
        { alloc := d.alloc, offset := d.offset + 560, elem := .u64,
          isConst := d.isConst, many := false } Ty.usize h 0 =
        .ok (.scalar (.int false 64 val)) := by
      simp [PtrOps.readVal?, hcore, Ty.byteSize?, Ty.usize, hread, hof]
    unfold readPtrField?
    simp [appendByteProgram, bufferTy, bufferFields, bufferLayout,
      LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?,
      liftAccessExcept, hrv]

private theorem appendBufferAlloc_readable_slot (base slot k : Nat) (hk : k < 8) :
    (appendBufferAlloc base slot 0 0).readable (base + 512 + k) = true := by
  have hbd : base + 512 + k < (appendBufferAlloc base slot 0 0).extent := by
    simp [appendBufferAlloc]
    omega
  have hi : (appendBufferAlloc base slot 0 0).init (base + 512 + k) = true := by
    simp [appendBufferAlloc]
    omega
  simp [Alloc.readable, Alloc.inBounds, hbd, hi]

private theorem appendBufferAlloc_readable_len (base slot len cap k : Nat) (hk : k < 8) :
    (appendBufferAlloc base slot len cap).readable (base + 552 + k) = true := by
  have hbd : base + 552 + k < (appendBufferAlloc base slot len cap).extent := by
    simp [appendBufferAlloc]
    omega
  have hi : (appendBufferAlloc base slot len cap).init (base + 552 + k) = true := by
    simp [appendBufferAlloc]
    omega
  simp [Alloc.readable, Alloc.inBounds, hbd, hi]

private theorem appendBufferAlloc_readable_cap (base slot len cap k : Nat) (hk : k < 8) :
    (appendBufferAlloc base slot len cap).readable (base + 560 + k) = true := by
  have hbd : base + 560 + k < (appendBufferAlloc base slot len cap).extent := by
    simp [appendBufferAlloc]
    omega
  have hi : (appendBufferAlloc base slot len cap).init (base + 560 + k) = true := by
    simp [appendBufferAlloc]
    omega
  simp [Alloc.readable, Alloc.inBounds, hbd, hi]

private theorem appendBufferHeap_read_heap (allocId base slot len cap : Nat)
    (d : PtrDesc) (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hslot : slot < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "heap"
      (appendBufferHeap allocId base slot len cap) =
      .ok (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
  apply readPtrField_heap_of (h := appendBufferHeap allocId base slot len cap)
    (d := d) (base := base) (slot := slot)
    (a := appendBufferAlloc base slot len cap) hdoff ?_ ?_ ?_ ?_ hslot
  · rw [hdalloc]
    exact appendBufferHeap_lookup allocId base slot len cap
  · simp [appendBufferAlloc]
  · intro k hk
    have hk8 : k < 8 := hk
    have h1 : base + 512 ≤ base + 512 + k := by omega
    have h2 : base + 512 + k < base + 520 := by omega
    have hsub : base + 512 + k - (base + 512) = k := by omega
    have hnl : ¬ (base + 552 ≤ base + 512 + k ∧ base + 512 + k < base + 560) := by omega
    have hnc : ¬ (base + 560 ≤ base + 512 + k ∧ base + 512 + k < base + 568) := by omega
    simp [appendBufferAlloc, h1, h2, hnl, hnc, hsub]
  · intro k hk
    have hk8 : k < 8 := hk
    simp [appendBufferAlloc]
    omega

private theorem appendBufferHeap_read_len (allocId base slot len cap : Nat)
    (d : PtrDesc) (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hlen : len < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "len"
      (appendBufferHeap allocId base slot len cap) =
      .ok (.scalar (.int false 64 len)) := by
  apply readPtrField_usize_at (h := appendBufferHeap allocId base slot len cap)
    (d := d) (field := "len") (base := base) (off := 552) (val := len)
    (a := appendBufferAlloc base slot len cap) (Or.inl ⟨rfl, rfl⟩) hdoff ?_ ?_ ?_ ?_ hlen
  · rw [hdalloc]
    exact appendBufferHeap_lookup allocId base slot len cap
  · simp [appendBufferAlloc]
  · intro k hk
    have hk8 : k < 8 := hk
    have h1 : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by omega
    have h2 : base + 552 ≤ base + 552 + k ∧ base + 552 + k < base + 560 := by omega
    have h3 : ¬ (base + 560 ≤ base + 552 + k ∧ base + 552 + k < base + 568) := by omega
    have hsub : base + 552 + k - (base + 552) = k := by omega
    simp [appendBufferAlloc, h1, h2, h3, hsub]
  · intro k hk
    have hk8 : k < 8 := hk
    simp [appendBufferAlloc]
    omega

private theorem appendBufferHeap_read_cap (allocId base slot len cap : Nat)
    (d : PtrDesc) (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hcap : cap < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "cap"
      (appendBufferHeap allocId base slot len cap) =
      .ok (.scalar (.int false 64 cap)) := by
  apply readPtrField_usize_at (h := appendBufferHeap allocId base slot len cap)
    (d := d) (field := "cap") (base := base) (off := 560) (val := cap)
    (a := appendBufferAlloc base slot len cap) (Or.inr ⟨rfl, rfl⟩) hdoff ?_ ?_ ?_ ?_ hcap
  · rw [hdalloc]
    exact appendBufferHeap_lookup allocId base slot len cap
  · simp [appendBufferAlloc]
  · intro k hk
    have hk8 : k < 8 := hk
    have h1 : ¬ (base + 512 ≤ base + 560 + k ∧ base + 560 + k < base + 520) := by omega
    have h2 : ¬ (base + 552 ≤ base + 560 + k ∧ base + 560 + k < base + 560) := by omega
    have h3 : base + 560 ≤ base + 560 + k ∧ base + 560 + k < base + 568 := by omega
    have hsub : base + 560 + k - (base + 560) = k := by omega
    simp [appendBufferAlloc, h1, h2, h3, hsub]
  · intro k hk
    have hk8 : k < 8 := hk
    simp [appendBufferAlloc]
    omega

/-! ## Byte and field writes -/

private theorem writeVal_u8
    (h : Heap) (d : PtrDesc) (a : Alloc) (i n : Nat)
    (helem : d.elem = .u8)
    (hconst : d.isConst = false)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + i + 1 ≤ a.extent)
    (hn : n ≤ 255) :
    PtrOps.writeVal? d Ty.u8 h i (.scalar (.int false 8 n)) =
      .ok (heapWrite h d.alloc (d.offset + i) n 1) := by
  have hbytes : Ty.u8.byteSize? = some 1 := rfl
  have hmax : Ty.maxValue? Ty.u8 = some 255 := rfl
  have hdbytes : d.elem.bytes = 1 := by rw [helem]; rfl
  have hfault : Ptr.writeFault? d h i = none := by
    simp [Ptr.writeFault?, hconst, hlook, hdbytes, hbound]
  have hwrite : Ptr.write? d h i n =
      .ok (Ptr.storeLoop h d.alloc (d.offset + i * d.elem.bytes) n d.elem.bytes 0) := by
    simp [Ptr.write?, hfault]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, hmax]
  rw [if_pos hdbytes.symm]
  rw [if_pos hn]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h d.alloc a hlook
    (d.offset + i * d.elem.bytes) n d.elem.bytes 0 (Nat.zero_le _)]
  simp [heapWrite, hlook, hdbytes, Nat.mul_one]

private theorem writeVal_usize
    (h : Heap) (d : PtrDesc) (a : Alloc) (i val : Nat)
    (helem : d.elem = .u64)
    (hconst : d.isConst = false)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + i * 8 + 8 ≤ a.extent)
    (hval : val ≤ 2 ^ 64 - 1) :
    PtrOps.writeVal? d Ty.usize h i (.scalar (.int false 64 val)) =
      .ok (heapWrite h d.alloc (d.offset + i * 8) val 8) := by
  have hbytes : Ty.usize.byteSize? = some 8 := rfl
  have hmax : Ty.maxValue? Ty.usize = some (2 ^ 64 - 1) := rfl
  have hdbytes : d.elem.bytes = 8 := by rw [helem]; rfl
  have hfault : Ptr.writeFault? d h i = none := by
    simp [Ptr.writeFault?, hconst, hlook, hdbytes, hbound]
  have hwrite : Ptr.write? d h i val =
      .ok (Ptr.storeLoop h d.alloc (d.offset + i * d.elem.bytes) val d.elem.bytes 0) := by
    simp [Ptr.write?, hfault]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, hmax]
  rw [if_pos hdbytes.symm]
  rw [if_pos hval]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h d.alloc a hlook
    (d.offset + i * d.elem.bytes) val d.elem.bytes 0 (Nat.zero_le _)]
  simp [heapWrite, hlook, hdbytes, Nat.mul_one]

private theorem storePtrField_len
    (h : Heap) (d : PtrDesc) (a : Alloc) (val : Nat)
    (hconst : d.isConst = false)
    (hlook : h.lookup d.alloc = some a)
    (hbound : d.offset + 560 ≤ a.extent)
    (hval : val < 2 ^ 64) :
    storePtrField? appendByteProgram d bufferTy "len"
        (.scalar (.int false 64 val)) h =
      .ok (heapWrite h d.alloc (d.offset + 552) val 8) := by
  have hbound' : d.offset + 552 + 0 * 8 + 8 ≤ a.extent := by omega
  have hw : PtrOps.writeVal?
      { alloc := d.alloc, offset := d.offset + 552, elem := .u64,
        isConst := d.isConst, many := false }
      Ty.usize h 0 (.scalar (.int false 64 val)) =
      .ok (heapWrite h d.alloc (d.offset + 552) val 8) := by
    have h0 := writeVal_usize (h := h)
      (d := { alloc := d.alloc, offset := d.offset + 552, elem := .u64,
              isConst := d.isConst, many := false })
      (a := a) (i := 0) (val := val) rfl hconst (by simpa using hlook)
      hbound' (by omega)
    simpa using h0
  unfold storePtrField?
  simp [appendByteProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.toCoreTy?, Ty.byteSize?, Ty.usize,
    liftAccessExcept, hw]

/-! ## Statement and expression evaluation helpers -/

private theorem runTask_stmt_store_manyPtr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (base idx rhs : Expr)
    (d : PtrDesc) (elem : Ty) (i : Nat) (vi vv : Val)
    (st1 st2 st3 : State) (h' : Heap)
    (hbase : runTask p o fuel (.expr st base) = .ev (.ok (.manyPtr d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) = .ev (.ok vi st2))
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok vv st3))
    (hi : vi.asNat? = some i)
    (hw : PtrOps.writeVal? d elem st3.heap i vv = .ok h') :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.normal { st3 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hrhs, hi, hw]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_seq_errored (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (code : Nat) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.errored code st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.errored code st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem runTask_stmt_skip_succ (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr) (t e : Stmt) (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st')) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) =
      runTask p o fuel (.stmt st' t) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hcond, Val.asBool?]

private theorem runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr) (t e : Stmt) (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st')) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) =
      runTask p o fuel (.stmt st' e) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hcond, Val.asBool?]

private theorem runTask_stmt_block_normal (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.normal { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp only [TaskRes.asExit, hbody]
  rw [hdefers, List.reverse_nil]
  rw [runTask_defers_nil_succ p o F { st' with defers := [] } false]
  simp [TaskRes.asDefs]

private theorem runTask_stmt_block_errored (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (code : Nat) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.errored code st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.errored code { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp only [TaskRes.asExit, hbody]
  rw [hdefers, List.reverse_nil]
  rw [runTask_defers_nil_succ p o F { st' with defers := [] } true]
  simp [TaskRes.asDefs]

private theorem runTask_expr_tryE_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a : Expr) (t : Ty) (x : Val)
    (h : runTask p o fuel (.expr st a) = .ev (.ok (.ok t x) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.ok x st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem runTask_expr_tryE_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet)
    (a : Expr) (t : Ty) (code : Nat)
    (h : runTask p o fuel (.expr st a) = .ev (.ok (.err t code) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs a)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem runTask_stmt_exprStmt_normal (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (e : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) = .ex (.normal st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem runTask_stmt_exprStmt_errored (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (e : Expr) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.err code st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) = .ex (.errored code st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem runTask_expr_callExtern_result (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (fid : Nat) (ty : Ty)
    (args : List Expr) (vs : List Val) (r : Except Nat (Val × Heap))
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : o.call fid vs st1.heap = some r) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      match r with
      | .ok (v, h') => .ev (.ok v { st1 with heap := h' })
      | .error e => .ev (.err e st1) := by
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      rw [runTask.eq_def]
      simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]
  | error e =>
      rw [runTask.eq_def]
      simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_expr_orelse_none (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (t : Ty) (e d : Expr)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t none) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      runTask p o fuel (.expr st' d) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem runTask_expr_orelse_some (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (t : Ty) (e d : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t (some v)) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem runTask_expr_call (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (st1 : State) (v : Val) (st2 : State)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : (runTask p o fuel (.call fid vs st1)).asRun = .ok v st2) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.ok v st2) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem runTask_expr_field (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty)
    (base : Expr) (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hread : readPtrField? p d elemTy name st1.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem runTask_stmt_storeField_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (bty : Ty)
    (field : String) (rhs : Expr) (d : PtrDesc) (elemTy : Ty) (vv : Val)
    (st1 st2 : State) (b : Binding) (h' : Heap)
    (hbase : runTask p o fuel (.expr st (.local s x bty)) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hrhs : runTask p o fuel (.expr st1 rhs) = .ev (.ok vv st2))
    (hlook : Env.lookup st2.env x = some b)
    (hstore : storePtrField? p d elemTy field vv st2.heap = .ok h') :
    runTask p o (fuel + 1)
        (.stmt st (.storeField s (.local s x bty) field rhs)) =
      .ex (.normal { st2 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hrhs, hlook, hstore]

private theorem runTask_call_normal_errorUnion_unit
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs .unit)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.normal st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.ok f.ret (.scalar .unit))
        { st' with env := st.env, defers := st.defers }) := by
  have hne : ((Ty.errorUnion errs .unit : Ty) == .unit) = false := by
    show tyEqD (.errorUnion errs .unit) .unit = false
    rfl
  rw [runTask.eq_def]
  simp only [hfunc, hlen, TaskRes.asExit, hbody]
  rw [hret]
  simp [hne]

private theorem runTask_call_errored_errorUnion
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (code : Nat) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hcontains : errs.contains code = true)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.errored code st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.err f.ret code)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hcontains, TaskRes.asExit]

/-- Evaluate the `if (self.len >= self.cap)` condition at fuel 96. -/
private theorem appendCond_eval
    (o : ExternOracle) (st : State) (d : PtrDesc) (selfVal : Val) (len cap : Nat)
    (henv : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (hself : selfVal = .singlePtr d bufferTy)
    (hlenRead : readPtrField? appendByteProgram d bufferTy "len" st.heap =
      .ok (.scalar (.int false 64 len)))
    (hcapRead : readPtrField? appendByteProgram d bufferTy "cap" st.heap =
      .ok (.scalar (.int false 64 cap))) :
    runTask appendByteProgram o 96 (.expr st appendCond) =
      .ev (.ok (.scalar (.bool (decide (cap ≤ len)))) st) := by
  have hloc : runTask appendByteProgram o 94
      (.expr st appendSelfExpr) =
      .ev (.ok (.singlePtr d bufferTy) st) := by
    have h := runTask_expr_local appendByteProgram o 93 st s100 0
      (.ptr false bufferTy) ⟨0, selfVal, .const⟩ henv
    simpa [appendSelfExpr, hself] using h
  have hlenF : runTask appendByteProgram o 95
      (.expr st appendLenField) =
      .ev (.ok (.scalar (.int false 64 len)) st) := by
    have h := runTask_expr_field appendByteProgram o 94 st st s100 Ty.usize
      appendSelfExpr "len" d bufferTy (.scalar (.int false 64 len))
      hloc hlenRead
    simpa [appendLenField] using h
  have hcapF : runTask appendByteProgram o 95
      (.expr st appendCapField) =
      .ev (.ok (.scalar (.int false 64 cap)) st) := by
    have h := runTask_expr_field appendByteProgram o 94 st st s100 Ty.usize
      appendSelfExpr "cap" d bufferTy (.scalar (.int false 64 cap))
      hloc hcapRead
    simpa [appendCapField] using h
  have hbin : runTask appendByteProgram o 96 (.expr st appendCond) =
      .ev (.ok (.scalar (.bool (decide (cap ≤ len)))) st) := by
    have hr : evalBin .ge (.scalar (.int false 64 len)) (.scalar (.int false 64 cap)) =
        .ok (.scalar (.bool (decide (cap ≤ len)))) := by
      simp [evalBin, Val.asNat?]
    have h := runTask_expr_binop appendByteProgram o 95 st s100 .bool .ge
      appendLenField appendCapField (.scalar (.int false 64 len))
      (.scalar (.int false 64 cap)) (.scalar (.bool (decide (cap ≤ len))))
      hlenF hcapF hr
    simpa [appendCond] using h
  exact hbin

/-- The tail of `appendByte` after the capacity check: store the byte at
`base()[len]`, then increment `len`.  The two field reads and the byte write
are the caller's obligations; the increment uses the post-byte-write heap. -/
private theorem appendTail_eval
    (o : ExternOracle) (st : State) (d : PtrDesc) (bd : PtrDesc)
    (selfVal bVal : Val) (len b : Nat) (hByte hLen : Heap)
    (henv0 : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (henv1 : Env.lookup st.env 1 = some ⟨1, bVal, .const⟩)
    (hself : selfVal = .singlePtr d bufferTy)
    (hbval : bVal = .scalar (.int false 8 b))
    (hbase : runTask appendByteProgram o 95
      (.expr st appendBaseCall) =
        .ev (.ok (.manyPtr bd Ty.u8) st))
    (hlenIdx : readPtrField? appendByteProgram d bufferTy "len" st.heap =
      .ok (.scalar (.int false 64 len)))
    (hwriteByte : PtrOps.writeVal? bd Ty.u8 st.heap len bVal = .ok hByte)
    (hlenAfter : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 len)))
    (hlenSucc : len + 1 < 2 ^ 64)
    (hstoreLen : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (len + 1))) hByte = .ok hLen) :
    runTask appendByteProgram o 97
        (.stmt st (.seq s100 appendStoreByte
          (.seq s100 appendIncLen (.skip s100)))) =
      .ex (.normal { st with heap := hLen }) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  -- store byte statement at fuel 96
  have hloc95 : runTask p oo 94 (.expr st appendSelfExpr) =
      .ev (.ok (.singlePtr d bufferTy) st) := by
    have h := runTask_expr_local p oo 93 st s100 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ henv0
    simpa [appendSelfExpr, hself] using h
  have hlen95 : runTask p oo 95 (.expr st appendLenField) =
      .ev (.ok (.scalar (.int false 64 len)) st) := by
    have h := runTask_expr_field p oo 94 st st s100 Ty.usize
      appendSelfExpr "len" d bufferTy (.scalar (.int false 64 len))
      hloc95 hlenIdx
    simpa [appendLenField] using h
  have hb95 : runTask p oo 95 (.expr st appendByteExpr) =
      .ev (.ok bVal st) := by
    have h := runTask_expr_local p oo 94 st s100 1 Ty.u8
      ⟨1, bVal, .const⟩ henv1
    simpa [appendByteExpr] using h
  have hstore : runTask p oo 96 (.stmt st appendStoreByte) =
      .ex (.normal { st with heap := hByte }) := by
    have h := runTask_stmt_store_manyPtr p oo 95 st s100
      appendBaseCall appendLenField appendByteExpr bd Ty.u8 len
      (.scalar (.int false 64 len)) bVal st st st hByte
      hbase hlen95 hb95 rfl hwriteByte
    simpa [appendStoreByte] using h
  let stByte : State := { st with heap := hByte }
  -- increment statement at fuel 95 on stByte
  have hlocB95 : runTask p oo 94 (.expr stByte appendSelfExpr) =
      .ev (.ok (.singlePtr d bufferTy) stByte) := by
    have henv0B : Env.lookup stByte.env 0 = some ⟨0, selfVal, .const⟩ := henv0
    have h := runTask_expr_local p oo 93 stByte s100 0
      (.ptr false bufferTy) ⟨0, selfVal, .const⟩ henv0B
    simpa [appendSelfExpr, hself] using h
  have hlen93 : runTask p oo 93 (.expr stByte appendLenField) =
      .ev (.ok (.scalar (.int false 64 len)) stByte) := by
    have hloc92 : runTask p oo 92 (.expr stByte appendSelfExpr) =
        .ev (.ok (.singlePtr d bufferTy) stByte) := by
      have henv0B : Env.lookup stByte.env 0 = some ⟨0, selfVal, .const⟩ := henv0
      have h := runTask_expr_local p oo 91 stByte s100 0
        (.ptr false bufferTy) ⟨0, selfVal, .const⟩ henv0B
      simpa [appendSelfExpr, hself] using h
    have h := runTask_expr_field p oo 92 stByte stByte s100 Ty.usize
      appendSelfExpr "len" d bufferTy (.scalar (.int false 64 len))
      hloc92 hlenAfter
    simpa [appendLenField] using h
  have hlit93 : runTask p oo 93
      (.expr stByte (.intLit s100 Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stByte) := by
    apply runTask_expr_intLit p oo 92 stByte s100 Ty.usize 1
      (.scalar (.int false 64 1))
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize]
  have hbin94 : runTask p oo 94
      (.expr stByte
        (.binop s100 Ty.usize .add appendLenField
          (.intLit s100 Ty.usize 1))) =
      .ev (.ok (.scalar (.int false 64 (len + 1))) stByte) := by
    have hr : evalBin .add (.scalar (.int false 64 len))
        (.scalar (.int false 64 1)) =
        .ok (.scalar (.int false 64 (len + 1))) := by
      simp [evalBin, Val.ty?, Val.asNat?, Ty.usize, hlenSucc,
        Val.ofIntAt?, SVal.ofIntAt?]
    have h := runTask_expr_binop p oo 93 stByte s100 Ty.usize .add
      appendLenField (.intLit s100 Ty.usize 1)
      (.scalar (.int false 64 len)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (len + 1))) hlen93 hlit93 hr
    exact h
  have hinc : runTask p oo 95 (.stmt stByte appendIncLen) =
      .ex (.normal { stByte with heap := hLen }) := by
    have h := runTask_stmt_storeField_ptr p oo 94 stByte s100 0
      (.ptr false bufferTy) "len"
      (.binop s100 Ty.usize .add appendLenField
        (.intLit s100 Ty.usize 1))
      d bufferTy (.scalar (.int false 64 (len + 1))) stByte stByte
      ⟨0, selfVal, .const⟩ hLen
      (by simpa [appendSelfExpr] using hlocB95) hbin94
      (by simpa [stByte] using henv0) hstoreLen
    simpa [appendIncLen, appendSelfExpr] using h
  have hskip95 : runTask p oo 95
      (.stmt { stByte with heap := hLen } (.skip s100)) =
      .ex (.normal { stByte with heap := hLen }) :=
    runTask_stmt_skip_succ p oo 94 { stByte with heap := hLen } s100
  have hrest2 : runTask p oo 96
      (.stmt stByte (.seq s100 appendIncLen (.skip s100))) =
      .ex (.normal { stByte with heap := hLen }) := by
    exact runTask_stmt_seq p oo 95 stByte s100 appendIncLen (.skip s100)
      { stByte with heap := hLen } _ hinc hskip95
  have htail : runTask p oo 97
      (.stmt st (.seq s100 appendStoreByte
        (.seq s100 appendIncLen (.skip s100)))) =
      .ex (.normal { st with heap := hLen }) := by
    have h := runTask_stmt_seq p oo 96 st s100 appendStoreByte
      (.seq s100 appendIncLen (.skip s100)) stByte _ hstore hrest2
    have hst : stByte = { st with heap := hByte } := rfl
    have hfinal : ({ stByte with heap := hLen } : State) =
        { st with heap := hLen } := by
      simp [stByte]
    simpa [hfinal] using h
  exact htail

private theorem append_bne_self (t : Ty) : (t != t) = false := by
  have h : (t != t) = (!(t == t)) := rfl
  rw [h, ty_beq_self t]
  rfl

private def bufferBaseHeapFieldExpr : Expr :=
  .field s100 (.optional (.manyPtr false Ty.u8))
    (.local s100 0 (.ptr false bufferTy)) "heap"

private def bufferBaseStorageFieldExpr : Expr :=
  .field s100 (.array 512 Ty.u8)
    (.local s100 0 (.ptr false bufferTy)) "storage"

private def bufferBaseAddrExpr : Expr :=
  .addrOf s100 (.ptr false (.array 512 Ty.u8)) bufferBaseStorageFieldExpr

private def bufferBaseCast1Expr : Expr :=
  .cast s100 .ptrCast (.manyPtr false Ty.u8) bufferBaseAddrExpr

private def bufferBaseDefaultExpr : Expr :=
  .cast s100 .ascribe (.manyPtr false Ty.u8) bufferBaseCast1Expr

private def bufferBaseOrelseExpr : Expr :=
  .orelseE s100 (.manyPtr false Ty.u8) bufferBaseHeapFieldExpr
    bufferBaseDefaultExpr

private def appendEntryState (allocId base slot len cap b : Nat) : State :=
  { appendBufferState allocId base slot len cap with
      env := Env.ofParams appendByteFunc.params
        [appendBufferReceiver allocId base, appendByteVal b],
      defers := [] }

private theorem appendEntryState_lookup0 (allocId base slot len cap b : Nat) :
    Env.lookup (appendEntryState allocId base slot len cap b).env 0 =
      some ⟨0, appendBufferReceiver allocId base, .const⟩ := by
  simp [appendEntryState, appendBufferState, appendByteFunc, Env.ofParams,
    Env.lookup]

private theorem appendEntryState_lookup1 (allocId base slot len cap b : Nat) :
    Env.lookup (appendEntryState allocId base slot len cap b).env 1 =
      some ⟨1, appendByteVal b, .const⟩ := by
  simp [appendEntryState, appendBufferState, appendByteFunc, Env.ofParams,
    Env.lookup]

private theorem heapWrite_lookup_extent (h : Heap) (id wbase wv wn : Nat)
    (a0 : Alloc) (hlook : h.lookup id = some a0) :
    ∃ a', (heapWrite h id wbase wv wn).lookup id = some a' ∧
      a'.extent = a0.extent := by
  have hlookAllocs : h.allocs id = some a0 := hlook
  refine ⟨{ a0 with
    bytes := fun j => if j < wbase + wn ∧ wbase ≤ j then
        UInt8.ofNat (Nat.shiftRight wv (8 * (j - wbase)))
      else a0.bytes j,
    init := fun j => if j < wbase + wn ∧ wbase ≤ j then true else a0.init j },
    ?_, rfl⟩
  simp [heapWrite, hlookAllocs, Heap.setAlloc, Heap.lookup]

private theorem readPtrField_len_after_heapWrite
    (h : Heap) (d : PtrDesc) (base slot len cap wbase wv wn : Nat)
    (hdoff : d.offset = base)
    (hlook : h.lookup d.alloc = some (appendBufferAlloc base slot len cap))
    (hdisj : wbase + wn ≤ base + 552 ∨ base + 560 ≤ wbase)
    (hlen : len < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "len"
      (heapWrite h d.alloc wbase wv wn) =
      .ok (.scalar (.int false 64 len)) := by
  let a := appendBufferAlloc base slot len cap
  let a' : Alloc :=
    { a with
      bytes := fun j => if j < wbase + wn ∧ wbase ≤ j then
          UInt8.ofNat (Nat.shiftRight wv (8 * (j - wbase)))
        else a.bytes j,
      init := fun j => if j < wbase + wn ∧ wbase ≤ j then true else a.init j }
  have hlookAllocs : h.allocs d.alloc = some (appendBufferAlloc base slot len cap) := hlook
  have hlook' : (heapWrite h d.alloc wbase wv wn).lookup d.alloc = some a' := by
    simp [heapWrite, hlookAllocs, a', a, Heap.setAlloc, Heap.lookup]
  have hext' : base + 568 ≤ a'.extent := by
    simp [a', a, appendBufferAlloc]
  have hbytes' : ∀ k, k < 8 → a'.bytes (base + 552 + k) =
      UInt8.ofNat (Nat.shiftRight len (8 * k)) := by
    intro k hk
    have hnot : ¬ (base + 552 + k < wbase + wn ∧ wbase ≤ base + 552 + k) := by
      rcases hdisj with h | h <;> omega
    have h1 : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by omega
    have h2 : base + 552 ≤ base + 552 + k ∧ base + 552 + k < base + 560 := by omega
    have h3 : ¬ (base + 560 ≤ base + 552 + k ∧ base + 552 + k < base + 568) := by omega
    have hsub : base + 552 + k - (base + 552) = k := by omega
    simp [a', a, appendBufferAlloc, hnot, h1, h2, h3, hsub]
  have hinit' : ∀ k, k < 8 → a'.init (base + 552 + k) = true := by
    intro k hk
    have hnot : ¬ (base + 552 + k < wbase + wn ∧ wbase ≤ base + 552 + k) := by
      rcases hdisj with h | h <;> omega
    simp [a', a, appendBufferAlloc, hnot]
    omega
  exact readPtrField_usize_at (h := heapWrite h d.alloc wbase wv wn)
    (d := d) (field := "len") (base := base) (off := 552) (val := len)
    (a := a') (Or.inl ⟨rfl, rfl⟩) hdoff hlook' hext' hbytes' hinit' hlen

private theorem appendEnsureCall_eval
    (o : ExternOracle) (st : State) (selfVal : Val)
    (henv0 : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (r : Except Nat (Val × Heap))
    (hcall : o.call 1000 [selfVal, .scalar (.int false 64 1)] st.heap = some r) :
    runTask appendByteProgram o 94 (.expr st appendEnsureCall) =
      match r with
      | .ok (v, h') => .ev (.ok v { st with heap := h' })
      | .error e => .ev (.err e st) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  have hself92 : runTask p oo 92 (.expr st appendSelfExpr) =
      .ev (.ok selfVal st) := by
    have h := runTask_expr_local p oo 91 st s100 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ henv0
    simpa [appendSelfExpr] using h
  have hlit91 : runTask p oo 91
      (.expr st (.intLit s100 Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) := by
    apply runTask_expr_intLit p oo 90 st s100 Ty.usize 1
      (.scalar (.int false 64 1))
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize]
  have hnil91 : runTask p oo 91 (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil p oo 90 st
  have hrest92 : runTask p oo 92
      (.args st [.intLit s100 Ty.usize 1]) =
      .evArgs (.ok [.scalar (.int false 64 1)] st) :=
    runTask_args_cons p oo 91 st (.intLit s100 Ty.usize 1) []
      (.scalar (.int false 64 1)) st [] st hlit91 hnil91
  have hargs93 : runTask p oo 93
      (.args st [appendSelfExpr, .intLit s100 Ty.usize 1]) =
      .evArgs (.ok [selfVal, .scalar (.int false 64 1)] st) :=
    runTask_args_cons p oo 92 st appendSelfExpr
      [.intLit s100 Ty.usize 1] selfVal st
      [.scalar (.int false 64 1)] st hself92 hrest92
  have h := runTask_expr_callExtern_result p oo 93 st st s100 1000
    appendEncodeErrorVoidTy [appendSelfExpr, .intLit s100 Ty.usize 1]
    [selfVal, .scalar (.int false 64 1)] r hargs93 hcall
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      simpa [p, oo, appendEnsureCall] using h
  | error e =>
      simpa [p, oo, appendEnsureCall] using h

private theorem appendBaseCall_finish
    (o : ExternOracle) (st stB : State) (selfVal v : Val)
    (henv : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (hstB : stB = { st with env := Env.ofParams bufferBaseFunc.params [selfVal], defers := [] })
    (horelse : runTask appendByteProgram o 91 (.expr stB bufferBaseOrelseExpr) =
      .ev (.ok v stB))
    (hty : v.hasTy bufferBaseFunc.ret = true) :
    runTask appendByteProgram o 95 (.expr st appendBaseCall) =
      .ev (.ok v st) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  have hret : runTask p oo 92 (.stmt stB bufferBaseFunc.body) =
      .ex (.returned v stB) := by
    have h := runTask_stmt_ret p oo 91 stB s100 bufferBaseOrelseExpr v stB horelse
    have hbody : bufferBaseFunc.body = .ret s100 bufferBaseOrelseExpr := rfl
    simpa [hbody] using h
  have hdefers : stB.defers = [] := by simp [hstB]
  have hde : { stB with defers := [] } = stB := by
    rw [← hdefers]
  have hblock : runTask p oo 93
      (.stmt stB (Stmt.block bufferBaseFunc.span bufferBaseFunc.body)) =
      .ex (.returned v stB) := by
    have h := runTask_stmt_block_returned p oo 91 stB bufferBaseFunc.span
      bufferBaseFunc.body v stB (by rw [hde]; exact hret) hdefers
    have hst : ({ stB with defers := stB.defers } : State) = stB := by
      cases stB
      rfl
    simpa [hst] using h
  have hfunc : p.func? 0 = some bufferBaseFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hlen : ([selfVal] : List Val).length = bufferBaseFunc.params.length := by
    simp [bufferBaseFunc]
  have hblockCall : runTask p oo 93
      (.stmt { st with env := Env.ofParams bufferBaseFunc.params [selfVal], defers := [] }
        (Stmt.block bufferBaseFunc.span bufferBaseFunc.body)) =
      .ex (.returned v stB) := by
    rw [← hstB]
    exact hblock
  have hcallrun : runTask p oo 94 (.call 0 [selfVal] st) =
      .run (.ok v { stB with env := st.env, defers := st.defers }) :=
    runTask_call_returned p oo 93 0 [selfVal] st bufferBaseFunc v stB
      hfunc hlen hblockCall hty
  have hloc93 : runTask p oo 93 (.expr st appendSelfExpr) =
      .ev (.ok selfVal st) := by
    have h := runTask_expr_local p oo 92 st s100 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ henv
    simpa [appendSelfExpr] using h
  have hnil93 : runTask p oo 93 (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil p oo 92 st
  have hargs94 : runTask p oo 94 (.args st [appendSelfExpr]) =
      .evArgs (.ok [selfVal] st) :=
    runTask_args_cons p oo 93 st appendSelfExpr [] selfVal st [] st hloc93 hnil93
  have hr : ({ stB with env := st.env, defers := st.defers } : State) = st := by
    rw [hstB]
  have hcallAs : (runTask p oo 94 (.call 0 [selfVal] st)).asRun =
      .ok v st := by
    rw [hcallrun]
    simp only [TaskRes.asRun]
    rw [hr]
  have hexpr := runTask_expr_call p oo 94 st s100 0 (.manyPtr false Ty.u8)
    [appendSelfExpr] [selfVal] st v st hargs94 hcallAs
  simpa [p, oo, appendBaseCall] using hexpr

private theorem appendBaseCall_none
    (o : ExternOracle) (st : State) (d : PtrDesc) (alloc base : Nat)
    (selfVal : Val)
    (henv : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (hself : selfVal = .singlePtr d bufferTy)
    (hd : d = { alloc := alloc, offset := base, elem := .u8, isConst := false, many := false })
    (hfield : readPtrField? appendByteProgram d bufferTy "heap" st.heap =
      .ok (.opt (.manyPtr false Ty.u8) none)) :
    runTask appendByteProgram o 95 (.expr st appendBaseCall) =
      .ev (.ok (.manyPtr { alloc := alloc, offset := base, elem := .u8, isConst := false, many := true } Ty.u8) st) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let stB : State :=
    { st with env := Env.ofParams bufferBaseFunc.params [selfVal], defers := [] }
  have hlookB : Env.lookup stB.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stB, bufferBaseFunc, Env.ofParams, Env.lookup]
  have hdconst : d.isConst = false := by rw [hd]
  have hself' : selfVal = .singlePtr d bufferTy := hself
  have hfieldExpr90 : runTask p oo 90 (.expr stB bufferBaseHeapFieldExpr) =
      .ev (.ok (.opt (.manyPtr false Ty.u8) none) stB) := by
    have hloc89 : runTask p oo 89
        (.expr stB (.local s100 0 (.ptr false bufferTy))) =
        .ev (.ok (.singlePtr d bufferTy) stB) := by
      have h := runTask_expr_local p oo 88 stB s100 0 (.ptr false bufferTy)
        ⟨0, selfVal, .const⟩ hlookB
      simpa [hself'] using h
    have h := runTask_expr_field p oo 89 stB stB s100
      (.optional (.manyPtr false Ty.u8))
      (.local s100 0 (.ptr false bufferTy)) "heap" d bufferTy
      (.opt (.manyPtr false Ty.u8) none) hloc89 (by simpa [stB] using hfield)
    simpa [bufferBaseHeapFieldExpr] using h
  have hloc87 : runTask p oo 87
      (.expr stB (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (.singlePtr d bufferTy) stB) := by
    have h := runTask_expr_local p oo 86 stB s100 0 (.ptr false bufferTy)
      ⟨0, selfVal, .const⟩ hlookB
    simpa [hself'] using h
  have hok : addrOfField? p d bufferTy "storage" (.array 512 Ty.u8) =
      .ok (.singlePtr
        { alloc := alloc, offset := base, elem := .u8,
          isConst := false, many := false } (.array 512 Ty.u8)) := by
    have hne : ((.array 512 Ty.u8 : Ty) != .array 512 Ty.u8) = false :=
      append_bne_self (.array 512 Ty.u8)
    simp [addrOfField?, addrOfFieldCore?, p, appendByteProgram, bufferTy,
      bufferFields, bufferLayout, LayoutTable.lookup, lookupPair?,
      Ty.byteSize?, hne, hd]
  let storageVal : Val :=
    .singlePtr { alloc := alloc, offset := base, elem := .u8, isConst := false, many := false } (.array 512 Ty.u8)
  have haddr : runTask p oo 88 (.expr stB bufferBaseAddrExpr) =
      .ev (.ok storageVal stB) := by
    have h := addrOfField_eval_ok p oo 87 stB stB s100 s100
      (.array 512 Ty.u8) (.local s100 0 (.ptr false bufferTy)) "storage"
      d bufferTy storageVal hloc87 hdconst hok
    simpa [bufferBaseAddrExpr, bufferBaseStorageFieldExpr, storageVal] using h
  let manyPtrStorageVal : Val :=
    .manyPtr { alloc := alloc, offset := base, elem := .u8, isConst := false, many := true } Ty.u8
  have hcast1_val : evalCast .ptrCast (.manyPtr false Ty.u8) storageVal =
      .ok manyPtrStorageVal := by
    simp [evalCast, Ty.toCoreTy?, storageVal, manyPtrStorageVal]
  have hcast1 : runTask p oo 89 (.expr stB bufferBaseCast1Expr) =
      .ev (.ok manyPtrStorageVal stB) := by
    have h := runTask_expr_cast p oo 88 stB s100 .ptrCast
      (.manyPtr false Ty.u8) bufferBaseAddrExpr storageVal stB
      manyPtrStorageVal haddr hcast1_val
    simpa [bufferBaseCast1Expr] using h
  have hascribe_val : evalCast .ascribe (.manyPtr false Ty.u8) manyPtrStorageVal =
      .ok manyPtrStorageVal := by
    have hty : manyPtrStorageVal.hasTy (.manyPtr false Ty.u8) = true := by
      change ((some (.manyPtr false Ty.u8) : Option Ty) ==
        some (.manyPtr false Ty.u8)) = true
      exact ty_beq_self _
    simp [evalCast, hty, manyPtrStorageVal]
  have hdefault90 : runTask p oo 90 (.expr stB bufferBaseDefaultExpr) =
      .ev (.ok manyPtrStorageVal stB) := by
    have h := runTask_expr_cast p oo 89 stB s100 .ascribe
      (.manyPtr false Ty.u8) bufferBaseCast1Expr manyPtrStorageVal stB
      manyPtrStorageVal hcast1 hascribe_val
    simpa [bufferBaseDefaultExpr] using h
  have horelse : runTask p oo 91 (.expr stB bufferBaseOrelseExpr) =
      .ev (.ok manyPtrStorageVal stB) := by
    have h := runTask_expr_orelse_none p oo 90 stB stB s100
      (.manyPtr false Ty.u8) bufferBaseHeapFieldExpr bufferBaseDefaultExpr
      hfieldExpr90
    have h2 : runTask p oo 90 (.expr stB bufferBaseDefaultExpr) =
        .ev (.ok manyPtrStorageVal stB) := hdefault90
    simpa [bufferBaseOrelseExpr] using h.trans h2
  have hty : manyPtrStorageVal.hasTy bufferBaseFunc.ret = true := by
    have hret : bufferBaseFunc.ret = .manyPtr false Ty.u8 := rfl
    rw [hret]
    change ((some (.manyPtr false Ty.u8) : Option Ty) ==
      some (.manyPtr false Ty.u8)) = true
    exact ty_beq_self _
  have horelse' : runTask appendByteProgram o 91
      (.expr stB bufferBaseOrelseExpr) = .ev (.ok manyPtrStorageVal stB) := by
    simpa [p, oo] using horelse
  exact appendBaseCall_finish o st stB selfVal manyPtrStorageVal henv rfl
    horelse' hty

private theorem appendBaseCall_some
    (o : ExternOracle) (st : State) (d : PtrDesc) (alloc base : Nat)
    (selfVal v : Val)
    (henv : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (hself : selfVal = .singlePtr d bufferTy)
    (hfield : readPtrField? appendByteProgram d bufferTy "heap" st.heap =
      .ok (.opt (.manyPtr false Ty.u8) (some v)))
    (hvty : v.hasTy (.manyPtr false Ty.u8) = true) :
    runTask appendByteProgram o 95 (.expr st appendBaseCall) =
      .ev (.ok v st) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let stB : State :=
    { st with env := Env.ofParams bufferBaseFunc.params [selfVal], defers := [] }
  have hlookB : Env.lookup stB.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stB, bufferBaseFunc, Env.ofParams, Env.lookup]
  have hself' : selfVal = .singlePtr d bufferTy := hself
  have hfieldExpr90 : runTask p oo 90 (.expr stB bufferBaseHeapFieldExpr) =
      .ev (.ok (.opt (.manyPtr false Ty.u8) (some v)) stB) := by
    have hloc89 : runTask p oo 89
        (.expr stB (.local s100 0 (.ptr false bufferTy))) =
        .ev (.ok (.singlePtr d bufferTy) stB) := by
      have h := runTask_expr_local p oo 88 stB s100 0 (.ptr false bufferTy)
        ⟨0, selfVal, .const⟩ hlookB
      simpa [hself'] using h
    have h := runTask_expr_field p oo 89 stB stB s100
      (.optional (.manyPtr false Ty.u8))
      (.local s100 0 (.ptr false bufferTy)) "heap" d bufferTy
      (.opt (.manyPtr false Ty.u8) (some v)) hloc89
      (by simpa [stB] using hfield)
    simpa [bufferBaseHeapFieldExpr] using h
  have horelse : runTask p oo 91 (.expr stB bufferBaseOrelseExpr) =
      .ev (.ok v stB) := by
    have h := runTask_expr_orelse_some p oo 90 stB stB s100
      (.manyPtr false Ty.u8) bufferBaseHeapFieldExpr bufferBaseDefaultExpr
      v hfieldExpr90
    simpa [bufferBaseOrelseExpr] using h
  have hty : v.hasTy bufferBaseFunc.ret = true := by
    have hret : bufferBaseFunc.ret = .manyPtr false Ty.u8 := rfl
    rw [hret]
    exact hvty
  have horelse' : runTask appendByteProgram o 91
      (.expr stB bufferBaseOrelseExpr) = .ev (.ok v stB) := by
    simpa [p, oo] using horelse
  exact appendBaseCall_finish o st stB selfVal v henv rfl horelse' hty

/-- Room path of the shipped `Buffer.appendByte` slice over a canonical inline
receiver (`slot = 0`): when `len < cap ≤ 512`, the capacity check skips
`ensure`, `base()` returns the inline storage pointer, the byte is written at
`storage[len]`, and `len` increments by one. -/
theorem appendByte_room_denotation
    (o : ExternOracle) (allocId base len cap b : Nat)
    (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hroom : len < cap) (hcap512 : cap ≤ 512) (hb : b ≤ 255) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendBufferState allocId base 0 len cap) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { appendBufferState allocId base 0 len cap with
          heap := heapWrite
            (heapWrite (appendBufferHeap allocId base 0 len cap)
              allocId (base + len) b 1)
            allocId (base + 552) (len + 1) 8 } := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let st0 : State := appendBufferState allocId base 0 len cap
  let stEntry : State := appendEntryState allocId base 0 len cap b
  let d : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false }
  let bd : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := true }
  let selfVal : Val := appendBufferReceiver allocId base
  let bVal : Val := appendByteVal b
  let hBase : Heap := appendBufferHeap allocId base 0 len cap
  let a : Alloc := appendBufferAlloc base 0 len cap
  let hByte : Heap := heapWrite hBase allocId (base + len) b 1
  let hLen : Heap := heapWrite hByte allocId (base + 552) (len + 1) 8
  have hst0heap : st0.heap = hBase := rfl
  have hstEntryHeap : stEntry.heap = hBase := rfl
  have hlookBase : hBase.lookup allocId = some a :=
    appendBufferHeap_lookup allocId base 0 len cap
  have hlookD : hBase.lookup d.alloc = some a := by
    simpa [d] using hlookBase
  have hlookBaseAllocs : hBase.allocs allocId = some a := hlookBase
  have hlookD' : hByte.lookup d.alloc = some
      { a with
        bytes := fun j => if j < base + len + 1 ∧ base + len ≤ j then
            UInt8.ofNat (Nat.shiftRight b (8 * (j - (base + len))))
          else a.bytes j,
        init := fun j => if j < base + len + 1 ∧ base + len ≤ j then
            true else a.init j } := by
    simp [hByte, hBase, heapWrite, hlookBaseAllocs, a, d, Heap.setAlloc, Heap.lookup]
  have hlen512 : len < 512 := by omega
  have hdec : decide (cap ≤ len) = false := decide_eq_false (by omega)
  have henv0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ :=
    appendEntryState_lookup0 allocId base 0 len cap b
  have henv1 : Env.lookup stEntry.env 1 = some ⟨1, bVal, .const⟩ :=
    appendEntryState_lookup1 allocId base 0 len cap b
  have hself : selfVal = .singlePtr d bufferTy := rfl
  have hreadHeap := appendBufferHeap_read_heap allocId base 0 len cap d
    (by simp [d]) (by simp [d]) (by decide : (0 : Nat) < 2 ^ 64)
  have hfieldNone : readPtrField? appendByteProgram d bufferTy "heap"
      stEntry.heap = .ok (.opt (.manyPtr false Ty.u8) none) := by
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using hreadHeap
  have hreadLen := appendBufferHeap_read_len allocId base 0 len cap d
    (by simp [d]) (by simp [d]) hlen
  have hlenIdx : readPtrField? appendByteProgram d bufferTy "len"
      stEntry.heap = .ok (.scalar (.int false 64 len)) := by
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using hreadLen
  have hreadCap := appendBufferHeap_read_cap allocId base 0 len cap d
    (by simp [d]) (by simp [d]) hcap
  have hcapIdx : readPtrField? appendByteProgram d bufferTy "cap"
      stEntry.heap = .ok (.scalar (.int false 64 cap)) := by
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using hreadCap
  have hboundW : bd.offset + len + 1 ≤ a.extent := by
    simp [bd, a, appendBufferAlloc]
    omega
  have hwrite0 : PtrOps.writeVal? bd Ty.u8 hBase len bVal =
      .ok hByte := by
    have h := writeVal_u8 (h := hBase) (d := bd) (a := a) (i := len) (n := b)
      rfl rfl hlookBase hboundW hb
    simpa [bVal, appendByteVal, hByte] using h
  have hwriteByte : PtrOps.writeVal? bd Ty.u8 stEntry.heap len bVal =
      .ok hByte := by
    simpa [hstEntryHeap] using hwrite0
  have hdisj : (base + len) + 1 ≤ base + 552 ∨ base + 560 ≤ base + len :=
    Or.inl (by omega)
  have hlenAfter : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 len)) := by
    have h := readPtrField_len_after_heapWrite hBase d base 0 len cap
      (base + len) b 1 (by simp [d]) hlookD hdisj hlen
    simpa [hByte, hBase, d] using h
  have hlenSucc : len + 1 < 2 ^ 64 := by omega
  have hstoreLen0 : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (len + 1))) hByte = .ok hLen := by
    let a' : Alloc :=
      { a with
        bytes := fun j => if j < base + len + 1 ∧ base + len ≤ j then
            UInt8.ofNat (Nat.shiftRight b (8 * (j - (base + len))))
          else a.bytes j,
        init := fun j => if j < base + len + 1 ∧ base + len ≤ j then
            true else a.init j }
    have hlookByte : hByte.lookup d.alloc = some a' := by
      simpa [a'] using hlookD'
    have hboundLen : d.offset + 560 ≤ a'.extent := by
      simp [d, a', a, appendBufferAlloc]
    have h := storePtrField_len (h := hByte) (d := d) (a := a')
      (val := len + 1) (by simp [d]) hlookByte hboundLen hlenSucc
    simpa [hLen, d] using h
  -- condition at 96
  have hcond := appendCond_eval o stEntry d selfVal len cap henv0 hself
    hlenIdx hcapIdx
  have hcond' : runTask p oo 96 (.expr stEntry appendCond) =
      .ev (.ok (.scalar (.bool false)) stEntry) := by
    simpa [p, oo, hdec] using hcond
  have hskip96 : runTask p oo 96 (.stmt stEntry (.skip s100)) =
      .ex (.normal stEntry) :=
    runTask_stmt_skip_succ p oo 95 stEntry s100
  have hcondStmt : runTask p oo 97
      (.stmt stEntry (.ite s100 appendCond
        (.exprStmt s100 appendTryEnsure) (.skip s100))) =
      .ex (.normal stEntry) := by
    have h := runTask_stmt_ite_false p oo 96 stEntry s100 appendCond
      (.exprStmt s100 appendTryEnsure) (.skip s100) stEntry hcond'
    simpa [hskip96] using h
  -- tail at 97
  have hbase : runTask p oo 95 (.expr stEntry appendBaseCall) =
      .ev (.ok (.manyPtr bd Ty.u8) stEntry) := by
    have h := appendBaseCall_none o stEntry d allocId base selfVal henv0
      hself (by simp [d]) hfieldNone
    simpa [p, oo, bd] using h
  have hselfBd : selfVal = .singlePtr d bufferTy := hself
  have htail := appendTail_eval o stEntry d bd selfVal bVal len b hByte hLen
    henv0 henv1 hselfBd rfl
    (by simpa [p, oo] using hbase)
    hlenIdx hwriteByte hlenAfter hlenSucc hstoreLen0
  -- body at 98
  have hbody : runTask p oo 98
      (.stmt stEntry (.seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
        (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100))))) =
      .ex (.normal { stEntry with heap := hLen }) := by
    have h := runTask_stmt_seq p oo 97 stEntry s100
      (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
      (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100)))
      stEntry _ hcondStmt (by simpa [p, oo] using htail)
    exact h
  have hdeEntry : ({ stEntry with defers := [] } : State) = stEntry := by
    simp [stEntry, appendEntryState]
  have hbody' : runTask p oo 98
      (.stmt { stEntry with defers := [] } appendByteFunc.body) =
      .ex (.normal { stEntry with heap := hLen }) := by
    simpa [appendByteFunc, hdeEntry] using hbody
  have hdefers : ({ stEntry with heap := hLen } : State).defers = [] := rfl
  have hblock : runTask p oo 99
      (.stmt stEntry (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal { stEntry with heap := hLen }) := by
    have h := runTask_stmt_block_normal p oo 97 stEntry appendByteFunc.span
      appendByteFunc.body { stEntry with heap := hLen } hbody' hdefers
    simpa using h
  have hfunc : p.func? 1 = some appendByteFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hret : appendByteFunc.ret = .errorUnion (List.range 12) .unit := rfl
  have hargsLen : ([selfVal, bVal] : List Val).length =
      appendByteFunc.params.length := by
    simp [appendByteFunc]
  have hblockCall : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal { stEntry with heap := hLen }) := by
    simpa [stEntry, appendEntryState, st0, selfVal, bVal] using hblock
  let stPost : State := { stEntry with heap := hLen }
  have hblockCall2 : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal stPost) := hblockCall
  have hcallrun := runTask_call_normal_errorUnion_unit p oo 99 1
    [selfVal, bVal] st0 appendByteFunc (List.range 12)
    stPost hfunc hargsLen hret hblockCall
  have hrestore : ({ stPost with env := st0.env, defers := st0.defers } : State) =
      { st0 with heap := hLen } := by
    simp [stPost, stEntry, appendEntryState, st0, appendBufferState]
  have hcall : call appendByteProgram o 100 1 [selfVal, bVal] st0 =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { st0 with heap := hLen } := by
    simp only [call]
    rw [show appendByteProgram = p from rfl, show o = oo from rfl]
    rw [show (100 : Nat) = 99 + 1 from rfl]
    rw [hcallrun]
    simp only [TaskRes.asRun]
    rw [hrestore]
    rfl
  have hfinal : ({ st0 with heap := hLen } : State) =
      { appendBufferState allocId base 0 len cap with
        heap := heapWrite
          (heapWrite (appendBufferHeap allocId base 0 len cap)
            allocId (base + len) b 1)
          allocId (base + 552) (len + 1) 8 } := by
    simp [st0, hLen, hByte, hBase]
  simpa [selfVal, bVal, appendBufferReceiver, appendByteVal, hfinal] using hcall

/-- Ensure-error path of `Buffer.appendByte`: when `cap ≤ len` the condition
enters `ensure`, and an error-union error returned by the extern boundary at
id 1000 propagates through `try` as the function's `EncodeError` result. -/
theorem appendByte_ensure_error
    (o : ExternOracle) (allocId base slot len cap b code : Nat) (h' : Heap)
    (hslot : slot < 2 ^ 64) (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hfull : cap ≤ len)
    (hcode : (List.range 12).contains code = true)
    (hcallOracle : o.call 1000
      [appendBufferReceiver allocId base, .scalar (.int false 64 1)]
      (appendBufferHeap allocId base slot len cap) =
      some (.ok (.err appendEncodeErrorVoidTy code, h'))) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendBufferState allocId base slot len cap) =
      .ok (.err appendEncodeErrorVoidTy code)
        { appendBufferState allocId base slot len cap with heap := h' } := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let st0 : State := appendBufferState allocId base slot len cap
  let stEntry : State := appendEntryState allocId base slot len cap b
  let d : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false }
  let selfVal : Val := appendBufferReceiver allocId base
  let bVal : Val := appendByteVal b
  let hBase : Heap := appendBufferHeap allocId base slot len cap
  have hstEntryHeap : stEntry.heap = hBase := rfl
  have henv0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ :=
    appendEntryState_lookup0 allocId base slot len cap b
  have hself : selfVal = .singlePtr d bufferTy := rfl
  have hlenIdx : readPtrField? appendByteProgram d bufferTy "len"
      stEntry.heap = .ok (.scalar (.int false 64 len)) := by
    have h := appendBufferHeap_read_len allocId base slot len cap d
      (by simp [d]) (by simp [d]) hlen
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hcapIdx : readPtrField? appendByteProgram d bufferTy "cap"
      stEntry.heap = .ok (.scalar (.int false 64 cap)) := by
    have h := appendBufferHeap_read_cap allocId base slot len cap d
      (by simp [d]) (by simp [d]) hcap
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hdec : decide (cap ≤ len) = true := decide_eq_true (by omega)
  have hcond := appendCond_eval o stEntry d selfVal len cap henv0 hself
    hlenIdx hcapIdx
  have hcond' : runTask p oo 96 (.expr stEntry appendCond) =
      .ev (.ok (.scalar (.bool true)) stEntry) := by
    simpa [p, oo, hdec] using hcond
  -- ensure call at 94
  have hevalCall : runTask p oo 94 (.expr stEntry appendEnsureCall) =
      .ev (.ok (.err appendEncodeErrorVoidTy code)
        { stEntry with heap := h' }) := by
    have horacleCall : o.call 1000
        [selfVal, .scalar (.int false 64 1)] stEntry.heap =
        some (.ok (.err appendEncodeErrorVoidTy code, h')) := by
      simpa [stEntry, appendEntryState, appendBufferState, selfVal, hBase]
        using hcallOracle
    have h := appendEnsureCall_eval o stEntry selfVal henv0
      (.ok (.err appendEncodeErrorVoidTy code, h')) horacleCall
    simpa [p, oo, appendEnsureCall, appendByteVal] using h
  have htry : runTask p oo 95 (.expr stEntry appendTryEnsure) =
      .ev (.err code { stEntry with heap := h' }) := by
    have h := runTask_expr_tryE_err p oo 94 stEntry
      { stEntry with heap := h' } s100 .unit
      (List.range 12) appendEnsureCall appendEncodeErrorVoidTy code
      (by simpa [appendEnsureCall] using hevalCall)
    simpa [appendTryEnsure] using h
  have hexprStmt : runTask p oo 96
      (.stmt stEntry (.exprStmt s100 appendTryEnsure)) =
      .ex (.errored code { stEntry with heap := h' }) :=
    runTask_stmt_exprStmt_errored p oo 95 stEntry
      { stEntry with heap := h' } s100 appendTryEnsure code htry
  have hcondStmt : runTask p oo 97
      (.stmt stEntry (.ite s100 appendCond
        (.exprStmt s100 appendTryEnsure) (.skip s100))) =
      .ex (.errored code { stEntry with heap := h' }) := by
    have h := runTask_stmt_ite_true p oo 96 stEntry s100 appendCond
      (.exprStmt s100 appendTryEnsure) (.skip s100) stEntry hcond'
    simpa [hexprStmt] using h
  have hbody : runTask p oo 98
      (.stmt stEntry (.seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
        (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100))))) =
      .ex (.errored code { stEntry with heap := h' }) :=
    runTask_stmt_seq_errored p oo 97 stEntry s100
      (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
      (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100)))
      code { stEntry with heap := h' } hcondStmt
  have hdeEntry : ({ stEntry with defers := [] } : State) = stEntry := by
    simp [stEntry, appendEntryState]
  have hbody' : runTask p oo 98
      (.stmt { stEntry with defers := [] } appendByteFunc.body) =
      .ex (.errored code { stEntry with heap := h' }) := by
    simpa [appendByteFunc, hdeEntry] using hbody
  have hdefers : ({ stEntry with heap := h' } : State).defers = [] := rfl
  have hblock : runTask p oo 99
      (.stmt stEntry (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.errored code { stEntry with heap := h' }) := by
    have h := runTask_stmt_block_errored p oo 97 stEntry appendByteFunc.span
      appendByteFunc.body code { stEntry with heap := h' } hbody' hdefers
    simpa using h
  have hfunc : p.func? 1 = some appendByteFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hargsLen : ([selfVal, bVal] : List Val).length =
      appendByteFunc.params.length := by
    simp [appendByteFunc]
  have hblockCall : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.errored code { stEntry with heap := h' }) := by
    simpa [stEntry, appendEntryState, st0, selfVal, bVal] using hblock
  let stAfter : State := { stEntry with heap := h' }
  have hcallrun := runTask_call_errored_errorUnion p oo 99 1
    [selfVal, bVal] st0 appendByteFunc (List.range 12) .unit code
    stAfter hfunc hargsLen rfl hcode hblockCall
  have hrestore : ({ stAfter with env := st0.env, defers := st0.defers } : State) =
      { st0 with heap := h' } := by
    simp [stAfter, stEntry, appendEntryState, st0, appendBufferState]
  have hcall : call appendByteProgram o 100 1 [selfVal, bVal] st0 =
      .ok (.err appendEncodeErrorVoidTy code) { st0 with heap := h' } := by
    simp only [call]
    rw [show appendByteProgram = p from rfl, show o = oo from rfl]
    rw [show (100 : Nat) = 99 + 1 from rfl]
    rw [hcallrun]
    simp only [TaskRes.asRun]
    rw [hrestore]
    rfl
  simpa [selfVal, bVal, appendBufferReceiver, appendByteVal, st0] using hcall

/-- Ensure-success continuation: when `cap ≤ len` and the extern boundary
returns success on heap `h'`, `try` succeeds and execution of the store and
length increment proceeds on the post-oracle heap `h'`. -/
theorem appendByte_ensure_success
    (o : ExternOracle) (allocId base slot len cap b : Nat)
    (h' hByte hLen : Heap) (d bd : PtrDesc)
    (hslot : slot < 2 ^ 64) (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hfull : cap ≤ len)
    (hd : d = { alloc := allocId, offset := base, elem := .u8, isConst := false, many := false })
    (hcallOracle : o.call 1000
      [appendBufferReceiver allocId base, .scalar (.int false 64 1)]
      (appendBufferHeap allocId base slot len cap) =
      some (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit), h')))
    (hbase : runTask appendByteProgram o 95
      (.expr { appendEntryState allocId base slot len cap b with heap := h' }
        appendBaseCall) =
      .ev (.ok (.manyPtr bd Ty.u8)
        { appendEntryState allocId base slot len cap b with heap := h' }))
    (hlen1 : readPtrField? appendByteProgram d bufferTy "len" h' =
      .ok (.scalar (.int false 64 len)))
    (hwrite : PtrOps.writeVal? bd Ty.u8 h' len (appendByteVal b) = .ok hByte)
    (hlen2 : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 len)))
    (hlenSucc : len + 1 < 2 ^ 64)
    (hstoreLen : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (len + 1))) hByte = .ok hLen) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendBufferState allocId base slot len cap) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { appendBufferState allocId base slot len cap with heap := hLen } := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let st0 : State := appendBufferState allocId base slot len cap
  let stEntry : State := appendEntryState allocId base slot len cap b
  let stPost : State := { stEntry with heap := h' }
  let selfVal : Val := appendBufferReceiver allocId base
  let bVal : Val := appendByteVal b
  let hBase : Heap := appendBufferHeap allocId base slot len cap
  have henv0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ :=
    appendEntryState_lookup0 allocId base slot len cap b
  have henv1 : Env.lookup stEntry.env 1 = some ⟨1, bVal, .const⟩ :=
    appendEntryState_lookup1 allocId base slot len cap b
  have hself : selfVal = .singlePtr d bufferTy := by
    rw [hd]
    rfl
  have henv0Post : Env.lookup stPost.env 0 = some ⟨0, selfVal, .const⟩ := by
    simpa [stPost] using henv0
  have henv1Post : Env.lookup stPost.env 1 = some ⟨1, bVal, .const⟩ := by
    simpa [stPost] using henv1
  have hlenIdx : readPtrField? appendByteProgram d bufferTy "len"
      stEntry.heap = .ok (.scalar (.int false 64 len)) := by
    have h := appendBufferHeap_read_len allocId base slot len cap d
      (by rw [hd]) (by rw [hd]) hlen
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hcapIdx : readPtrField? appendByteProgram d bufferTy "cap"
      stEntry.heap = .ok (.scalar (.int false 64 cap)) := by
    have h := appendBufferHeap_read_cap allocId base slot len cap d
      (by rw [hd]) (by rw [hd]) hcap
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hdec : decide (cap ≤ len) = true := decide_eq_true (by omega)
  have hcond := appendCond_eval o stEntry d selfVal len cap henv0 hself
    hlenIdx hcapIdx
  have hcond' : runTask p oo 96 (.expr stEntry appendCond) =
      .ev (.ok (.scalar (.bool true)) stEntry) := by
    simpa [p, oo, hdec] using hcond
  have hcallEntry : o.call 1000
      [selfVal, .scalar (.int false 64 1)] stEntry.heap =
      some (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit), h')) := by
    simpa [stEntry, appendEntryState, appendBufferState, selfVal, hBase]
      using hcallOracle
  have hevalCall : runTask p oo 94 (.expr stEntry appendEnsureCall) =
      .ev (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { stEntry with heap := h' }) := by
    have h := appendEnsureCall_eval o stEntry selfVal henv0
      (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit), h')) hcallEntry
    simpa [p, oo, appendEnsureCall] using h
  have htry : runTask p oo 95 (.expr stEntry appendTryEnsure) =
      .ev (.ok (.scalar .unit) stPost) := by
    have h := runTask_expr_tryE_ok p oo 94 stEntry
      { stEntry with heap := h' } s100 .unit (List.range 12)
      appendEnsureCall appendEncodeErrorVoidTy (.scalar .unit)
      (by simpa [appendEnsureCall] using hevalCall)
    simpa [appendTryEnsure, stPost] using h
  have hexprStmt : runTask p oo 96
      (.stmt stEntry (.exprStmt s100 appendTryEnsure)) =
      .ex (.normal stPost) := by
    have h := runTask_stmt_exprStmt_normal p oo 95 stEntry
      { stEntry with heap := h' } s100 appendTryEnsure (.scalar .unit) htry
    simpa [stPost] using h
  have hcondStmt : runTask p oo 97
      (.stmt stEntry (.ite s100 appendCond
        (.exprStmt s100 appendTryEnsure) (.skip s100))) =
      .ex (.normal stPost) := by
    have h := runTask_stmt_ite_true p oo 96 stEntry s100 appendCond
      (.exprStmt s100 appendTryEnsure) (.skip s100) stEntry hcond'
    simpa [hexprStmt] using h
  have hbasePost : runTask appendByteProgram o 95
      (.expr stPost appendBaseCall) =
      .ev (.ok (.manyPtr bd Ty.u8) stPost) := by
    simpa [stPost] using hbase
  have hlen1Post : readPtrField? appendByteProgram d bufferTy "len"
      stPost.heap = .ok (.scalar (.int false 64 len)) := by
    simpa [stPost] using hlen1
  have hwritePost : PtrOps.writeVal? bd Ty.u8 stPost.heap len bVal = .ok hByte := by
    simpa [stPost, bVal] using hwrite
  have htail := appendTail_eval o stPost d bd selfVal bVal len b hByte hLen
    henv0Post henv1Post hself rfl hbasePost hlen1Post hwritePost hlen2
    hlenSucc hstoreLen
  have htail' : runTask p oo 97
      (.stmt stPost (.seq s100 appendStoreByte
        (.seq s100 appendIncLen (.skip s100)))) =
      .ex (.normal { stEntry with heap := hLen }) := by
    have hst : ({ stPost with heap := hLen } : State) =
        { stEntry with heap := hLen } := by
      simp [stPost]
    simpa [p, oo, hst] using htail
  have hbody : runTask p oo 98
      (.stmt stEntry (.seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
        (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100))))) =
      .ex (.normal { stEntry with heap := hLen }) :=
    runTask_stmt_seq p oo 97 stEntry s100
      (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
      (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100)))
      stPost _ hcondStmt htail'
  have hdeEntry : ({ stEntry with defers := [] } : State) = stEntry := by
    simp [stEntry, appendEntryState]
  have hbody' : runTask p oo 98
      (.stmt { stEntry with defers := [] } appendByteFunc.body) =
      .ex (.normal { stEntry with heap := hLen }) := by
    simpa [appendByteFunc, hdeEntry] using hbody
  have hdefers : ({ stEntry with heap := hLen } : State).defers = [] := rfl
  have hblock : runTask p oo 99
      (.stmt stEntry (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal { stEntry with heap := hLen }) := by
    have h := runTask_stmt_block_normal p oo 97 stEntry appendByteFunc.span
      appendByteFunc.body { stEntry with heap := hLen } hbody' hdefers
    simpa using h
  have hfunc : p.func? 1 = some appendByteFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hargsLen : ([selfVal, bVal] : List Val).length =
      appendByteFunc.params.length := by
    simp [appendByteFunc]
  have hblockCall : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal { stEntry with heap := hLen }) := by
    simpa [stEntry, appendEntryState, st0, selfVal, bVal] using hblock
  let stDone : State := { stEntry with heap := hLen }
  have hblockCall2 : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal stDone) := hblockCall
  have hcallrun := runTask_call_normal_errorUnion_unit p oo 99 1
    [selfVal, bVal] st0 appendByteFunc (List.range 12)
    stDone hfunc hargsLen rfl hblockCall2
  have hrestore : ({ stDone with env := st0.env, defers := st0.defers } : State) =
      { st0 with heap := hLen } := by
    simp [stDone, stEntry, appendEntryState, st0, appendBufferState]
  have hcall : call appendByteProgram o 100 1 [selfVal, bVal] st0 =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { st0 with heap := hLen } := by
    simp only [call]
    rw [show appendByteProgram = p from rfl, show o = oo from rfl]
    rw [show (100 : Nat) = 99 + 1 from rfl]
    rw [hcallrun]
    simp only [TaskRes.asRun]
    rw [hrestore]
    rfl
  have hfinal : ({ st0 with heap := hLen } : State) =
      { appendBufferState allocId base slot len cap with heap := hLen } := by
    simp [st0]
  simpa [selfVal, bVal, appendBufferReceiver, appendByteVal, hfinal] using hcall

theorem appendByte_program_wf : appendByteProgram.wf = true := by
  decide

/-! ## Concrete non-vacuity witnesses -/

def appendEnsureErrorOracle (code : Nat) : ExternOracle :=
  ⟨fun fid _ h =>
    if fid = 1000 then
      some (.ok (.err appendEncodeErrorVoidTy code, h))
    else none⟩

def appendEnsureSuccessOracle (h' : Heap) : ExternOracle :=
  ⟨fun fid _ _ =>
    if fid = 1000 then
      some (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit), h'))
    else none⟩

theorem appendByte_room_witness :
    call appendByteProgram ExternOracle.never 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendBufferState 0 0 0 0 512) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { appendBufferState 0 0 0 0 512 with
          heap := heapWrite
            (heapWrite (appendBufferHeap 0 0 0 0 512) 0 0 0x41 1)
            0 552 1 8 } :=
  appendByte_room_denotation ExternOracle.never 0 0 0 512 0x41
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem appendByte_room_witness_readout :
    ∃ a, (heapWrite (heapWrite (appendBufferHeap 0 0 0 0 512) 0 0 0x41 1)
          0 552 1 8).lookup 0 = some a ∧
      a.bytes 0 = 0x41 ∧ a.bytes 552 = (1 : UInt8) ∧
      a.init 0 = true ∧ a.init 552 = true := by
  let h' : Heap := appendBufferHeap 0 0 0 0 512
  let hByte : Heap := heapWrite h' 0 0 0x41 1
  let hLen : Heap := heapWrite hByte 0 552 1 8
  let a0 : Alloc := appendBufferAlloc 0 0 0 512
  let a1 : Alloc :=
    { a0 with
      bytes := fun j => if j < 1 ∧ 0 ≤ j then
          UInt8.ofNat (Nat.shiftRight 0x41 (8 * j)) else a0.bytes j,
      init := fun j => if j < 1 ∧ 0 ≤ j then true else a0.init j }
  let a2 : Alloc :=
    { a1 with
      bytes := fun j => if j < 560 ∧ 552 ≤ j then
          UInt8.ofNat (Nat.shiftRight 1 (8 * (j - 552))) else a1.bytes j,
      init := fun j => if j < 560 ∧ 552 ≤ j then true else a1.init j }
  have hlook0 : h'.lookup 0 = some a0 :=
    appendBufferHeap_lookup 0 0 0 0 512
  have hlook0a : h'.allocs 0 = some a0 := hlook0
  have hlook1 : hByte.lookup 0 = some a1 := by
    simp [hByte, h', heapWrite, hlook0a, a1, a0, Heap.setAlloc, Heap.lookup]
  have hlook1a : hByte.allocs 0 = some a1 := hlook1
  have hlook2 : hLen.lookup 0 = some a2 := by
    simp [hLen, heapWrite, hlook1a, a2, Heap.setAlloc, Heap.lookup]
  refine ⟨a2, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hLen, hByte, h'] using hlook2
  · simp [a2, a1, a0, appendBufferAlloc]
  · simp [a2, a1, a0, appendBufferAlloc]
  · simp [a2, a1, a0, appendBufferAlloc]
  · simp [a2, a1, a0, appendBufferAlloc]

theorem appendByte_ensure_error_witness :
    call appendByteProgram (appendEnsureErrorOracle 3) 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendBufferState 0 0 0 512 512) =
      .ok (.err appendEncodeErrorVoidTy 3)
        { appendBufferState 0 0 0 512 512 with
          heap := appendBufferHeap 0 0 0 512 512 } := by
  have hcall : (appendEnsureErrorOracle 3).call 1000
      [appendBufferReceiver 0 0, .scalar (.int false 64 1)]
      (appendBufferHeap 0 0 0 512 512) =
      some (.ok (.err appendEncodeErrorVoidTy 3,
        appendBufferHeap 0 0 0 512 512)) := by
    simp [appendEnsureErrorOracle]
  exact appendByte_ensure_error (appendEnsureErrorOracle 3) 0 0 0 512 512
    0x41 3 (appendBufferHeap 0 0 0 512 512)
    (by decide) (by decide) (by decide) (by decide) (by decide) hcall

theorem appendByte_ensure_success_witness :
    call appendByteProgram
        (appendEnsureSuccessOracle (appendBufferHeap 0 0 0 0 512)) 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendBufferState 0 0 0 0 0) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { appendBufferState 0 0 0 0 0 with
          heap := heapWrite
            (heapWrite (appendBufferHeap 0 0 0 0 512) 0 0 0x41 1)
            0 552 1 8 } := by
  let h' : Heap := appendBufferHeap 0 0 0 0 512
  let hByte : Heap := heapWrite h' 0 0 0x41 1
  let hLen : Heap := heapWrite hByte 0 552 1 8
  let stPost : State :=
    { appendEntryState 0 0 0 0 0 0x41 with heap := h' }
  let d : PtrDesc :=
    { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }
  let bd : PtrDesc :=
    { alloc := 0, offset := 0, elem := .u8, isConst := false, many := true }
  let selfVal : Val := appendBufferReceiver 0 0
  have henv0 : Env.lookup stPost.env 0 = some ⟨0, selfVal, .const⟩ := by
    have h := appendEntryState_lookup0 0 0 0 0 0 0x41
    simpa [stPost, selfVal] using h
  have hself : selfVal = .singlePtr d bufferTy := rfl
  have hfieldNone : readPtrField? appendByteProgram d bufferTy "heap"
      stPost.heap = .ok (.opt (.manyPtr false Ty.u8) none) := by
    have h := appendBufferHeap_read_heap 0 0 0 0 512 d
      (by simp [d]) (by simp [d]) (by decide : (0 : Nat) < 2 ^ 64)
    simpa [stPost, h', d] using h
  have hbase : runTask appendByteProgram
      (appendEnsureSuccessOracle h') 95 (.expr stPost appendBaseCall) =
      .ev (.ok (.manyPtr bd Ty.u8) stPost) := by
    have h := appendBaseCall_none (appendEnsureSuccessOracle h') stPost d 0 0
      selfVal henv0 hself (by simp [d]) hfieldNone
    simpa [bd] using h
  have hcallOracle : (appendEnsureSuccessOracle h').call 1000
      [appendBufferReceiver 0 0, .scalar (.int false 64 1)]
      (appendBufferHeap 0 0 0 0 0) =
      some (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit), h')) := by
    simp [appendEnsureSuccessOracle]
  have hlen1 : readPtrField? appendByteProgram d bufferTy "len" h' =
      .ok (.scalar (.int false 64 0)) := by
    have h := appendBufferHeap_read_len 0 0 0 0 512 d
      (by simp [d]) (by simp [d]) (by decide : (0 : Nat) < 2 ^ 64)
    simpa [h'] using h
  have hwrite : PtrOps.writeVal? bd Ty.u8 h' 0 (appendByteVal 0x41) =
      .ok hByte := by
    have hlook0 : h'.lookup 0 = some (appendBufferAlloc 0 0 0 512) :=
      appendBufferHeap_lookup 0 0 0 0 512
    have hbound : bd.offset + 0 + 1 ≤ (appendBufferAlloc 0 0 0 512).extent := by
      simp [bd, appendBufferAlloc]
    have h := writeVal_u8 (h := h') (d := bd)
      (a := appendBufferAlloc 0 0 0 512) (i := 0) (n := 0x41)
      rfl rfl hlook0 hbound (by decide)
    simpa [hByte, appendByteVal] using h
  have hlen2 : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 0)) := by
    have hlook : h'.lookup d.alloc =
        some (appendBufferAlloc 0 0 0 512) := by
      simpa [d] using appendBufferHeap_lookup 0 0 0 0 512
    have h := readPtrField_len_after_heapWrite h' d 0 0 0 512 0 0x41 1
      (by simp [d]) hlook (Or.inl (by decide))
      (by decide : (0 : Nat) < 2 ^ 64)
    simpa [hByte, d] using h
  have hstoreLen : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (0 + 1))) hByte = .ok hLen := by
    have hlookBase : h'.lookup 0 = some (appendBufferAlloc 0 0 0 512) :=
      appendBufferHeap_lookup 0 0 0 0 512
    obtain ⟨a', hlookByte, hextA⟩ :=
      heapWrite_lookup_extent h' 0 0 0x41 1
        (appendBufferAlloc 0 0 0 512) hlookBase
    have hext : a'.extent = 568 := by
      rw [hextA]
      simp [appendBufferAlloc]
    have hbound : d.offset + 560 ≤ a'.extent := by
      rw [hext]
      simp [d]
    have h := storePtrField_len (h := hByte) (d := d) (a := a') (val := 1)
      (by simp [d]) (by simpa [d] using hlookByte) hbound (by decide)
    simpa [hLen, hByte, d] using h
  have hmain := appendByte_ensure_success
    (appendEnsureSuccessOracle h') 0 0 0 0 0 0x41 h' hByte hLen d bd
    (by decide) (by decide) (by decide) (by decide)
    (by simp [d]) hcallOracle
    (by simpa [stPost, d, h'] using hbase)
    hlen1 hwrite hlen2 (by decide) hstoreLen
  simpa [hLen, hByte, h'] using hmain

/-! ## Heap-backed room state and raw extern error oracle -/

/-- The canonical receiver heap plus a distinct data allocation at
`allocId + 1` for the heap-backed `Buffer.heap` pointer, with arbitrary
data-allocation contents (used for prefix-preserving buffer growth). -/
def appendBufferRoomHeapData (allocId base slot len cap : Nat)
    (dataAlloc : Alloc) : Heap :=
  (appendBufferHeap allocId base slot len cap).setAlloc
    (allocId + 1) dataAlloc

/-- The canonical receiver heap plus an empty data allocation of the given
extent at `allocId + 1`. -/
def appendBufferRoomHeap (allocId base slot len cap dataExtent : Nat) : Heap :=
  appendBufferRoomHeapData allocId base slot len cap (Alloc.empty dataExtent)

private theorem appendBufferRoomHeapData_lookup (allocId base slot len cap : Nat) (dataAlloc : Alloc) :
    (appendBufferRoomHeapData allocId base slot len cap dataAlloc).lookup allocId =
      some (appendBufferAlloc base slot len cap) := by
  unfold appendBufferRoomHeapData
  have hne : allocId ≠ allocId + 1 := by omega
  rw [show (Heap.setAlloc (appendBufferHeap allocId base slot len cap)
        (allocId + 1) dataAlloc).lookup allocId =
      (appendBufferHeap allocId base slot len cap).lookup allocId by
    simp [Heap.lookup, Heap.setAlloc, hne]]
  exact appendBufferHeap_lookup allocId base slot len cap

private theorem appendBufferRoomHeap_lookup (allocId base slot len cap
    dataExtent : Nat) :
    (appendBufferRoomHeap allocId base slot len cap dataExtent).lookup allocId =
      some (appendBufferAlloc base slot len cap) :=
  appendBufferRoomHeapData_lookup allocId base slot len cap
    (Alloc.empty dataExtent)

private theorem heapWrite_lookup_ne (h : Heap) (id id' base v n : Nat)
    (hne : id' ≠ id) (a : Alloc) (hlook : h.lookup id' = some a) :
    (heapWrite h id base v n).lookup id' = some a := by
  unfold heapWrite
  cases hlookId : h.lookup id with
  | none => exact hlook
  | some a0 =>
      simp only [Heap.lookup] at hlook ⊢
      simp [Heap.setAlloc, Heap.lookup, hne, hlook]

private theorem appendBufferRoomHeapData_lookup_data (allocId base slot len cap : Nat) (dataAlloc : Alloc) :
    (appendBufferRoomHeapData allocId base slot len cap dataAlloc).lookup
        (allocId + 1) = some dataAlloc := by
  unfold appendBufferRoomHeapData
  simp [Heap.lookup, Heap.setAlloc]

private theorem appendBufferRoomHeap_lookup_data (allocId base slot len cap
    dataExtent : Nat) :
    (appendBufferRoomHeap allocId base slot len cap dataExtent).lookup
        (allocId + 1) = some (Alloc.empty dataExtent) :=
  appendBufferRoomHeapData_lookup_data allocId base slot len cap
    (Alloc.empty dataExtent)

private theorem appendBufferRoomHeapData_read_heap (allocId base slot len cap : Nat) (dataAlloc : Alloc) (d : PtrDesc)
    (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hslot : slot = 1 + (allocId + 1) * 2 ^ 32)
    (hslot64 : slot < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "heap"
      (appendBufferRoomHeapData allocId base slot len cap dataAlloc) =
      .ok (.opt (.manyPtr false Ty.u8)
        (some (.manyPtr
          { alloc := allocId + 1, offset := 0, elem := .u8,
            isConst := false, many := true } Ty.u8))) := by
  let h := appendBufferRoomHeapData allocId base slot len cap dataAlloc
  have hlook : h.lookup d.alloc =
      some (appendBufferAlloc base slot len cap) := by
    rw [hdalloc]
    exact appendBufferRoomHeapData_lookup allocId base slot len cap dataAlloc
  have hread := readPtrField_heap_of (h := h) (d := d) (base := base)
    (slot := slot) (a := appendBufferAlloc base slot len cap) hdoff hlook
    (by simp [appendBufferAlloc])
    (by
      intro k hk
      have hk8 : k < 8 := hk
      have h1 : base + 512 ≤ base + 512 + k := by omega
      have h2 : base + 512 + k < base + 520 := by omega
      have hsub : base + 512 + k - (base + 512) = k := by omega
      have hnl : ¬ (base + 552 ≤ base + 512 + k ∧ base + 512 + k < base + 560) := by omega
      have hnc : ¬ (base + 560 ≤ base + 512 + k ∧ base + 512 + k < base + 568) := by omega
      simp [appendBufferAlloc, h1, h2, hnl, hnc, hsub])
    (by
      intro k hk
      have hk8 : k < 8 := hk
      simp [appendBufferAlloc]
      omega)
    hslot64
  have hne0 : slot ≠ 0 := by rw [hslot]; omega
  have hdiv : (slot - 1) / 2 ^ 32 = allocId + 1 := by
    rw [hslot]
    simp
  have hmod : (slot - 1) % 2 ^ 32 = 0 := by
    rw [hslot]
    simp
  change readPtrField? appendByteProgram d bufferTy "heap" h =
    .ok (.opt (.manyPtr false Ty.u8)
      (some (.manyPtr
        { alloc := allocId + 1, offset := 0, elem := .u8,
          isConst := false, many := true } Ty.u8)))
  rw [hread]
  simp [hne0, hdiv, hmod]

private theorem appendBufferRoomHeapData_read_len (allocId base slot len cap : Nat) (dataAlloc : Alloc) (d : PtrDesc)
    (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hlen : len < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "len"
      (appendBufferRoomHeapData allocId base slot len cap dataAlloc) =
      .ok (.scalar (.int false 64 len)) := by
  apply readPtrField_usize_at
    (h := appendBufferRoomHeapData allocId base slot len cap dataAlloc)
    (d := d) (field := "len") (base := base) (off := 552) (val := len)
    (a := appendBufferAlloc base slot len cap) (Or.inl ⟨rfl, rfl⟩)
    hdoff ?_ ?_ ?_ ?_ hlen
  · rw [hdalloc]
    exact appendBufferRoomHeapData_lookup allocId base slot len cap dataAlloc
  · simp [appendBufferAlloc]
  · intro k hk
    have hk8 : k < 8 := hk
    have h1 : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by omega
    have h2 : base + 552 ≤ base + 552 + k ∧ base + 552 + k < base + 560 := by omega
    have h3 : ¬ (base + 560 ≤ base + 552 + k ∧ base + 552 + k < base + 568) := by omega
    have hsub : base + 552 + k - (base + 552) = k := by omega
    simp [appendBufferAlloc, h1, h2, h3, hsub]
  · intro k hk
    have hk8 : k < 8 := hk
    simp [appendBufferAlloc]
    omega

private theorem appendBufferRoomHeapData_read_cap (allocId base slot len cap : Nat) (dataAlloc : Alloc) (d : PtrDesc)
    (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hcap : cap < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "cap"
      (appendBufferRoomHeapData allocId base slot len cap dataAlloc) =
      .ok (.scalar (.int false 64 cap)) := by
  apply readPtrField_usize_at
    (h := appendBufferRoomHeapData allocId base slot len cap dataAlloc)
    (d := d) (field := "cap") (base := base) (off := 560) (val := cap)
    (a := appendBufferAlloc base slot len cap) (Or.inr ⟨rfl, rfl⟩)
    hdoff ?_ ?_ ?_ ?_ hcap
  · rw [hdalloc]
    exact appendBufferRoomHeapData_lookup allocId base slot len cap dataAlloc
  · simp [appendBufferAlloc]
  · intro k hk
    have hk8 : k < 8 := hk
    have h1 : ¬ (base + 512 ≤ base + 560 + k ∧ base + 560 + k < base + 520) := by omega
    have h2 : ¬ (base + 552 ≤ base + 560 + k ∧ base + 560 + k < base + 560) := by omega
    have h3 : base + 560 ≤ base + 560 + k ∧ base + 560 + k < base + 568 := by omega
    have hsub : base + 560 + k - (base + 560) = k := by omega
    simp [appendBufferAlloc, h1, h2, h3, hsub]
  · intro k hk
    have hk8 : k < 8 := hk
    simp [appendBufferAlloc]
    omega

private theorem appendBufferRoomHeap_read_heap (allocId base slot len cap
    dataExtent : Nat) (d : PtrDesc)
    (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hslot : slot = 1 + (allocId + 1) * 2 ^ 32)
    (hslot64 : slot < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "heap"
      (appendBufferRoomHeap allocId base slot len cap dataExtent) =
      .ok (.opt (.manyPtr false Ty.u8)
        (some (.manyPtr
          { alloc := allocId + 1, offset := 0, elem := .u8,
            isConst := false, many := true } Ty.u8))) :=
  appendBufferRoomHeapData_read_heap allocId base slot len cap
    (Alloc.empty dataExtent) d hdoff hdalloc hslot hslot64

private theorem appendBufferRoomHeap_read_len (allocId base slot len cap
    dataExtent : Nat) (d : PtrDesc)
    (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hlen : len < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "len"
      (appendBufferRoomHeap allocId base slot len cap dataExtent) =
      .ok (.scalar (.int false 64 len)) :=
  appendBufferRoomHeapData_read_len allocId base slot len cap
    (Alloc.empty dataExtent) d hdoff hdalloc hlen

private theorem appendBufferRoomHeap_read_cap (allocId base slot len cap
    dataExtent : Nat) (d : PtrDesc)
    (hdoff : d.offset = base) (hdalloc : d.alloc = allocId)
    (hcap : cap < 2 ^ 64) :
    readPtrField? appendByteProgram d bufferTy "cap"
      (appendBufferRoomHeap allocId base slot len cap dataExtent) =
      .ok (.scalar (.int false 64 cap)) :=
  appendBufferRoomHeapData_read_cap allocId base slot len cap
    (Alloc.empty dataExtent) d hdoff hdalloc hcap

private theorem appendByte_room_any
    (o : ExternOracle) (allocId base len cap b : Nat)
    (hBase hByte hLen : Heap) (d bd : PtrDesc)
    (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hroom : len < cap) (hb : b ≤ 255)
    (hd : d = { alloc := allocId, offset := base, elem := .u8, isConst := false, many := false })
    (hbdconst : bd.isConst = false)
    (hheap : readPtrField? appendByteProgram d bufferTy "heap" hBase =
      .ok (.opt (.manyPtr false Ty.u8) (some (.manyPtr bd Ty.u8))))
    (hlenIdx : readPtrField? appendByteProgram d bufferTy "len" hBase =
      .ok (.scalar (.int false 64 len)))
    (hcapIdx : readPtrField? appendByteProgram d bufferTy "cap" hBase =
      .ok (.scalar (.int false 64 cap)))
    (hwrite : PtrOps.writeVal? bd Ty.u8 hBase len (appendByteVal b) = .ok hByte)
    (hlenAfter : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 len)))
    (hstoreLen : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (len + 1))) hByte = .ok hLen) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      { initialState with heap := hBase } =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { initialState with heap := hLen } := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let st0 : State := { initialState with heap := hBase }
  let stEntry : State :=
    { st0 with
      env := Env.ofParams appendByteFunc.params
        [appendBufferReceiver allocId base, appendByteVal b],
      defers := [] }
  let selfVal : Val := appendBufferReceiver allocId base
  let bVal : Val := appendByteVal b
  have henv0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, st0, appendByteFunc, Env.ofParams, Env.lookup, selfVal]
  have henv1 : Env.lookup stEntry.env 1 = some ⟨1, bVal, .const⟩ := by
    simp [stEntry, st0, appendByteFunc, Env.ofParams, Env.lookup, bVal]
  have hself : selfVal = .singlePtr d bufferTy := by
    rw [hd]
    rfl
  have hdec : decide (cap ≤ len) = false := decide_eq_false (by omega)
  have hcond := appendCond_eval o stEntry d selfVal len cap henv0 hself
    hlenIdx hcapIdx
  have hcond' : runTask p oo 96 (.expr stEntry appendCond) =
      .ev (.ok (.scalar (.bool false)) stEntry) := by
    simpa [p, oo, hdec] using hcond
  have hskip96 : runTask p oo 96 (.stmt stEntry (.skip s100)) =
      .ex (.normal stEntry) :=
    runTask_stmt_skip_succ p oo 95 stEntry s100
  have hcondStmt : runTask p oo 97
      (.stmt stEntry (.ite s100 appendCond
        (.exprStmt s100 appendTryEnsure) (.skip s100))) =
      .ex (.normal stEntry) := by
    have h := runTask_stmt_ite_false p oo 96 stEntry s100 appendCond
      (.exprStmt s100 appendTryEnsure) (.skip s100) stEntry hcond'
    simpa [hskip96] using h
  have hbase : runTask p oo 95 (.expr stEntry appendBaseCall) =
      .ev (.ok (.manyPtr bd Ty.u8) stEntry) := by
    have hvty : (Val.manyPtr bd Ty.u8).hasTy (.manyPtr false Ty.u8) = true := by
      simp [Val.hasTy, Val.ty?, ty_beq_self, hbdconst]
    have h := appendBaseCall_some o stEntry d allocId base selfVal
      (.manyPtr bd Ty.u8) henv0 hself
      (by simpa [stEntry, st0] using hheap) hvty
    simpa [p, oo] using h
  have hlenSucc : len + 1 < 2 ^ 64 := by omega
  have htail := appendTail_eval o stEntry d bd selfVal bVal len b hByte hLen
    henv0 henv1 hself rfl
    (by simpa [p, oo] using hbase)
    hlenIdx hwrite hlenAfter hlenSucc hstoreLen
  have hbody : runTask p oo 98
      (.stmt stEntry (.seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
        (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100))))) =
      .ex (.normal { stEntry with heap := hLen }) := by
    have h := runTask_stmt_seq p oo 97 stEntry s100
      (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
      (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100)))
      stEntry _ hcondStmt (by simpa [p, oo] using htail)
    exact h
  have hdeEntry : ({ stEntry with defers := [] } : State) = stEntry := by
    simp [stEntry]
  have hbody' : runTask p oo 98
      (.stmt { stEntry with defers := [] } appendByteFunc.body) =
      .ex (.normal { stEntry with heap := hLen }) := by
    simpa [appendByteFunc, hdeEntry] using hbody
  have hdefers : ({ stEntry with heap := hLen } : State).defers = [] := rfl
  have hblock : runTask p oo 99
      (.stmt stEntry (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal { stEntry with heap := hLen }) := by
    have h := runTask_stmt_block_normal p oo 97 stEntry appendByteFunc.span
      appendByteFunc.body { stEntry with heap := hLen } hbody' hdefers
    simpa using h
  have hfunc : p.func? 1 = some appendByteFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hret : appendByteFunc.ret = .errorUnion (List.range 12) .unit := rfl
  have hargsLen : ([selfVal, bVal] : List Val).length =
      appendByteFunc.params.length := by
    simp [appendByteFunc]
  let stPost : State := { stEntry with heap := hLen }
  have hblockCall : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.normal stPost) := by
    simpa [stEntry, st0, selfVal, bVal, stPost] using hblock
  have hcallrun := runTask_call_normal_errorUnion_unit p oo 99 1
    [selfVal, bVal] st0 appendByteFunc (List.range 12)
    stPost hfunc hargsLen hret hblockCall
  have hrestore : ({ stPost with env := st0.env, defers := st0.defers } : State) =
      { st0 with heap := hLen } := by
    simp [stPost, stEntry, st0]
  have hcall : call appendByteProgram o 100 1 [selfVal, bVal] st0 =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { st0 with heap := hLen } := by
    simp only [call]
    rw [show appendByteProgram = p from rfl, show o = oo from rfl]
    rw [show (100 : Nat) = 99 + 1 from rfl]
    rw [hcallrun]
    simp only [TaskRes.asRun]
    rw [hrestore]
    rfl
  have hfinal : ({ st0 with heap := hLen } : State) =
      { initialState with heap := hLen } := by
    simp [st0]
  simpa [selfVal, bVal, appendBufferReceiver, appendByteVal, hfinal] using hcall

/-- Initial state holding the canonical receiver heap plus its data allocation
for the heap-backed room path. -/
def appendHeapRoomState (allocId base slot len cap dataExtent : Nat) : State :=
  { initialState with heap := appendBufferRoomHeap allocId base slot len cap dataExtent }

/-- Final heap of the heap-backed room path: one write to the data allocation
at `len`, then the receiver `len` update at offset 552. -/
def appendHeapRoomFinalHeap (allocId base slot len cap dataExtent b : Nat) : Heap :=
  heapWrite
    (heapWrite (appendBufferRoomHeap allocId base slot len cap dataExtent)
      (allocId + 1) len b 1)
    allocId (base + 552) (len + 1) 8

/-- Final heap after a heap-backed room write into an arbitrary data
allocation. -/
def appendHeapRoomDataFinalHeap (allocId base slot len cap : Nat)
    (dataAlloc : Alloc) (b : Nat) : Heap :=
  heapWrite
    (heapWrite (appendBufferRoomHeapData allocId base slot len cap dataAlloc)
      (allocId + 1) len b 1)
    allocId (base + 552) (len + 1) 8

/-- A destination allocation for a prefix-preserving copy: the first `len`
bytes are readable copied bytes (all zero, matching the shipped inline storage
witness) and the remaining extent is zeroed but uninitialized. -/
def appendCopiedPrefixAlloc (len dataExtent : Nat) : Alloc :=
  { extent := dataExtent,
    bytes := fun _ => 0,
    init := fun j => decide (j < len) }

/-- Room path of `Buffer.appendByte` over a heap-backed receiver: the `heap`
optional-pointer slot holds a pointer into the distinct allocation at
`allocId + 1`, `base()` returns that pointer, the byte is written at
`data.offset + len`, and `len` increments in the receiver header. -/
theorem appendByte_heap_room_denotation
    (o : ExternOracle) (allocId base slot len cap dataExtent b : Nat)
    (hslot : slot = 1 + (allocId + 1) * 2 ^ 32)
    (hslot64 : slot < 2 ^ 64)
    (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hroom : len < cap) (hb : b ≤ 255)
    (hboundData : len + 1 ≤ dataExtent) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendHeapRoomState allocId base slot len cap dataExtent) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { initialState with heap := appendHeapRoomFinalHeap allocId base slot len cap dataExtent b } := by
  let hBase := appendBufferRoomHeap allocId base slot len cap dataExtent
  let hByte := heapWrite hBase (allocId + 1) len b 1
  let hLen := heapWrite hByte allocId (base + 552) (len + 1) 8
  let d : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false }
  let bd : PtrDesc :=
    { alloc := allocId + 1, offset := 0, elem := .u8,
      isConst := false, many := true }
  have hdoff : d.offset = base := rfl
  have hdalloc : d.alloc = allocId := rfl
  have hheapRead := appendBufferRoomHeap_read_heap allocId base slot len cap
    dataExtent d hdoff hdalloc hslot hslot64
  have hlenIdx := appendBufferRoomHeap_read_len allocId base slot len cap
    dataExtent d hdoff hdalloc hlen
  have hcapIdx := appendBufferRoomHeap_read_cap allocId base slot len cap
    dataExtent d hdoff hdalloc hcap
  have hlookData : hBase.lookup bd.alloc =
      some (Alloc.empty dataExtent) := by
    simpa [hBase, bd] using
      appendBufferRoomHeap_lookup_data allocId base slot len cap dataExtent
  have hboundW : bd.offset + len + 1 ≤ (Alloc.empty dataExtent).extent := by
    simp [bd, Alloc.empty]
    omega
  have hwrite : PtrOps.writeVal? bd Ty.u8 hBase len (appendByteVal b) =
      .ok hByte := by
    have h := writeVal_u8 (h := hBase) (d := bd) (a := Alloc.empty dataExtent)
      (i := len) (n := b) rfl rfl hlookData hboundW hb
    simpa [bd, hByte, appendByteVal] using h
  have hlookBuffer : hBase.lookup allocId =
      some (appendBufferAlloc base slot len cap) :=
    appendBufferRoomHeap_lookup allocId base slot len cap dataExtent
  have hlookByte : hByte.lookup allocId =
      some (appendBufferAlloc base slot len cap) := by
    have hne : allocId ≠ allocId + 1 := by omega
    exact heapWrite_lookup_ne hBase (allocId + 1) allocId len b 1 hne
      (appendBufferAlloc base slot len cap) hlookBuffer
  have hlenAfter : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 len)) := by
    apply readPtrField_usize_at (h := hByte) (d := d) (field := "len")
      (base := base) (off := 552) (val := len)
      (a := appendBufferAlloc base slot len cap) (Or.inl ⟨rfl, rfl⟩)
      hdoff ?_ ?_ ?_ ?_ hlen
    · simpa [d] using hlookByte
    · simp [appendBufferAlloc]
    · intro k hk
      have hk8 : k < 8 := hk
      have h1 : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by omega
      have h2 : base + 552 ≤ base + 552 + k ∧ base + 552 + k < base + 560 := by omega
      have h3 : ¬ (base + 560 ≤ base + 552 + k ∧ base + 552 + k < base + 568) := by omega
      have hsub : base + 552 + k - (base + 552) = k := by omega
      simp [appendBufferAlloc, h1, h2, h3, hsub]
    · intro k hk
      have hk8 : k < 8 := hk
      simp [appendBufferAlloc]
      omega
  have hlenSucc : len + 1 < 2 ^ 64 := by omega
  have hstoreLen : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (len + 1))) hByte = .ok hLen := by
    have hboundLen : d.offset + 560 ≤
        (appendBufferAlloc base slot len cap).extent := by
      simp [d, appendBufferAlloc]
    have h := storePtrField_len (h := hByte) (d := d)
      (a := appendBufferAlloc base slot len cap) (val := len + 1)
      (by simp [d]) (by simpa [d] using hlookByte) hboundLen hlenSucc
    simpa [hLen, d, hByte, hBase] using h
  have hmain := appendByte_room_any o allocId base len cap b hBase hByte hLen
    d bd hlen hcap hroom hb rfl rfl hheapRead hlenIdx hcapIdx hwrite
    hlenAfter hstoreLen
  simpa [hBase, hByte, hLen, appendHeapRoomState, appendHeapRoomFinalHeap]
    using hmain

/-- Ensure-success path over a heap-backed post-oracle buffer: the receiver was
a full inline buffer (`slot = 0`, `cap ≤ len`); the explicit `ensure` oracle
returns a grown receiver heap whose `heap` slot points into the data allocation
at `allocId + 1`, whose first `len` bytes are the preserved and initialized
prefix copied from the old inline storage, and the byte is written at
`data[len]` before the receiver length increments. -/
theorem appendByte_ensure_success_heap_denotation
    (o : ExternOracle)
    (allocId base slot len cap postSlot postCap b : Nat)
    (dataAlloc : Alloc)
    (hslotZero : slot = 0)
    (hpostSlot : postSlot = 1 + (allocId + 1) * 2 ^ 32)
    (hpostSlot64 : postSlot < 2 ^ 64)
    (hlen : len < 2 ^ 64) (hlenSucc : len + 1 < 2 ^ 64)
    (hcap : cap < 2 ^ 64) (hfull : cap ≤ len) (hb : b ≤ 255)
    (hboundData : len + 1 ≤ dataAlloc.extent)
    (hdataPreserve : ∀ k < len, dataAlloc.bytes k =
      (appendBufferAlloc base slot len cap).bytes (base + k))
    (hdataInit : ∀ k < len, dataAlloc.init k = true)
    (hcallOracle : o.call 1000
      [appendBufferReceiver allocId base, .scalar (.int false 64 1)]
      (appendBufferHeap allocId base slot len cap) =
      some (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit),
        appendBufferRoomHeapData allocId base postSlot len postCap
          dataAlloc))) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendBufferState allocId base slot len cap) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { appendBufferState allocId base slot len cap with
          heap := appendHeapRoomDataFinalHeap allocId base postSlot len
            postCap dataAlloc b } := by
  let postHeap := appendBufferRoomHeapData allocId base postSlot len postCap
    dataAlloc
  let hByte := heapWrite postHeap (allocId + 1) len b 1
  let hLen := heapWrite hByte allocId (base + 552) (len + 1) 8
  let d : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false }
  let bd : PtrDesc :=
    { alloc := allocId + 1, offset := 0, elem := .u8,
      isConst := false, many := true }
  let selfVal : Val := appendBufferReceiver allocId base
  have henv0 : Env.lookup (appendEntryState allocId base slot len cap b).env 0 =
      some ⟨0, selfVal, .const⟩ :=
    appendEntryState_lookup0 allocId base slot len cap b
  have henv0Post : Env.lookup
      ({ appendEntryState allocId base slot len cap b with heap := postHeap } : State).env 0 =
      some ⟨0, selfVal, .const⟩ := by
    simpa [appendEntryState] using henv0
  have hself : selfVal = .singlePtr d bufferTy := rfl
  have hdoff : d.offset = base := rfl
  have hdalloc : d.alloc = allocId := rfl
  have hslot64 : slot < 2 ^ 64 := by rw [hslotZero]; decide
  have hpostHeapRead := appendBufferRoomHeapData_read_heap allocId base postSlot
    len postCap dataAlloc d hdoff hdalloc hpostSlot hpostSlot64
  have hbase : runTask appendByteProgram o 95
      (.expr { appendEntryState allocId base slot len cap b with heap := postHeap }
        appendBaseCall) =
      .ev (.ok (.manyPtr bd Ty.u8)
        { appendEntryState allocId base slot len cap b with heap := postHeap }) := by
    have hvty : (Val.manyPtr bd Ty.u8).hasTy (.manyPtr false Ty.u8) = true := by
      simp [Val.hasTy, Val.ty?, ty_beq_self, bd]
    have hfield : readPtrField? appendByteProgram d bufferTy "heap" postHeap =
        .ok (.opt (.manyPtr false Ty.u8) (some (.manyPtr bd Ty.u8))) := by
      simpa [postHeap, bd] using hpostHeapRead
    have h := appendBaseCall_some o
      { appendEntryState allocId base slot len cap b with heap := postHeap }
      d allocId base selfVal (.manyPtr bd Ty.u8) henv0Post hself hfield hvty
    simpa using h
  have hlen1 : readPtrField? appendByteProgram d bufferTy "len" postHeap =
      .ok (.scalar (.int false 64 len)) :=
    appendBufferRoomHeapData_read_len allocId base postSlot len postCap
      dataAlloc d hdoff hdalloc hlen
  have hlookData : postHeap.lookup bd.alloc = some dataAlloc := by
    simpa [postHeap, bd] using
      appendBufferRoomHeapData_lookup_data allocId base postSlot len postCap
        dataAlloc
  have hboundW : bd.offset + len + 1 ≤ dataAlloc.extent := by
    simpa [bd] using hboundData
  have hwrite : PtrOps.writeVal? bd Ty.u8 postHeap len (appendByteVal b) =
      .ok hByte := by
    have h := writeVal_u8 (h := postHeap) (d := bd)
      (a := dataAlloc) (i := len) (n := b) rfl rfl hlookData
      hboundW hb
    simpa [bd, hByte, appendByteVal] using h
  have hlookBuffer : postHeap.lookup allocId =
      some (appendBufferAlloc base postSlot len postCap) :=
    appendBufferRoomHeapData_lookup allocId base postSlot len postCap dataAlloc
  have hlookByte : hByte.lookup allocId =
      some (appendBufferAlloc base postSlot len postCap) := by
    have hne : allocId ≠ allocId + 1 := by omega
    exact heapWrite_lookup_ne postHeap (allocId + 1) allocId len b 1 hne
      (appendBufferAlloc base postSlot len postCap) hlookBuffer
  have hlen2 : readPtrField? appendByteProgram d bufferTy "len" hByte =
      .ok (.scalar (.int false 64 len)) := by
    apply readPtrField_usize_at (h := hByte) (d := d) (field := "len")
      (base := base) (off := 552) (val := len)
      (a := appendBufferAlloc base postSlot len postCap) (Or.inl ⟨rfl, rfl⟩)
      hdoff ?_ ?_ ?_ ?_ hlen
    · simpa [d] using hlookByte
    · simp [appendBufferAlloc]
    · intro k hk
      have hk8 : k < 8 := hk
      have h1 : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by omega
      have h2 : base + 552 ≤ base + 552 + k ∧ base + 552 + k < base + 560 := by omega
      have h3 : ¬ (base + 560 ≤ base + 552 + k ∧ base + 552 + k < base + 568) := by omega
      have hsub : base + 552 + k - (base + 552) = k := by omega
      simp [appendBufferAlloc, h1, h2, hsub]
    · intro k hk
      have hk8 : k < 8 := hk
      simp [appendBufferAlloc]
      omega
  have hstoreLen : storePtrField? appendByteProgram d bufferTy "len"
      (.scalar (.int false 64 (len + 1))) hByte = .ok hLen := by
    have hboundLen : d.offset + 560 ≤
        (appendBufferAlloc base postSlot len postCap).extent := by
      simp [d, appendBufferAlloc]
    have h := storePtrField_len (h := hByte) (d := d)
      (a := appendBufferAlloc base postSlot len postCap) (val := len + 1)
      (by simp [d]) (by simpa [d] using hlookByte) hboundLen hlenSucc
    simpa [hLen, d, hByte, postHeap] using h
  have hmain := appendByte_ensure_success o allocId base slot len cap b
    postHeap hByte hLen d bd hslot64 hlen hcap hfull rfl hcallOracle hbase
    hlen1 hwrite hlen2 hlenSucc hstoreLen
  simpa [hLen, hByte, postHeap, appendHeapRoomDataFinalHeap] using hmain

/-- Ensure-error path from a raw extern error result: when the extern oracle
reports the error directly (`Except.error`), `try` propagates it unchanged and
the receiver heap is untouched. -/
theorem appendByte_ensure_raw_error
    (o : ExternOracle) (allocId base slot len cap b code : Nat)
    (hslot : slot < 2 ^ 64) (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hfull : cap ≤ len)
    (hcode : (List.range 12).contains code = true)
    (hcallOracle : o.call 1000
      [appendBufferReceiver allocId base, .scalar (.int false 64 1)]
      (appendBufferHeap allocId base slot len cap) = some (.error code)) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendBufferState allocId base slot len cap) =
      .ok (.err appendEncodeErrorVoidTy code)
        (appendBufferState allocId base slot len cap) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let st0 : State := appendBufferState allocId base slot len cap
  let stEntry : State := appendEntryState allocId base slot len cap b
  let d : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false }
  let selfVal : Val := appendBufferReceiver allocId base
  let bVal : Val := appendByteVal b
  let hBase : Heap := appendBufferHeap allocId base slot len cap
  have henv0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ :=
    appendEntryState_lookup0 allocId base slot len cap b
  have hself : selfVal = .singlePtr d bufferTy := rfl
  have hlenIdx : readPtrField? appendByteProgram d bufferTy "len"
      stEntry.heap = .ok (.scalar (.int false 64 len)) := by
    have h := appendBufferHeap_read_len allocId base slot len cap d
      (by simp [d]) (by simp [d]) hlen
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hcapIdx : readPtrField? appendByteProgram d bufferTy "cap"
      stEntry.heap = .ok (.scalar (.int false 64 cap)) := by
    have h := appendBufferHeap_read_cap allocId base slot len cap d
      (by simp [d]) (by simp [d]) hcap
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hdec : decide (cap ≤ len) = true := decide_eq_true (by omega)
  have hcond := appendCond_eval o stEntry d selfVal len cap henv0 hself
    hlenIdx hcapIdx
  have hcond' : runTask p oo 96 (.expr stEntry appendCond) =
      .ev (.ok (.scalar (.bool true)) stEntry) := by
    simpa [p, oo, hdec] using hcond
  have hevalCall : runTask p oo 94 (.expr stEntry appendEnsureCall) =
      .ev (.err code stEntry) := by
    have horacleCall : o.call 1000
        [selfVal, .scalar (.int false 64 1)] stEntry.heap =
        some (.error code) := by
      simpa [stEntry, appendEntryState, appendBufferState, selfVal, hBase]
        using hcallOracle
    have h := appendEnsureCall_eval o stEntry selfVal henv0 (.error code)
      horacleCall
    simpa [p, oo, appendEnsureCall, appendByteVal] using h
  have htry : runTask p oo 95 (.expr stEntry appendTryEnsure) =
      .ev (.err code stEntry) := by
    rw [runTask.eq_def]
    simp [appendTryEnsure, evalThen, TaskRes.asEval, hevalCall]
  have hexprStmt : runTask p oo 96
      (.stmt stEntry (.exprStmt s100 appendTryEnsure)) =
      .ex (.errored code stEntry) :=
    runTask_stmt_exprStmt_errored p oo 95 stEntry stEntry s100
      appendTryEnsure code htry
  have hcondStmt : runTask p oo 97
      (.stmt stEntry (.ite s100 appendCond
        (.exprStmt s100 appendTryEnsure) (.skip s100))) =
      .ex (.errored code stEntry) := by
    have h := runTask_stmt_ite_true p oo 96 stEntry s100 appendCond
      (.exprStmt s100 appendTryEnsure) (.skip s100) stEntry hcond'
    simpa [hexprStmt] using h
  have hbody : runTask p oo 98
      (.stmt stEntry (.seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
        (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100))))) =
      .ex (.errored code stEntry) :=
    runTask_stmt_seq_errored p oo 97 stEntry s100
      (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
      (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100)))
      code stEntry hcondStmt
  have hdeEntry : ({ stEntry with defers := [] } : State) = stEntry := by
    simp [stEntry, appendEntryState]
  have hbody' : runTask p oo 98
      (.stmt { stEntry with defers := [] } appendByteFunc.body) =
      .ex (.errored code stEntry) := by
    simpa [appendByteFunc, hdeEntry] using hbody
  have hdefers : stEntry.defers = [] := rfl
  have hblock : runTask p oo 99
      (.stmt stEntry (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.errored code stEntry) := by
    have h := runTask_stmt_block_errored p oo 97 stEntry appendByteFunc.span
      appendByteFunc.body code stEntry hbody' hdefers
    simpa using h
  have hfunc : p.func? 1 = some appendByteFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hargsLen : ([selfVal, bVal] : List Val).length =
      appendByteFunc.params.length := by
    simp [appendByteFunc]
  have hblockCall : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.errored code stEntry) := by
    simpa [stEntry, appendEntryState, st0, selfVal, bVal] using hblock
  have hcallrun := runTask_call_errored_errorUnion p oo 99 1
    [selfVal, bVal] st0 appendByteFunc (List.range 12) .unit code
    stEntry hfunc hargsLen rfl hcode hblockCall
  have hrestore : ({ stEntry with env := st0.env, defers := st0.defers } : State) =
      st0 := by
    simp [stEntry, appendEntryState, st0, appendBufferState]
  have hcall : call appendByteProgram o 100 1 [selfVal, bVal] st0 =
      .ok (.err appendEncodeErrorVoidTy code) st0 := by
    simp only [call]
    rw [show appendByteProgram = p from rfl, show o = oo from rfl]
    rw [show (100 : Nat) = 99 + 1 from rfl]
    rw [hcallrun]
    simp only [TaskRes.asRun]
    rw [hrestore]
    rfl
  simpa [selfVal, bVal, appendBufferReceiver, appendByteVal, st0] using hcall

/-- Ensure-unmodeled path: when the extern oracle has no result for the
`ensure` call, the fault propagates through `try` and the call. -/
theorem appendByte_ensure_unmodeled
    (o : ExternOracle) (allocId base slot len cap b : Nat)
    (hslot : slot < 2 ^ 64) (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hfull : cap ≤ len)
    (hcallOracle : o.call 1000
      [appendBufferReceiver allocId base, .scalar (.int false 64 1)]
      (appendBufferHeap allocId base slot len cap) = none) :
    call appendByteProgram o 100 1
      [appendBufferReceiver allocId base, appendByteVal b]
      (appendBufferState allocId base slot len cap) =
      .fault (.unmodeledExtern 1000) := by
  let p : Program := appendByteProgram
  let oo : ExternOracle := o
  let st0 : State := appendBufferState allocId base slot len cap
  let stEntry : State := appendEntryState allocId base slot len cap b
  let d : PtrDesc :=
    { alloc := allocId, offset := base, elem := .u8,
      isConst := false, many := false }
  let selfVal : Val := appendBufferReceiver allocId base
  let bVal : Val := appendByteVal b
  let hBase : Heap := appendBufferHeap allocId base slot len cap
  have henv0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ :=
    appendEntryState_lookup0 allocId base slot len cap b
  have hself : selfVal = .singlePtr d bufferTy := rfl
  have hlenIdx : readPtrField? appendByteProgram d bufferTy "len"
      stEntry.heap = .ok (.scalar (.int false 64 len)) := by
    have h := appendBufferHeap_read_len allocId base slot len cap d
      (by simp [d]) (by simp [d]) hlen
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hcapIdx : readPtrField? appendByteProgram d bufferTy "cap"
      stEntry.heap = .ok (.scalar (.int false 64 cap)) := by
    have h := appendBufferHeap_read_cap allocId base slot len cap d
      (by simp [d]) (by simp [d]) hcap
    simpa [stEntry, appendEntryState, appendBufferState, hBase] using h
  have hdec : decide (cap ≤ len) = true := decide_eq_true (by omega)
  have hcond := appendCond_eval o stEntry d selfVal len cap henv0 hself
    hlenIdx hcapIdx
  have hcond' : runTask p oo 96 (.expr stEntry appendCond) =
      .ev (.ok (.scalar (.bool true)) stEntry) := by
    simpa [p, oo, hdec] using hcond
  have hevalCall : runTask p oo 94 (.expr stEntry appendEnsureCall) =
      .ev (.fault (.unmodeledExtern 1000)) := by
    have horacleCall : o.call 1000
        [selfVal, .scalar (.int false 64 1)] stEntry.heap = none := by
      simpa [stEntry, appendEntryState, appendBufferState, selfVal, hBase]
        using hcallOracle
    have hargs : runTask p oo 93
        (.args stEntry [appendSelfExpr, .intLit s100 Ty.usize 1]) =
        .evArgs (.ok [selfVal, .scalar (.int false 64 1)] stEntry) := by
      have hl92 : runTask p oo 92 (.expr stEntry appendSelfExpr) =
          .ev (.ok selfVal stEntry) := by
        have h := runTask_expr_local p oo 91 stEntry s100 0 (.ptr false bufferTy)
          ⟨0, selfVal, .const⟩ henv0
        simpa [appendSelfExpr] using h
      have hlit91 : runTask p oo 91
          (.expr stEntry (.intLit s100 Ty.usize 1)) =
          .ev (.ok (.scalar (.int false 64 1)) stEntry) := by
        apply runTask_expr_intLit p oo 90 stEntry s100 Ty.usize 1
          (.scalar (.int false 64 1))
        simp [Val.ofIntAt?, SVal.ofIntAt?]
      have hnil91 : runTask p oo 91 (.args stEntry []) =
          .evArgs (.ok [] stEntry) := runTask_args_nil p oo 90 stEntry
      have hrest92 : runTask p oo 92
          (.args stEntry [.intLit s100 Ty.usize 1]) =
          .evArgs (.ok [.scalar (.int false 64 1)] stEntry) :=
        runTask_args_cons p oo 91 stEntry (.intLit s100 Ty.usize 1)
          [] (.scalar (.int false 64 1)) stEntry [] stEntry hlit91 hnil91
      exact runTask_args_cons p oo 92 stEntry appendSelfExpr
        [.intLit s100 Ty.usize 1] selfVal stEntry
        [.scalar (.int false 64 1)] stEntry hl92 hrest92
    rw [runTask.eq_def]
    simp only [appendEnsureCall, argsThen, TaskRes.asArgs, hargs]
    rw [horacleCall]
  have htry : runTask p oo 95 (.expr stEntry appendTryEnsure) =
      .ev (.fault (.unmodeledExtern 1000)) := by
    rw [runTask.eq_def]
    simp [appendTryEnsure, evalThen, TaskRes.asEval, hevalCall]
  have hexprStmt : runTask p oo 96
      (.stmt stEntry (.exprStmt s100 appendTryEnsure)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    rw [runTask.eq_def]
    simp [evalThenExit, TaskRes.asEval, htry]
  have hcondStmt : runTask p oo 97
      (.stmt stEntry (.ite s100 appendCond
        (.exprStmt s100 appendTryEnsure) (.skip s100))) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    have h := runTask_stmt_ite_true p oo 96 stEntry s100 appendCond
      (.exprStmt s100 appendTryEnsure) (.skip s100) stEntry hcond'
    simpa [hexprStmt] using h
  have hbody : runTask p oo 98
      (.stmt stEntry (.seq s100
        (.ite s100 appendCond (.exprStmt s100 appendTryEnsure) (.skip s100))
        (.seq s100 appendStoreByte (.seq s100 appendIncLen (.skip s100))))) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    rw [runTask.eq_def]
    simp [execThen, TaskRes.asExit, hcondStmt]
  have hdeEntry : ({ stEntry with defers := [] } : State) = stEntry := by
    simp [stEntry, appendEntryState]
  have hbody' : runTask p oo 98
      (.stmt { stEntry with defers := [] } appendByteFunc.body) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    simpa [appendByteFunc, hdeEntry] using hbody
  have hblock : runTask p oo 99
      (.stmt stEntry (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    rw [runTask.eq_def]
    simp [TaskRes.asExit, hbody']
  have hfunc : p.func? 1 = some appendByteFunc := by
    simp [p, appendByteProgram, Program.func?, bufferBaseFunc, appendByteFunc]
  have hargsLen : ([selfVal, bVal] : List Val).length =
      appendByteFunc.params.length := by
    simp [appendByteFunc]
  have hblockCall : runTask p oo 99
      (.stmt { st0 with
          env := Env.ofParams appendByteFunc.params [selfVal, bVal],
          defers := [] }
        (Stmt.block appendByteFunc.span appendByteFunc.body)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    simpa [stEntry, appendEntryState, st0, selfVal, bVal] using hblock
  have hcallrun : runTask p oo 100 (.call 1 [selfVal, bVal] st0) =
      .run (.fault (.unmodeledExtern 1000)) := by
    rw [runTask.eq_def]
    simp [hfunc, hargsLen, hblockCall, TaskRes.asExit]
  simp only [call]
  rw [show appendByteProgram = p from rfl, show o = oo from rfl]
  rw [hcallrun]
  rfl

def appendRawErrorOracle (code : Nat) : ExternOracle :=
  ⟨fun fid _ _ =>
    if fid = 1000 then some (.error code) else none⟩

theorem appendByte_heap_room_witness :
    call appendByteProgram ExternOracle.never 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendHeapRoomState 0 0 (1 + 2 ^ 32) 0 512 512) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { initialState with heap := appendHeapRoomFinalHeap 0 0 (1 + 2 ^ 32) 0 512 512 0x41 } :=
  appendByte_heap_room_denotation ExternOracle.never 0 0 (1 + 2 ^ 32)
    0 512 512 0x41 rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem appendByte_ensure_success_heap_witness :
    call appendByteProgram
        (appendEnsureSuccessOracle
          (appendBufferRoomHeapData 0 0 (1 + 2 ^ 32) 512 8192
            (appendCopiedPrefixAlloc 512 8192))) 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendBufferState 0 0 0 512 512) =
      .ok (.ok appendEncodeErrorVoidTy (.scalar .unit))
        { appendBufferState 0 0 0 512 512 with
          heap := appendHeapRoomDataFinalHeap 0 0 (1 + 2 ^ 32) 512 8192
            (appendCopiedPrefixAlloc 512 8192) 0x41 } := by
  let dataAlloc := appendCopiedPrefixAlloc 512 8192
  have hcall : (appendEnsureSuccessOracle
      (appendBufferRoomHeapData 0 0 (1 + 2 ^ 32) 512 8192 dataAlloc)).call 1000
      [appendBufferReceiver 0 0, .scalar (.int false 64 1)]
      (appendBufferHeap 0 0 0 512 512) =
      some (.ok (.ok appendEncodeErrorVoidTy (.scalar .unit),
        appendBufferRoomHeapData 0 0 (1 + 2 ^ 32) 512 8192 dataAlloc)) := by
    simp [appendEnsureSuccessOracle]
  have hpreserve : ∀ k < 512, dataAlloc.bytes k =
      (appendBufferAlloc 0 0 512 512).bytes (0 + k) := by
    intro k hk
    have h1 : ¬ (0 + 512 ≤ k ∧ k < 520) := by omega
    have h2 : ¬ (0 + 552 ≤ k ∧ k < 560) := by omega
    have h3 : ¬ (0 + 560 ≤ k ∧ k < 568) := by omega
    simp [dataAlloc, appendCopiedPrefixAlloc, appendBufferAlloc, h1, h2, h3]
  have hinit : ∀ k < 512, dataAlloc.init k = true := by
    intro k hk
    simp [dataAlloc, appendCopiedPrefixAlloc, hk]
  exact appendByte_ensure_success_heap_denotation
    (appendEnsureSuccessOracle
      (appendBufferRoomHeapData 0 0 (1 + 2 ^ 32) 512 8192 dataAlloc))
    0 0 0 512 512 (1 + 2 ^ 32) 8192 0x41 dataAlloc
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hpreserve hinit hcall

theorem appendByte_ensure_raw_error_witness :
    call appendByteProgram (appendRawErrorOracle 3) 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendBufferState 0 0 0 512 512) =
      .ok (.err appendEncodeErrorVoidTy 3)
        (appendBufferState 0 0 0 512 512) := by
  have hcall : (appendRawErrorOracle 3).call 1000
      [appendBufferReceiver 0 0, .scalar (.int false 64 1)]
      (appendBufferHeap 0 0 0 512 512) = some (.error 3) := by
    simp [appendRawErrorOracle]
  exact appendByte_ensure_raw_error (appendRawErrorOracle 3) 0 0 0 512 512
    0x41 3 (by decide) (by decide) (by decide) (by decide) (by decide) hcall

theorem appendByte_ensure_unmodeled_witness :
    call appendByteProgram ExternOracle.never 100 1
      [appendBufferReceiver 0 0, appendByteVal 0x41]
      (appendBufferState 0 0 0 512 512) =
      .fault (.unmodeledExtern 1000) := by
  have hcall : ExternOracle.never.call 1000
      [appendBufferReceiver 0 0, .scalar (.int false 64 1)]
      (appendBufferHeap 0 0 0 512 512) = none := by
    simp [ExternOracle.never]
  exact appendByte_ensure_unmodeled ExternOracle.never 0 0 0 512 512
    0x41 (by decide) (by decide) (by decide) (by decide) hcall

#print axioms appendBufferHeap_lookup
#print axioms bytesNat_of_shiftBytes
#print axioms bytesNat_eq_of_shift8
#print axioms uninit?_none_of_readable_range
#print axioms readPtrField_heap_of
#print axioms readPtrField_usize_at
#print axioms appendBufferAlloc_readable_slot
#print axioms appendBufferAlloc_readable_len
#print axioms appendBufferAlloc_readable_cap
#print axioms appendBufferHeap_read_heap
#print axioms appendBufferHeap_read_len
#print axioms appendBufferHeap_read_cap
#print axioms writeVal_u8
#print axioms writeVal_usize
#print axioms storePtrField_len
#print axioms runTask_stmt_store_manyPtr
#print axioms runTask_stmt_seq
#print axioms runTask_stmt_seq_errored
#print axioms runTask_stmt_skip_succ
#print axioms runTask_stmt_ite_true
#print axioms runTask_stmt_ite_false
#print axioms runTask_stmt_block_normal
#print axioms runTask_stmt_block_errored
#print axioms runTask_expr_tryE_ok
#print axioms runTask_expr_tryE_err
#print axioms runTask_stmt_exprStmt_normal
#print axioms runTask_stmt_exprStmt_errored
#print axioms runTask_expr_callExtern_result
#print axioms runTask_expr_call
#print axioms runTask_expr_field
#print axioms runTask_stmt_storeField_ptr
#print axioms runTask_call_normal_errorUnion_unit
#print axioms runTask_call_errored_errorUnion
#print axioms appendCond_eval
#print axioms appendTail_eval
#print axioms appendByte_program_wf
#print axioms append_bne_self
#print axioms appendEntryState_lookup0
#print axioms appendEntryState_lookup1
#print axioms heapWrite_lookup_extent
#print axioms readPtrField_len_after_heapWrite
#print axioms appendEnsureCall_eval
#print axioms appendBaseCall_finish
#print axioms appendBaseCall_none
#print axioms appendBaseCall_some
#print axioms appendByte_room_denotation
#print axioms appendByte_ensure_error
#print axioms appendByte_ensure_success
#print axioms appendByte_room_witness
#print axioms appendByte_room_witness_readout
#print axioms appendByte_ensure_error_witness
#print axioms appendByte_ensure_success_witness
#print axioms appendByte_ensure_success_heap_denotation
#print axioms appendByte_ensure_success_heap_witness
#print axioms heapWrite_lookup_ne
#print axioms appendBufferRoomHeapData_lookup
#print axioms appendBufferRoomHeapData_lookup_data
#print axioms appendBufferRoomHeapData_read_heap
#print axioms appendBufferRoomHeapData_read_len
#print axioms appendBufferRoomHeapData_read_cap
#print axioms appendBufferRoomHeap_lookup
#print axioms appendBufferRoomHeap_lookup_data
#print axioms appendBufferRoomHeap_read_heap
#print axioms appendBufferRoomHeap_read_len
#print axioms appendBufferRoomHeap_read_cap
#print axioms appendByte_room_any
#print axioms appendByte_heap_room_denotation
#print axioms appendByte_ensure_raw_error
#print axioms appendByte_ensure_unmodeled
#print axioms appendByte_heap_room_witness
#print axioms appendByte_ensure_raw_error_witness
#print axioms appendByte_ensure_unmodeled_witness

end Zjson.Theory.ZigSubset.SourceClosure
