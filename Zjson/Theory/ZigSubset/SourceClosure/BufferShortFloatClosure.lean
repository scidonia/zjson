/-
Source closure of the shipped `Buffer.appendShortFloat` slice
(`python/src/zigolean_dumps.zig:90-95`).

The slice reserves the short-float span through the still-walled
`Buffer.ensure`, asks the still-walled `writeShortFloat` search for a short
form at `base() + len`, returns false when it declines, and otherwise records
the written length.  This module pins the exact source text and the
`max_short_float` reserve, source-encodes the slice into a Z0 program with
`Buffer.base` from `BufferBaseClosure.lean` and explicit extern boundaries for
`ensure` and `writeShortFloat`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.BufferBaseClosure
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc SliceDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def shortFloatSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

def appendShortFloatSourceText : String :=
  "    pub fn appendShortFloat(self: *Buffer, value: f64) EncodeError!bool {\n" ++
  "        try self.ensure(max_short_float);\n" ++
  "        const len = writeShortFloat(self.base() + self.len, value) orelse return false;\n" ++
  "        self.len += len;\n" ++
  "        return true;\n" ++
  "    }\n"

def appendShortFloatSha256 : String :=
  "045ce09f6386e17178cff02141b938f39ebcbaa26aa51d601b4575810d140cd4"

def maxShortFloatSourceText : String := "const max_short_float = 32;\n"

def maxShortFloatSha256 : String :=
  "3a7aee35c01a22403692476f166e4a5de442a9ee444e33ded5c5f7c6932571a7"

def appendShortFloatPins : List SourcePin :=
  [⟨"Buffer.appendShortFloat", "python/src/zigolean_dumps.zig", 90, 95,
     appendShortFloatSourceText, appendShortFloatSha256⟩,
   ⟨"max_short_float", "python/src/zigolean_dumps.zig", 218, 218,
     maxShortFloatSourceText, maxShortFloatSha256⟩]

private def shortFloatDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem appendShortFloatPins_count : appendShortFloatPins.length = 2 := by
  decide

theorem appendShortFloatPins_digests :
    appendShortFloatPins.all (fun p => shortFloatDigestShape p.sha256) = true := by
  decide

def shortFloatEncodeErrorVoidTy : Ty := .errorUnion (List.range 12) .unit

def shortFloatEncodeErrorBoolTy : Ty := .errorUnion (List.range 12) .bool

def shortFloatEnsureDecl : ExternDecl :=
  { id := 1000,
    params := [.ptr false bufferTy, Ty.usize],
    ret := shortFloatEncodeErrorVoidTy,
    variadic := false,
    cCall := false }

def shortFloatWriteDecl : ExternDecl :=
  { id := 1001,
    params := [.manyPtr false Ty.u8, Ty.f64],
    ret := .optional Ty.usize,
    variadic := false,
    cCall := false }

def shortFloatGlobals : List GlobalDecl :=
  [⟨"max_short_float", Ty.usize, 32⟩]

private def shortFloatSelfExpr : Expr := .local s100 0 (.ptr false bufferTy)
private def shortFloatValueExpr : Expr := .local s100 1 Ty.f64

private def shortFloatLenField : Expr :=
  .field s100 Ty.usize shortFloatSelfExpr "len"

private def shortFloatEnsureCall : Expr :=
  .callExtern s100 1000 shortFloatEncodeErrorVoidTy
    [shortFloatSelfExpr, .comptimeConst s100 Ty.usize "max_short_float"]

private def shortFloatTryEnsure : Expr :=
  .tryE s100 .unit (List.range 12) shortFloatEnsureCall

private def shortFloatBaseCall : Expr :=
  .call s100 0 (.manyPtr false Ty.u8) [shortFloatSelfExpr]

private def shortFloatWriteCall : Expr :=
  .callExtern s100 1001 (.optional Ty.usize)
    [ .binop s100 (.manyPtr false Ty.u8) .add
        shortFloatBaseCall shortFloatLenField,
      shortFloatValueExpr ]

def appendShortFloatFunc : Func :=
  { span := s100
    id := 1
    params := [⟨s100, 0, .ptr false bufferTy⟩, ⟨s100, 1, Ty.f64⟩]
    ret := shortFloatEncodeErrorBoolTy
    body :=
      .seq s100
        (.exprStmt s100 shortFloatTryEnsure)
        (.decl s100 .var 2 Ty.usize (.intLit s100 Ty.usize 0)
          (.ifOpt s100 shortFloatWriteCall 3
            (.seq s100
              (.assign s100 2 (.local s100 3 Ty.usize))
              (.seq s100
                (.storeField s100 shortFloatSelfExpr "len"
                  (.binop s100 Ty.usize .add shortFloatLenField
                    (.local s100 2 Ty.usize)))
                (.ret s100 (.boolLit s100 true))))
            (.ret s100 (.boolLit s100 false)))) }

def appendShortFloatProgram : Program :=
  { funcs := [bufferBaseFunc, appendShortFloatFunc],
    externs := [shortFloatEnsureDecl, shortFloatWriteDecl],
    asserts := [], entry := 1,
    layout := bufferLayout,
    globals := shortFloatGlobals,
    tables := [] }

private def shortFloatCtx : EncCtx :=
  { types := [("Buffer", bufferTy),
      ("EncodeError", shortFloatEncodeErrorVoidTy)],
    baseFuncs := [bufferBaseFunc],
    funcSigs := [("base", 0, [.ptr false bufferTy], .manyPtr false Ty.u8)],
    externs := [shortFloatEnsureDecl, shortFloatWriteDecl],
    externSigs :=
      [("ensure", 1000, [.ptr false bufferTy, Ty.usize],
        shortFloatEncodeErrorVoidTy),
       ("writeShortFloat", 1001, [.manyPtr false Ty.u8, Ty.f64],
        .optional Ty.usize)],
    globals := shortFloatGlobals,
    layout := bufferLayout,
    spans := shortFloatSpans }

#guard (match encodeSourceExt? shortFloatCtx appendShortFloatSourceText with
  | some p =>
      p.funcs == [bufferBaseFunc, appendShortFloatFunc] &&
        p.externs == [shortFloatEnsureDecl, shortFloatWriteDecl] &&
        p.asserts.isEmpty &&
        p.entry == appendShortFloatProgram.entry &&
        p.layout == appendShortFloatProgram.layout &&
        p.globals == appendShortFloatProgram.globals &&
        p.tables.isEmpty
  | none => false)

/-! ## Canonical Buffer states, oracle boundary, and denotation -/

def shortFloatReceiverDesc (alloc base : Nat) : PtrDesc :=
  { alloc := alloc, offset := base, elem := .u8, isConst := false, many := false }

def shortFloatManyPtrDesc (alloc base : Nat) : PtrDesc :=
  { alloc := alloc, offset := base, elem := .u8, isConst := false, many := true }

def shortFloatReceiver (alloc base : Nat) : Val :=
  .singlePtr (shortFloatReceiverDesc alloc base) bufferTy

def shortFloatBasePtr (alloc base slot : Nat) : Val :=
  if slot = 0 then
    .manyPtr (shortFloatManyPtrDesc alloc base) Ty.u8
  else
    .manyPtr
      { alloc := (slot - 1) / 2 ^ 32,
        offset := (slot - 1) % 2 ^ 32,
        elem := .u8, isConst := false, many := true }
      Ty.u8

def shortFloatAddedBasePtr (alloc base slot len : Nat) : Val :=
  if slot = 0 then
    .manyPtr
      { alloc := alloc, offset := base + len, elem := .u8,
        isConst := false, many := true }
      Ty.u8
  else
    .manyPtr
      { alloc := (slot - 1) / 2 ^ 32,
        offset := (slot - 1) % 2 ^ 32 + len,
        elem := .u8, isConst := false, many := true }
      Ty.u8

def shortFloatHeapField (alloc base slot : Nat) : Val :=
  if slot = 0 then .opt (.manyPtr false Ty.u8) none
  else .opt (.manyPtr false Ty.u8) (some (shortFloatBasePtr alloc base slot))

def shortFloatHeapSlotCanonical (a : Alloc) (base slot : Nat) : Prop :=
  base + 520 ≤ a.extent ∧
  (∀ k, k < 8 → a.readable (base + 512 + k) = true) ∧
  (∀ k, k < 8 → a.bytes (base + 512 + k) =
    UInt8.ofNat (Nat.shiftRight slot (8 * k))) ∧
  slot < 2 ^ 64

def shortFloatLenSlotCanonical (a : Alloc) (base len : Nat) : Prop :=
  base + 560 ≤ a.extent ∧
  (∀ k, k < 8 → a.readable (base + 552 + k) = true) ∧
  (∀ k, k < 8 → a.bytes (base + 552 + k) =
    UInt8.ofNat (Nat.shiftRight len (8 * k))) ∧
  len < 2 ^ 64

def shortFloatAllocCanonical (a : Alloc) (base slot len : Nat) : Prop :=
  shortFloatHeapSlotCanonical a base slot ∧
  shortFloatLenSlotCanonical a base len ∧
  (if slot = 0 then base + len ≤ 2 ^ 64 - 1
   else (slot - 1) % 2 ^ 32 + len ≤ 2 ^ 64 - 1)

def shortFloatAlloc (base slot len : Nat) : Alloc :=
  { extent := base + 568
    bytes := fun j =>
      if base + 512 ≤ j ∧ j < base + 520 then
        UInt8.ofNat (Nat.shiftRight slot (8 * (j - (base + 512))))
      else if base + 552 ≤ j ∧ j < base + 560 then
        UInt8.ofNat (Nat.shiftRight len (8 * (j - (base + 552))))
      else 0
    init := fun j =>
      decide ((base + 512 ≤ j ∧ j < base + 520) ∨
        (base + 552 ≤ j ∧ j < base + 560)) }

def shortFloatHeap (alloc base slot len : Nat) : Heap :=
  Heap.empty.setAlloc alloc (shortFloatAlloc base slot len)

def shortFloatState (alloc base slot len : Nat) : State :=
  { initialState with heap := shortFloatHeap alloc base slot len }

def shortFloatAllocWrite (a : Alloc) (base v n : Nat) : Alloc :=
  { a with
    bytes := fun j =>
      if j < base + n ∧ base ≤ j then
        UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
      else a.bytes j
    init := fun j =>
      if j < base + n ∧ base ≤ j then true else a.init j }

def shortFloatHeapWrite (h : Heap) (alloc base v n : Nat) : Heap :=
  match h.lookup alloc with
  | none => h
  | some a => h.setAlloc alloc (shortFloatAllocWrite a base v n)

private theorem sf_val_ofIntAt_usize (n : Nat) (hn : n < 2 ^ 64) :
    Val.ofIntAt? Ty.usize n = some (.scalar (.int false 64 n)) := by
  simp [Ty.usize, Val.ofIntAt?, SVal.ofIntAt?, hn]

private theorem sf_evalBin_add_usize (m n : Nat) (h : m + n < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 (m + n))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem sf_evalBin_add_basePtr (alloc base slot len : Nat)
    (hbound : if slot = 0 then base + len ≤ 2 ^ 64 - 1
              else (slot - 1) % 2 ^ 32 + len ≤ 2 ^ 64 - 1) :
    evalBin .add (shortFloatBasePtr alloc base slot)
      (.scalar (.int false 64 len)) =
    .ok (shortFloatAddedBasePtr alloc base slot len) := by
  by_cases h0 : slot = 0
  · subst h0
    have hb : base + len ≤ 2 ^ 64 - 1 := by simpa using hbound
    simp [shortFloatBasePtr, shortFloatManyPtrDesc,
      shortFloatAddedBasePtr, evalBin, PtrOps.add?, Ty.u8,
      SliceDesc.maxUsize, hb, Ty.elemAddOK, Ty.byteSize?]
  · have hb : (slot - 1) % 2 ^ 32 + len ≤ 2 ^ 64 - 1 := by
      simpa [h0] using hbound
    simp [shortFloatBasePtr, shortFloatAddedBasePtr, h0, evalBin,
      PtrOps.add?, Ty.u8, SliceDesc.maxUsize, hb, Ty.elemAddOK, Ty.byteSize?]

private theorem sf_bytesNat_of_shiftBytes (a : Alloc) (base0 v : Nat) :
    ∀ n, (∀ j, j < n → a.bytes (base0 + j) =
        UInt8.ofNat (Nat.shiftRight v (8 * j))) →
      Ptr.bytesNat a base0 n = v % 2 ^ (8 * n) := by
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

private theorem sf_uninit?_none_of_readable_range
    (a : Alloc) (base : Nat) (n : Nat)
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      simp [Ptr.uninit?, hk, ih base (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem readPtrField_heap_canon
    (alloc base slot : Nat) (h : Heap) (a : Alloc)
    (hlook : h.lookup alloc = some a)
    (hh : shortFloatHeapSlotCanonical a base slot) :
    readPtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "heap" h =
    .ok (shortFloatHeapField alloc base slot) := by
  obtain ⟨hext, hread, hbytes, hslot⟩ := hh
  let fd : PtrDesc :=
    { alloc := alloc, offset := base + 512,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := false, many := false }
  have hbound : base + 512 + 8 ≤ a.extent := by omega
  have hle : decide (base + 512 + 8 ≤ a.extent) = true :=
    decide_eq_true hbound
  have huninit : Ptr.uninit? a (base + 512) 8 = none := by
    apply sf_uninit?_none_of_readable_range
    intro k hk
    simpa [Nat.add_assoc] using hread k hk
  have hbytesNat : Ptr.bytesNat a (base + 512) 8 = slot := by
    have hb : ∀ j, j < 8 → a.bytes ((base + 512) + j) =
        UInt8.ofNat (Nat.shiftRight slot (8 * j)) := by
      intro j hj
      simpa [Nat.add_assoc] using hbytes j hj
    have h := sf_bytesNat_of_shiftBytes a (base + 512) slot 8 hb
    rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hslot] at h
    exact h
  have hcore : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hfault : Ptr.readFault? fd h 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hreadPtr : Ptr.read? fd h 0 = .ok slot := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytesNat]
  have hof : Val.ofIntAt? (.optional (.manyPtr false Ty.u8)) slot =
      some (shortFloatHeapField alloc base slot) := by
    by_cases h0 : slot = 0
    · subst h0
      simp [shortFloatHeapField, Val.ofIntAt?, ptrFieldOK, Ty.toCoreTy?, hslot]
    · have hn : slot - 1 < 2 ^ 64 := by omega
      simp [shortFloatHeapField, h0, shortFloatBasePtr, Val.ofIntAt?,
        ptrFieldOK, Ty.toCoreTy?, Val.decodePackedPtr?, hslot, hn]
  have hval : PtrOps.readVal? fd (.optional (.manyPtr false Ty.u8)) h 0 =
      .ok (shortFloatHeapField alloc base slot) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, hreadPtr, hof]
  unfold readPtrField?
  simp [appendShortFloatProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?, ptrFieldOK,
    liftAccessExcept, fd, shortFloatReceiverDesc, hval]

private theorem readPtrField_len_canon
    (alloc base len : Nat) (h : Heap) (a : Alloc)
    (hlook : h.lookup alloc = some a)
    (hl : shortFloatLenSlotCanonical a base len) :
    readPtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "len" h =
    .ok (.scalar (.int false 64 len)) := by
  obtain ⟨hext, hread, hbytes, hlen⟩ := hl
  let fd : PtrDesc :=
    { alloc := alloc, offset := base + 552, elem := Zjson.Core.Ty.u64,
      isConst := false, many := false }
  have hbound : base + 552 + 8 ≤ a.extent := by omega
  have hle : decide (base + 552 + 8 ≤ a.extent) = true :=
    decide_eq_true hbound
  have huninit : Ptr.uninit? a (base + 552) 8 = none := by
    apply sf_uninit?_none_of_readable_range
    intro k hk
    simpa [Nat.add_assoc] using hread k hk
  have hbytesNat : Ptr.bytesNat a (base + 552) 8 = len := by
    have hb : ∀ j, j < 8 → a.bytes ((base + 552) + j) =
        UInt8.ofNat (Nat.shiftRight len (8 * j)) := by
      intro j hj
      simpa [Nat.add_assoc] using hbytes j hj
    have h := sf_bytesNat_of_shiftBytes a (base + 552) len 8 hb
    rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hlen] at h
    exact h
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault : Ptr.readFault? fd h 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hreadPtr : Ptr.read? fd h 0 = .ok len := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytesNat]
  have hof : Val.ofIntAt? Ty.usize len = some (.scalar (.int false 64 len)) :=
    sf_val_ofIntAt_usize len hlen
  have hval : PtrOps.readVal? fd Ty.usize h 0 =
      .ok (.scalar (.int false 64 len)) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.usize, Ty.byteSize?, hreadPtr, hof]
  unfold readPtrField?
  simp [appendShortFloatProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.usize, Ty.byteSize?, Ty.toCoreTy?,
    ptrFieldOK, liftAccessExcept, fd, shortFloatReceiverDesc, hval]

private theorem shortFloatHeapWrite_lookup_self
    (h : Heap) (alloc base v n : Nat) (a : Alloc)
    (hl : h.lookup alloc = some a) :
    (shortFloatHeapWrite h alloc base v n).lookup alloc =
      some (shortFloatAllocWrite a base v n) := by
  unfold shortFloatHeapWrite
  rw [hl]
  simp [Heap.setAlloc, Heap.lookup]

private theorem shortFloatHeapWrite_lookup_ne
    (h : Heap) (alloc base v n id : Nat) (hne : id ≠ alloc) :
    (shortFloatHeapWrite h alloc base v n).lookup id = h.lookup id := by
  unfold shortFloatHeapWrite
  cases hl : h.lookup alloc with
  | none => rfl
  | some a => simp [Heap.setAlloc, Heap.lookup, hne]

private theorem shortFloatAlloc_heap_readable (base slot len k : Nat) (hk : k < 8) :
    (shortFloatAlloc base slot len).readable (base + 512 + k) = true := by
  have hi : base + 512 ≤ base + 512 + k := by omega
  have hj : base + 512 + k < base + 520 := by omega
  have hin : (shortFloatAlloc base slot len).inBounds (base + 512 + k) = true := by
    unfold Alloc.inBounds
    apply decide_eq_true
    simp [shortFloatAlloc]
    omega
  have hinit : (shortFloatAlloc base slot len).init (base + 512 + k) = true := by
    simp [shortFloatAlloc, hi, hj]
  simp [Alloc.readable, hin, hinit]

private theorem shortFloatAlloc_heap_byte (base slot len k : Nat) (hk : k < 8) :
    (shortFloatAlloc base slot len).bytes (base + 512 + k) =
      UInt8.ofNat (Nat.shiftRight slot (8 * k)) := by
  have hi : base + 512 ≤ base + 512 + k := by omega
  have hj : base + 512 + k < base + 520 := by omega
  have hsub : base + 512 + k - (base + 512) = k := by omega
  simp [shortFloatAlloc, hi, hj, hsub]

private theorem shortFloatAlloc_len_readable (base slot len k : Nat) (hk : k < 8) :
    (shortFloatAlloc base slot len).readable (base + 552 + k) = true := by
  have hi : base + 552 ≤ base + 552 + k := by omega
  have hj : base + 552 + k < base + 560 := by omega
  have hnot : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by
    omega
  have hin : (shortFloatAlloc base slot len).inBounds (base + 552 + k) = true := by
    unfold Alloc.inBounds
    apply decide_eq_true
    simp [shortFloatAlloc]
    omega
  have hinit : (shortFloatAlloc base slot len).init (base + 552 + k) = true := by
    simp [shortFloatAlloc, hnot, hi, hj]
  simp [Alloc.readable, hin, hinit]

private theorem shortFloatAlloc_len_byte (base slot len k : Nat) (hk : k < 8) :
    (shortFloatAlloc base slot len).bytes (base + 552 + k) =
      UInt8.ofNat (Nat.shiftRight len (8 * k)) := by
  have hi : base + 552 ≤ base + 552 + k := by omega
  have hj : base + 552 + k < base + 560 := by omega
  have hnot : ¬ (base + 512 ≤ base + 552 + k ∧ base + 552 + k < base + 520) := by
    omega
  have hsub : base + 552 + k - (base + 552) = k := by omega
  simp [shortFloatAlloc, hnot, hi, hj, hsub]

private theorem shortFloatAlloc_canonical {base slot len : Nat}
    (hslot : slot < 2 ^ 64) (hlen : len < 2 ^ 64)
    (hbound : if slot = 0 then base + len ≤ 2 ^ 64 - 1
              else (slot - 1) % 2 ^ 32 + len ≤ 2 ^ 64 - 1) :
    shortFloatAllocCanonical (shortFloatAlloc base slot len) base slot len := by
  refine ⟨⟨?_, ?_, ?_, hslot⟩, ⟨?_, ?_, ?_, hlen⟩, hbound⟩
  · simp [shortFloatAlloc]
  · intro k hk
    exact shortFloatAlloc_heap_readable base slot len k hk
  · intro k hk
    exact shortFloatAlloc_heap_byte base slot len k hk
  · simp [shortFloatAlloc]
  · intro k hk
    exact shortFloatAlloc_len_readable base slot len k hk
  · intro k hk
    exact shortFloatAlloc_len_byte base slot len k hk

private theorem shortFloatAllocWrite_len_canonical
    {base lenW n : Nat} {aW : Alloc}
    (hext : base + 560 ≤ aW.extent)
    (hbound : lenW + n < 2 ^ 64) :
    shortFloatLenSlotCanonical
      (shortFloatAllocWrite aW (base + 552) (lenW + n) 8) base (lenW + n) := by
  refine ⟨?_, ?_, ?_, hbound⟩
  · simp [shortFloatAllocWrite, hext]
  · intro k hk
    have hi : base + 552 ≤ base + 552 + k := by omega
    have hj : base + 552 + k < base + 552 + 8 := by omega
    have hin : (shortFloatAllocWrite aW (base + 552) (lenW + n) 8).inBounds
        (base + 552 + k) = true := by
      unfold Alloc.inBounds
      apply decide_eq_true
      simp [shortFloatAllocWrite]
      omega
    have hinit : (shortFloatAllocWrite aW (base + 552) (lenW + n) 8).init
        (base + 552 + k) = true := by
      simp [shortFloatAllocWrite, hi, hj]
    simp [Alloc.readable, hin, hinit]
  · intro k hk
    have hi : base + 552 ≤ base + 552 + k := by omega
    have hj : base + 552 + k < base + 552 + 8 := by omega
    have hsub : base + 552 + k - (base + 552) = k := by omega
    simp [shortFloatAllocWrite, hi, hj, hsub]

private theorem shortFloatHeapWrite_len_read
    (h : Heap) (alloc base lenW n : Nat) (aW : Alloc)
    (hlook : h.lookup alloc = some aW)
    (hext : base + 560 ≤ aW.extent)
    (hbound : lenW + n < 2 ^ 64) :
    readPtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "len"
      (shortFloatHeapWrite h alloc (base + 552) (lenW + n) 8) =
    .ok (.scalar (.int false 64 (lenW + n))) := by
  have hlook' := shortFloatHeapWrite_lookup_self h alloc (base + 552) (lenW + n) 8 aW hlook
  have hcanonW := shortFloatAllocWrite_len_canonical (base := base)
    (lenW := lenW) (n := n) (aW := aW) hext hbound
  exact readPtrField_len_canon alloc base (lenW + n)
    (shortFloatHeapWrite h alloc (base + 552) (lenW + n) 8)
    (shortFloatAllocWrite aW (base + 552) (lenW + n) 8) hlook' hcanonW

private theorem sf_writeVal_usize
    (h : Heap) (alloc baseOff v : Nat) (a : Alloc)
    (hlook : h.lookup alloc = some a)
    (hv : v < 2 ^ 64) (hbound : baseOff + 8 ≤ a.extent) :
    PtrOps.writeVal?
      { alloc := alloc, offset := baseOff, elem := Zjson.Core.Ty.u64,
        isConst := false, many := false }
      Ty.usize h 0 (.scalar (.int false 64 v)) =
      .ok (shortFloatHeapWrite h alloc baseOff v 8) := by
  have hmax : v ≤ 2 ^ 64 - 1 := by omega
  have hbytes : Ty.usize.byteSize? = some 8 := rfl
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := alloc, offset := baseOff, elem := .u64,
          isConst := false, many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hmax]
  simp only [Ty.usize, Ty.byteSize?, hcore, if_true]
  have hwrite :
      Ptr.write?
        { alloc := alloc, offset := baseOff, elem := .u64,
          isConst := false, many := false } h 0 v =
        .ok (Ptr.storeLoop h alloc baseOff v 8 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    h alloc a hlook baseOff v 8 0 (by omega)]
  simp [shortFloatHeapWrite, shortFloatAllocWrite, hlook]

private theorem storePtrField_len
    (alloc base slot len v : Nat) (h : Heap) (a : Alloc)
    (hlook : h.lookup alloc = some a)
    (hcanon : shortFloatAllocCanonical a base slot len)
    (hv : v < 2 ^ 64) :
    storePtrField? appendShortFloatProgram (shortFloatReceiverDesc alloc base)
      bufferTy "len" (.scalar (.int false 64 v)) h =
    .ok (shortFloatHeapWrite h alloc (base + 552) v 8) := by
  have hbound : base + 552 + 8 ≤ a.extent := by
    have := hcanon.2.1.1
    omega
  have hw := sf_writeVal_usize h alloc (base + 552) v a hlook hv hbound
  have hval : liftAccessExcept (PtrOps.writeVal?
      { alloc := alloc, offset := base + 552, elem := .u64,
        isConst := false, many := false }
      Ty.usize h 0 (.scalar (.int false 64 v))) =
      .ok (shortFloatHeapWrite h alloc (base + 552) v 8) := by
    rw [hw]
    rfl
  unfold storePtrField?
  simp [appendShortFloatProgram, shortFloatReceiverDesc, bufferTy,
    bufferFields, bufferLayout, LayoutTable.lookup, lookupPair?,
    Ty.usize, Ty.byteSize?, Ty.toCoreTy?, hval]

private theorem shortFloat_basePtr_hasTy (alloc base slot : Nat) :
    (shortFloatBasePtr alloc base slot).hasTy bufferBaseFunc.ret = true := by
  unfold Val.hasTy
  have hty : (shortFloatBasePtr alloc base slot).ty? =
      some (.manyPtr false Ty.u8) := by
    by_cases h0 : slot = 0
    · simp [shortFloatBasePtr, shortFloatManyPtrDesc, h0, Val.ty?]
    · simp [shortFloatBasePtr, h0, Val.ty?]
  rw [hty]
  change ((some (.manyPtr false Ty.u8) : Option Ty) ==
    some (.manyPtr false Ty.u8)) = true
  exact ty_beq_self (.manyPtr false Ty.u8)

/-! ## runTask unfolding helpers -/

private theorem sf_expr_boolLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (b : Bool) :
    runTask p o (fuel + 1) (.expr st (.boolLit s b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  rw [runTask.eq_def]

private theorem sf_expr_field
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty)
    (base : Expr) (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st'))
    (hread : readPtrField? p d elemTy name st'.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem sf_expr_cast
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem sf_expr_orelse_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (t : Ty) (e d : Expr)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t none) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      runTask p o fuel (.expr st' d) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem sf_expr_orelse_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (t : Ty) (e d : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt t (some v)) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s t e d)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem sf_expr_tryE_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (e : Expr)
    (t : Ty) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.ok t v) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem sf_expr_tryE_err_value
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (e : Expr)
    (t : Ty) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.ok (.err t code) st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem sf_expr_tryE_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (ty : Ty) (errs : ErrorSet) (e : Expr)
    (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.err code st')) :
    runTask p o (fuel + 1) (.expr st (.tryE s ty errs e)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, h]

private theorem sf_expr_callExtern_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st' with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem sf_expr_callExtern_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (code : Nat)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = some (.error code)) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.err code st') := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem sf_expr_call
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (stF : State)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : runTask p o fuel (.call fid vs st') = .run (.ok v stF)) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.ok v stF) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

private theorem sf_stmt_exprStmt_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (e : Expr) (v : Val)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.normal st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem sf_stmt_exprStmt_err
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (e : Expr) (code : Nat)
    (h : runTask p o fuel (.expr st e) = .ev (.err code st')) :
    runTask p o (fuel + 1) (.stmt st (.exprStmt s e)) =
      .ex (.errored code st') := by
  rw [runTask.eq_def]
  simp [evalThenExit, TaskRes.asEval, h]

private theorem sf_stmt_seq_normal
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem sf_stmt_seq_errored
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt) (e : Nat) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.errored e st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.errored e st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem sf_stmt_block_errored
    (p : Program) (o : ExternOracle) (F : Nat)
    (st : State) (s : Span) (body : Stmt) (e : Nat) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.errored e st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.errored e { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers,
    runTask_defers_nil_succ]

private theorem sf_stmt_decl
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (m : Mutability) (x : LocalId) (ty : Ty)
    (init : Expr) (body : Stmt) (v : Val) (st' : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st'))
    (hbody : runTask p o fuel
      (.stmt { st' with env := ⟨x, v, m⟩ :: st'.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem sf_stmt_assign
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st' : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st'))
    (hassign : Env.assign? st'.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st' with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

private theorem sf_stmt_ifOpt_some
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (scrut : Expr) (x : LocalId)
    (t e : Stmt) (ty : Ty) (payload : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt ty (some payload)) st'))
    (hbranch : runTask p o fuel
      (.stmt { st' with env := ⟨x, payload, .const⟩ :: st'.env } t) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbranch]

private theorem sf_stmt_ifOpt_none
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (scrut : Expr) (x : LocalId)
    (t e : Stmt) (ty : Ty) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt ty none) st'))
    (hbranch : runTask p o fuel (.stmt st' e) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbranch]

private theorem sf_stmt_storeField_ptr
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (x : LocalId) (bty : Ty)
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

private theorem sf_call_returned_errorUnion_ok
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hvok : v.hasTy ok = true)
    (hnotret : v.hasTy (.errorUnion errs ok) = false)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.ok f.ret v)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hnotret, hvok, TaskRes.asExit]

private theorem sf_call_errored_errorUnion
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (errs : ErrorSet) (ok : Ty) (e : Nat) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs ok)
    (hcontains : errs.contains e = true)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.errored e st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.err f.ret e)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, hcontains, TaskRes.asExit]

private theorem sf_list_range_contains {code : Nat}
    (h : code ∈ List.range 12) :
    (List.range 12).contains code = true := by
  rw [List.contains_iff_mem]
  exact h

private theorem sf_paramEnv_eq (alloc base : Nat) (bits : UInt64) :
    Env.ofParams appendShortFloatFunc.params
        [shortFloatReceiver alloc base, .scalar (.f64 bits)] =
      [⟨0, shortFloatReceiver alloc base, .const⟩,
       ⟨1, .scalar (.f64 bits), .const⟩] := by
  simp [appendShortFloatFunc, Env.ofParams]

private theorem sf_lookup0_paramEnv (alloc base : Nat) (bits : UInt64) :
    Env.lookup (Env.ofParams appendShortFloatFunc.params
      [shortFloatReceiver alloc base, .scalar (.f64 bits)]) 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
  rw [sf_paramEnv_eq]
  simp [Env.lookup]

private theorem sf_lookup1_paramEnv (alloc base : Nat) (bits : UInt64) :
    Env.lookup (Env.ofParams appendShortFloatFunc.params
      [shortFloatReceiver alloc base, .scalar (.f64 bits)]) 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
  rw [sf_paramEnv_eq]
  simp [Env.lookup]

private theorem sf_lookup_cons_ne (b : Binding) (bs : Env)
    (x : LocalId) (v : Binding) (hne : b.id ≠ x)
    (h : Env.lookup bs x = some v) :
    Env.lookup (b :: bs) x = some v := by
  simp [Env.lookup, hne, h]

private theorem sf_lookup_cons_self (b : Binding) (bs : Env) :
    Env.lookup (b :: bs) b.id = some b := by
  simp [Env.lookup]

/-! ## Oracle expression evaluation -/

private theorem sf_eval_ensure_ok
    (o : ExternOracle) (st : State) (alloc base : Nat) (bits : UInt64)
    (hE : Heap)
    (hlook0 : Env.lookup st.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩)
    (hcall : o.call 1000
        [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), hE))) :
    runTask appendShortFloatProgram o 95
        (.expr st shortFloatEnsureCall) =
      .ev (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit))
        { st with heap := hE }) := by
  let p := appendShortFloatProgram
  have h32 : Val.ofIntAt? Ty.usize 32 = some (.scalar (.int false 64 32)) :=
    sf_val_ofIntAt_usize 32 (by decide)
  have hself93 : runTask p o 93
      (.expr st (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (shortFloatReceiver alloc base) st) :=
    runTask_expr_local p o 92 st s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0
  have hglob92 : runTask p o 92
      (.expr st (.comptimeConst s100 Ty.usize "max_short_float")) =
      .ev (.ok (.scalar (.int false 64 32)) st) :=
    comptimeConst_eval_global p o 91 st s100 Ty.usize "max_short_float"
      ⟨"max_short_float", Ty.usize, 32⟩ (.scalar (.int false 64 32))
      (by simp [p, appendShortFloatProgram, shortFloatGlobals]) rfl h32
  have hnil92 : runTask p o 92 (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil p o 91 st
  have htail93 : runTask p o 93
      (.args st [.comptimeConst s100 Ty.usize "max_short_float"]) =
      .evArgs (.ok [.scalar (.int false 64 32)] st) :=
    runTask_args_cons p o 92 st
      (.comptimeConst s100 Ty.usize "max_short_float") []
      (.scalar (.int false 64 32)) st [] st hglob92 hnil92
  have hargs94 : runTask p o 94
      (.args st [.local s100 0 (.ptr false bufferTy),
                  .comptimeConst s100 Ty.usize "max_short_float"]) =
      .evArgs (.ok [shortFloatReceiver alloc base,
        .scalar (.int false 64 32)] st) :=
    runTask_args_cons p o 93 st (.local s100 0 (.ptr false bufferTy))
      [.comptimeConst s100 Ty.usize "max_short_float"]
      (shortFloatReceiver alloc base) st
      [.scalar (.int false 64 32)] st hself93 htail93
  have hexpr95 := sf_expr_callExtern_ok p o 94 st st s100 1000
    shortFloatEncodeErrorVoidTy
    [.local s100 0 (.ptr false bufferTy),
     .comptimeConst s100 Ty.usize "max_short_float"]
    [shortFloatReceiver alloc base, .scalar (.int false 64 32)]
    (.ok shortFloatEncodeErrorVoidTy (.scalar .unit)) hE hargs94 hcall
  simpa [p, shortFloatEnsureCall, shortFloatSelfExpr] using hexpr95

private theorem sf_eval_ensure_err
    (o : ExternOracle) (st : State) (alloc base : Nat)
    (hlook0 : Env.lookup st.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩)
    (code : Nat)
    (hcall : o.call 1000
        [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.error code)) :
    runTask appendShortFloatProgram o 95
        (.expr st shortFloatEnsureCall) =
      .ev (.err code st) := by
  let p := appendShortFloatProgram
  have h32 : Val.ofIntAt? Ty.usize 32 = some (.scalar (.int false 64 32)) :=
    sf_val_ofIntAt_usize 32 (by decide)
  have hself93 : runTask p o 93
      (.expr st (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (shortFloatReceiver alloc base) st) :=
    runTask_expr_local p o 92 st s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0
  have hglob92 : runTask p o 92
      (.expr st (.comptimeConst s100 Ty.usize "max_short_float")) =
      .ev (.ok (.scalar (.int false 64 32)) st) :=
    comptimeConst_eval_global p o 91 st s100 Ty.usize "max_short_float"
      ⟨"max_short_float", Ty.usize, 32⟩ (.scalar (.int false 64 32))
      (by simp [p, appendShortFloatProgram, shortFloatGlobals]) rfl h32
  have hnil92 : runTask p o 92 (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil p o 91 st
  have htail93 : runTask p o 93
      (.args st [.comptimeConst s100 Ty.usize "max_short_float"]) =
      .evArgs (.ok [.scalar (.int false 64 32)] st) :=
    runTask_args_cons p o 92 st
      (.comptimeConst s100 Ty.usize "max_short_float") []
      (.scalar (.int false 64 32)) st [] st hglob92 hnil92
  have hargs94 : runTask p o 94
      (.args st [.local s100 0 (.ptr false bufferTy),
                  .comptimeConst s100 Ty.usize "max_short_float"]) =
      .evArgs (.ok [shortFloatReceiver alloc base,
        .scalar (.int false 64 32)] st) :=
    runTask_args_cons p o 93 st (.local s100 0 (.ptr false bufferTy))
      [.comptimeConst s100 Ty.usize "max_short_float"]
      (shortFloatReceiver alloc base) st
      [.scalar (.int false 64 32)] st hself93 htail93
  have hexpr95 := sf_expr_callExtern_err p o 94 st st s100 1000
    shortFloatEncodeErrorVoidTy
    [.local s100 0 (.ptr false bufferTy),
     .comptimeConst s100 Ty.usize "max_short_float"]
    [shortFloatReceiver alloc base, .scalar (.int false 64 32)]
    code hargs94 hcall
  simpa [p, shortFloatEnsureCall, shortFloatSelfExpr] using hexpr95

private theorem sf_eval_ensure_err_value
    (o : ExternOracle) (st : State) (alloc base : Nat) (bits : UInt64)
    (hE : Heap) (code : Nat)
    (hlook0 : Env.lookup st.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩)
    (hcall : o.call 1000
        [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.ok (.err shortFloatEncodeErrorVoidTy code, hE))) :
    runTask appendShortFloatProgram o 95
        (.expr st shortFloatEnsureCall) =
      .ev (.ok (.err shortFloatEncodeErrorVoidTy code) { st with heap := hE }) := by
  let p := appendShortFloatProgram
  have h32 : Val.ofIntAt? Ty.usize 32 = some (.scalar (.int false 64 32)) :=
    sf_val_ofIntAt_usize 32 (by decide)
  have hself93 : runTask p o 93
      (.expr st (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (shortFloatReceiver alloc base) st) :=
    runTask_expr_local p o 92 st s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0
  have hglob92 : runTask p o 92
      (.expr st (.comptimeConst s100 Ty.usize "max_short_float")) =
      .ev (.ok (.scalar (.int false 64 32)) st) :=
    comptimeConst_eval_global p o 91 st s100 Ty.usize "max_short_float"
      ⟨"max_short_float", Ty.usize, 32⟩ (.scalar (.int false 64 32))
      (by simp [p, appendShortFloatProgram, shortFloatGlobals]) rfl h32
  have hnil92 : runTask p o 92 (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil p o 91 st
  have htail93 : runTask p o 93
      (.args st [.comptimeConst s100 Ty.usize "max_short_float"]) =
      .evArgs (.ok [.scalar (.int false 64 32)] st) :=
    runTask_args_cons p o 92 st
      (.comptimeConst s100 Ty.usize "max_short_float") []
      (.scalar (.int false 64 32)) st [] st hglob92 hnil92
  have hargs94 : runTask p o 94
      (.args st [.local s100 0 (.ptr false bufferTy),
                  .comptimeConst s100 Ty.usize "max_short_float"]) =
      .evArgs (.ok [shortFloatReceiver alloc base,
        .scalar (.int false 64 32)] st) :=
    runTask_args_cons p o 93 st (.local s100 0 (.ptr false bufferTy))
      [.comptimeConst s100 Ty.usize "max_short_float"]
      (shortFloatReceiver alloc base) st
      [.scalar (.int false 64 32)] st hself93 htail93
  have hexpr95 := sf_expr_callExtern_ok p o 94 st st s100 1000
    shortFloatEncodeErrorVoidTy
    [.local s100 0 (.ptr false bufferTy),
     .comptimeConst s100 Ty.usize "max_short_float"]
    [shortFloatReceiver alloc base, .scalar (.int false 64 32)]
    (.err shortFloatEncodeErrorVoidTy code) hE hargs94 hcall
  simpa [p, shortFloatEnsureCall, shortFloatSelfExpr] using hexpr95

private theorem sf_ty_bne_self (t : Ty) : (t != t) = false := by
  have h : (t != t) = (!(t == t)) := rfl
  rw [h, ty_beq_self t]
  rfl

private def shortFloatTrueStmt : Stmt :=
  .seq s100
    (.assign s100 2 (.local s100 3 Ty.usize))
    (.seq s100
      (.storeField s100 shortFloatSelfExpr "len"
        (.binop s100 Ty.usize .add shortFloatLenField
          (.local s100 2 Ty.usize)))
      (.ret s100 (.boolLit s100 true)))

private def shortFloatFalseStmt : Stmt :=
  .ret s100 (.boolLit s100 false)

private def shortFloatWriteStmt : Stmt :=
  .decl s100 .var 2 Ty.usize (.intLit s100 Ty.usize 0)
    (.ifOpt s100 shortFloatWriteCall 3 shortFloatTrueStmt shortFloatFalseStmt)

private def shortFloatBodyStmt : Stmt :=
  .seq s100 (.exprStmt s100 shortFloatTryEnsure) shortFloatWriteStmt

private theorem appendShortFloat_bufferBase_eval
    (o : ExternOracle) (F : Nat) (st : State)
    (alloc base slot len : Nat) (a : Alloc)
    (hlook : st.heap.lookup alloc = some a)
    (hcanon : shortFloatAllocCanonical a base slot len) :
    runTask appendShortFloatProgram o (F + 20)
        (.call 0 [shortFloatReceiver alloc base] st) =
      .run (.ok (shortFloatBasePtr alloc base slot) st) := by
  let p := appendShortFloatProgram
  let recv : Val := shortFloatReceiver alloc base
  let selfDesc : PtrDesc := shortFloatReceiverDesc alloc base
  let stEntry : State :=
    { st with env := Env.ofParams bufferBaseFunc.params [recv], defers := [] }
  have hpenv : Env.ofParams bufferBaseFunc.params [recv] =
      [⟨0, recv, .const⟩] := by
    simp [bufferBaseFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, recv, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlookHeap : stEntry.heap.lookup alloc = some a := by
    simpa [stEntry] using hlook
  have hheapField : readPtrField? appendShortFloatProgram selfDesc bufferTy "heap"
      stEntry.heap = .ok (shortFloatHeapField alloc base slot) := by
    simpa [selfDesc] using
      readPtrField_heap_canon alloc base slot stEntry.heap a hlookHeap hcanon.1
  let fieldExpr : Expr :=
    .field s100 (.optional (.manyPtr false Ty.u8))
      (.local s100 0 (.ptr false bufferTy)) "heap"
  let addrExpr : Expr :=
    .addrOf s100 (.ptr false (.array 512 Ty.u8))
      (.field s100 (.array 512 Ty.u8)
        (.local s100 0 (.ptr false bufferTy)) "storage")
  let cast1Expr : Expr :=
    .cast s100 .ptrCast (.manyPtr false Ty.u8) addrExpr
  let defaultExpr : Expr :=
    .cast s100 .ascribe (.manyPtr false Ty.u8) cast1Expr
  let orelseExpr : Expr :=
    .orelseE s100 (.manyPtr false Ty.u8) fieldExpr defaultExpr
  have hfield : runTask p o (F + 16) (.expr stEntry fieldExpr) =
      .ev (.ok (shortFloatHeapField alloc base slot) stEntry) := by
    have hloc15 := runTask_expr_local p o (F + 14) stEntry s100 0
      (.ptr false bufferTy) ⟨0, recv, .const⟩ hlook0
    have hf := sf_expr_field p o (F + 15) stEntry stEntry s100
      (.optional (.manyPtr false Ty.u8))
      (.local s100 0 (.ptr false bufferTy)) "heap"
      selfDesc bufferTy (shortFloatHeapField alloc base slot)
      (by simpa [recv, shortFloatReceiver, selfDesc] using hloc15)
      hheapField
    simpa [fieldExpr] using hf
  have hfinish : ∀ (v : Val),
      (runTask p o (F + 17) (.expr stEntry orelseExpr) =
        .ev (.ok v stEntry)) →
      (v.hasTy bufferBaseFunc.ret = true) →
      runTask p o (F + 20) (.call 0 [shortFloatReceiver alloc base] st) =
        .run (.ok v st) := by
    intro v horelse hty
    have hret := runTask_stmt_ret p o (F + 17) stEntry s100 orelseExpr v stEntry horelse
    have hde : { stEntry with defers := [] } = stEntry := by simp [stEntry]
    have hblock := runTask_stmt_block_returned p o (F + 17) stEntry s100
      bufferBaseFunc.body v stEntry
      (by rw [hde]; exact hret) (by simp [stEntry])
    have hfunc : p.func? 0 = some bufferBaseFunc := by
      simp [p, appendShortFloatProgram, Program.func?, bufferBaseFunc]
    have hcallrun := runTask_call_returned p o (F + 19) 0
      [shortFloatReceiver alloc base] st bufferBaseFunc v stEntry
      hfunc rfl hblock hty
    have hrest : { stEntry with env := st.env, defers := st.defers } = st := by
      cases st
      simp [stEntry]
    rw [hrest] at hcallrun
    exact hcallrun
  by_cases h0 : slot = 0
  · subst h0
    have hfield0 : runTask p o (F + 16) (.expr stEntry fieldExpr) =
        .ev (.ok (.opt (.manyPtr false Ty.u8) none) stEntry) := by
      simpa [shortFloatHeapField] using hfield
    have horelse17 : runTask p o (F + 17) (.expr stEntry orelseExpr) =
        runTask p o (F + 16) (.expr stEntry defaultExpr) :=
      sf_expr_orelse_none p o (F + 16) stEntry stEntry s100
        (.manyPtr false Ty.u8) fieldExpr defaultExpr hfield0
    have hloc13 : runTask p o (F + 13)
        (.expr stEntry (.local s100 0 (.ptr false bufferTy))) =
        .ev (.ok recv stEntry) :=
      runTask_expr_local p o (F + 12) stEntry s100 0 (.ptr false bufferTy)
        ⟨0, recv, .const⟩ hlook0
    have hok : addrOfField? p selfDesc bufferTy "storage" (.array 512 Ty.u8) =
        .ok (.singlePtr selfDesc (.array 512 Ty.u8)) := by
      have hne : ((.array 512 Ty.u8 : Ty) != .array 512 Ty.u8) = false :=
        sf_ty_bne_self (.array 512 Ty.u8)
      simp [addrOfField?, addrOfFieldCore?, p, appendShortFloatProgram,
        selfDesc, shortFloatReceiverDesc, bufferTy, bufferFields, bufferLayout,
        LayoutTable.lookup, lookupPair?, Ty.byteSize?, hne]
    have haddr : runTask p o (F + 14) (.expr stEntry addrExpr) =
        .ev (.ok (.singlePtr selfDesc (.array 512 Ty.u8)) stEntry) := by
      have h := addrOfField_eval_ok p o (F + 13) stEntry stEntry s100 s100
        (.array 512 Ty.u8)
        (.local s100 0 (.ptr false bufferTy)) "storage"
        selfDesc bufferTy
        (.singlePtr selfDesc (.array 512 Ty.u8))
        (by simpa [recv, shortFloatReceiver, selfDesc] using hloc13) rfl hok
      simpa [addrExpr] using h
    let vStorage : Val := .singlePtr selfDesc (.array 512 Ty.u8)
    let vMany : Val := .manyPtr (shortFloatManyPtrDesc alloc base) Ty.u8
    have hcast1_val : evalCast .ptrCast (.manyPtr false Ty.u8) vStorage =
        .ok vMany := by
      simp [evalCast, Ty.toCoreTy?, selfDesc, shortFloatReceiverDesc,
        shortFloatManyPtrDesc, vStorage, vMany]
    have hcast1 : runTask p o (F + 15) (.expr stEntry cast1Expr) =
        .ev (.ok vMany stEntry) := by
      have h := sf_expr_cast p o (F + 14) stEntry s100 .ptrCast
        (.manyPtr false Ty.u8) addrExpr vStorage stEntry vMany haddr hcast1_val
      simpa [cast1Expr] using h
    have hascribe_val : evalCast .ascribe (.manyPtr false Ty.u8) vMany =
        .ok vMany := by
      have hty : vMany.hasTy (.manyPtr false Ty.u8) = true := by
        change ((some (.manyPtr false Ty.u8) : Option Ty) ==
          some (.manyPtr false Ty.u8)) = true
        exact ty_beq_self (.manyPtr false Ty.u8)
      simp [evalCast, hty]
    have hdefault : runTask p o (F + 16) (.expr stEntry defaultExpr) =
        .ev (.ok vMany stEntry) := by
      have h := sf_expr_cast p o (F + 15) stEntry s100 .ascribe
        (.manyPtr false Ty.u8) cast1Expr vMany stEntry vMany hcast1 hascribe_val
      simpa [defaultExpr] using h
    have horelse : runTask p o (F + 17) (.expr stEntry orelseExpr) =
        .ev (.ok (shortFloatBasePtr alloc base 0) stEntry) := by
      rw [horelse17, hdefault]
      simp [shortFloatBasePtr, shortFloatManyPtrDesc, vMany]
    have hty : (shortFloatBasePtr alloc base 0).hasTy bufferBaseFunc.ret = true :=
      shortFloat_basePtr_hasTy alloc base 0
    exact hfinish (shortFloatBasePtr alloc base 0) horelse hty
  · have hfieldSome : runTask p o (F + 16) (.expr stEntry fieldExpr) =
        .ev (.ok (.opt (.manyPtr false Ty.u8)
          (some (shortFloatBasePtr alloc base slot))) stEntry) := by
      simpa [shortFloatHeapField, h0] using hfield
    have horelse : runTask p o (F + 17) (.expr stEntry orelseExpr) =
        .ev (.ok (shortFloatBasePtr alloc base slot) stEntry) := by
      have h := sf_expr_orelse_some p o (F + 16) stEntry stEntry s100
        (.manyPtr false Ty.u8) fieldExpr defaultExpr
        (shortFloatBasePtr alloc base slot) hfieldSome
      simpa [orelseExpr] using h
    have hty := shortFloat_basePtr_hasTy alloc base slot
    exact hfinish (shortFloatBasePtr alloc base slot) horelse hty

private theorem sf_eval_writeCall_ok
    (o : ExternOracle) (stB : State)
    (alloc base slot lenE : Nat) (bits : UInt64)
    (hE hW : Heap) (aE : Alloc)
    (hheap : stB.heap = hE)
    (hlookE : hE.lookup alloc = some aE)
    (hcanonE : shortFloatAllocCanonical aE base slot lenE)
    (hlook0 : Env.lookup stB.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩)
    (hlook1 : Env.lookup stB.env 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩)
    (vW : Val)
    (hwrite : o.call 1001
      [shortFloatAddedBasePtr alloc base slot lenE, .scalar (.f64 bits)] hE =
      some (.ok (vW, hW))) :
    runTask appendShortFloatProgram o 95
      (.expr stB shortFloatWriteCall) =
      .ev (.ok vW { stB with heap := hW }) := by
  let p := appendShortFloatProgram
  let selfExpr : Expr := .local s100 0 (.ptr false bufferTy)
  let baseCallExpr : Expr := .call s100 0 (.manyPtr false Ty.u8) [selfExpr]
  let lenFieldExpr : Expr := .field s100 Ty.usize selfExpr "len"
  let writeArgExpr : Expr := .binop s100 (.manyPtr false Ty.u8) .add
    baseCallExpr lenFieldExpr
  let valueExpr : Expr := .local s100 1 Ty.f64
  have hloc90 : runTask p o 90 (.expr stB selfExpr) =
      .ev (.ok (shortFloatReceiver alloc base) stB) :=
    runTask_expr_local p o 89 stB s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0
  have hnil90 : runTask p o 90 (.args stB []) = .evArgs (.ok [] stB) :=
    runTask_args_nil p o 89 stB
  have hargs91 : runTask p o 91 (.args stB [selfExpr]) =
      .evArgs (.ok [shortFloatReceiver alloc base] stB) :=
    runTask_args_cons p o 90 stB selfExpr []
      (shortFloatReceiver alloc base) stB [] stB hloc90 hnil90
  have hlookE_stB : stB.heap.lookup alloc = some aE := by
    rw [hheap]; exact hlookE
  have hbase91 : runTask p o 91
      (.call 0 [shortFloatReceiver alloc base] stB) =
      .run (.ok (shortFloatBasePtr alloc base slot) stB) :=
    appendShortFloat_bufferBase_eval o 71 stB alloc base slot lenE aE
      hlookE_stB hcanonE
  have hcallExpr92 : runTask p o 92 (.expr stB baseCallExpr) =
      .ev (.ok (shortFloatBasePtr alloc base slot) stB) := by
    have h := sf_expr_call p o 91 stB stB s100 0 (.manyPtr false Ty.u8)
      [selfExpr] [shortFloatReceiver alloc base]
      (shortFloatBasePtr alloc base slot) stB hargs91 hbase91
    simpa [baseCallExpr] using h
  have hloc91 : runTask p o 91 (.expr stB selfExpr) =
      .ev (.ok (shortFloatReceiver alloc base) stB) :=
    runTask_expr_local p o 90 stB s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0
  have hreadLen : readPtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "len" stB.heap =
      .ok (.scalar (.int false 64 lenE)) := by
    rw [hheap]
    exact readPtrField_len_canon alloc base lenE hE aE hlookE hcanonE.2.1
  have hlen92 : runTask p o 92 (.expr stB lenFieldExpr) =
      .ev (.ok (.scalar (.int false 64 lenE)) stB) := by
    have h := sf_expr_field p o 91 stB stB s100 Ty.usize
      selfExpr "len" (shortFloatReceiverDesc alloc base) bufferTy
      (.scalar (.int false 64 lenE))
      (by simpa [selfExpr, shortFloatReceiver] using hloc91)
      (by simpa [selfExpr, shortFloatReceiverDesc] using hreadLen)
    simpa [lenFieldExpr] using h
  have haddEval : evalBin .add (shortFloatBasePtr alloc base slot)
      (.scalar (.int false 64 lenE)) =
      .ok (shortFloatAddedBasePtr alloc base slot lenE) :=
    sf_evalBin_add_basePtr alloc base slot lenE hcanonE.2.2
  have hbinop93 : runTask p o 93 (.expr stB writeArgExpr) =
      .ev (.ok (shortFloatAddedBasePtr alloc base slot lenE) stB) := by
    have h := runTask_expr_binop p o 92 stB s100 (.manyPtr false Ty.u8) .add
      baseCallExpr lenFieldExpr (shortFloatBasePtr alloc base slot)
      (.scalar (.int false 64 lenE))
      (shortFloatAddedBasePtr alloc base slot lenE)
      hcallExpr92 hlen92 haddEval
    simpa [writeArgExpr] using h
  have hloc1_92 : runTask p o 92 (.expr stB valueExpr) =
      .ev (.ok (.scalar (.f64 bits)) stB) := by
    have h := runTask_expr_local p o 91 stB s100 1 Ty.f64
      ⟨1, .scalar (.f64 bits), .const⟩ hlook1
    simpa [valueExpr] using h
  have hnil92 : runTask p o 92 (.args stB []) = .evArgs (.ok [] stB) :=
    runTask_args_nil p o 91 stB
  have hargs1_93 : runTask p o 93 (.args stB [valueExpr]) =
      .evArgs (.ok [.scalar (.f64 bits)] stB) :=
    runTask_args_cons p o 92 stB valueExpr [] (.scalar (.f64 bits)) stB [] stB
      hloc1_92 hnil92
  have hargs94 : runTask p o 94 (.args stB [writeArgExpr, valueExpr]) =
      .evArgs (.ok [shortFloatAddedBasePtr alloc base slot lenE,
        .scalar (.f64 bits)] stB) :=
    runTask_args_cons p o 93 stB writeArgExpr [valueExpr]
      (shortFloatAddedBasePtr alloc base slot lenE) stB
      [.scalar (.f64 bits)] stB hbinop93 hargs1_93
  have hwrite' : o.call 1001
      [shortFloatAddedBasePtr alloc base slot lenE, .scalar (.f64 bits)] stB.heap =
      some (.ok (vW, hW)) := by
    rw [hheap]; exact hwrite
  have hexpr95 := sf_expr_callExtern_ok p o 94 stB stB s100 1001
    (.optional Ty.usize) [writeArgExpr, valueExpr]
    [shortFloatAddedBasePtr alloc base slot lenE, .scalar (.f64 bits)]
    vW hW hargs94 hwrite'
  simpa [p, shortFloatWriteCall, shortFloatBaseCall, shortFloatLenField,
    shortFloatSelfExpr, shortFloatValueExpr, writeArgExpr, valueExpr,
    baseCallExpr, lenFieldExpr, selfExpr] using hexpr95

private theorem sf_ensure_success_A
    (o : ExternOracle) (stEntry : State)
    (alloc base : Nat) (bits : UInt64) (hE : Heap)
    (hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩)
    (hensure : o.call 1000
        [shortFloatReceiver alloc base, .scalar (.int false 64 32)] stEntry.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), hE))) :
    runTask appendShortFloatProgram o 97
      (.stmt stEntry (.exprStmt s100 shortFloatTryEnsure)) =
    .ex (.normal { stEntry with heap := hE }) := by
  let p := appendShortFloatProgram
  have hens := sf_eval_ensure_ok o stEntry alloc base bits hE hlook0 hensure
  have htry := sf_expr_tryE_ok p o 95 stEntry
    { stEntry with heap := hE } s100 .unit (List.range 12)
    shortFloatEnsureCall shortFloatEncodeErrorVoidTy (.scalar .unit) hens
  exact sf_stmt_exprStmt_ok p o 96 stEntry
    { stEntry with heap := hE } s100 shortFloatTryEnsure
    (.scalar .unit) htry

private theorem sf_finish_error
    (o : ExternOracle) (st stX : State) (alloc base : Nat)
    (bits : UInt64) (code : Nat) (hcode : code ∈ List.range 12)
    (hXdef : stX.defers = [])
    (hXnext : stX.nextAlloc = st.nextAlloc)
    (htry : runTask appendShortFloatProgram o 96
      (.expr { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
        shortFloatTryEnsure) = .ev (.err code stX)) :
    runTask appendShortFloatProgram o 100
      (.call 1 [shortFloatReceiver alloc base, .scalar (.f64 bits)] st) =
    .run (.ok (.err shortFloatEncodeErrorBoolTy code)
      { st with heap := stX.heap }) := by
  let p := appendShortFloatProgram
  let stEntry : State :=
    { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
  have htry' : runTask p o 96 (.expr stEntry shortFloatTryEnsure) =
      .ev (.err code stX) := by
    simpa [p, stEntry] using htry
  have hA : runTask p o 97
      (.stmt stEntry (.exprStmt s100 shortFloatTryEnsure)) =
      .ex (.errored code stX) :=
    sf_stmt_exprStmt_err p o 96 stEntry stX s100 shortFloatTryEnsure code htry'
  have hBodyEq : appendShortFloatFunc.body =
      .seq s100 (.exprStmt s100 shortFloatTryEnsure) shortFloatWriteStmt := by
    simp [appendShortFloatFunc, shortFloatWriteStmt, shortFloatTrueStmt,
      shortFloatFalseStmt]
  have hBody98 : runTask p o 98
      (.stmt { stEntry with defers := [] } appendShortFloatFunc.body) =
      .ex (.errored code stX) := by
    have hde : ({ stEntry with defers := [] } : State) = stEntry := by
      simp [stEntry]
    have h := sf_stmt_seq_errored p o 97 stEntry s100
      (.exprStmt s100 shortFloatTryEnsure) shortFloatWriteStmt
      code stX hA
    rw [hde, hBodyEq]
    exact h
  have hBlock99 : runTask p o 99
      (.stmt stEntry (Stmt.block appendShortFloatFunc.span appendShortFloatFunc.body)) =
      .ex (.errored code stX) := by
    have h := sf_stmt_block_errored p o 97 stEntry appendShortFloatFunc.span
      appendShortFloatFunc.body code stX hBody98 hXdef
    have hdef : ({ stX with defers := stEntry.defers } : State) = stX := by
      rw [show stEntry.defers = [] from rfl]
      cases stX with
      | mk env heap defers next =>
          simp only at hXdef
          rw [← hXdef]
    rw [hdef] at h
    exact h
  have hfunc : p.func? 1 = some appendShortFloatFunc := by
    simp [p, appendShortFloatProgram, Program.func?, bufferBaseFunc,
      appendShortFloatFunc]
  have hret : appendShortFloatFunc.ret = .errorUnion (List.range 12) .bool := rfl
  have hcontains : (List.range 12).contains code = true :=
    sf_list_range_contains hcode
  have hcall := sf_call_errored_errorUnion p o 99 1
    [shortFloatReceiver alloc base, .scalar (.f64 bits)] st
    appendShortFloatFunc (List.range 12) .bool code stX hfunc rfl hret hcontains
    (by simpa [stEntry] using hBlock99)
  have hfinal : ({ stX with env := st.env, defers := st.defers } : State) =
      { st with heap := stX.heap } := by
    cases st
    cases stX
    simp_all
  rw [hfinal] at hcall
  simpa [appendShortFloatFunc, shortFloatEncodeErrorBoolTy] using hcall

private theorem sf_finish_returned_bool
    (o : ExternOracle) (st stFinal : State) (alloc base : Nat)
    (bits : UInt64) (b : Bool)
    (hDef : stFinal.defers = [])
    (hNext : stFinal.nextAlloc = st.nextAlloc)
    (hBody : runTask appendShortFloatProgram o 98
      (.stmt { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
        shortFloatBodyStmt) = .ex (.returned (.scalar (.bool b)) stFinal)) :
    runTask appendShortFloatProgram o 100
      (.call 1 [shortFloatReceiver alloc base, .scalar (.f64 bits)] st) =
    .run (.ok (.ok shortFloatEncodeErrorBoolTy (.scalar (.bool b)))
      { st with heap := stFinal.heap }) := by
  let p := appendShortFloatProgram
  let stEntry : State :=
    { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
  have hBodyEq : appendShortFloatFunc.body = shortFloatBodyStmt := by
    simp [appendShortFloatFunc, shortFloatBodyStmt, shortFloatWriteStmt,
      shortFloatTrueStmt, shortFloatFalseStmt]
  have hBody' : runTask p o 98
      (.stmt { stEntry with defers := [] } appendShortFloatFunc.body) =
      .ex (.returned (.scalar (.bool b)) stFinal) := by
    have hde : ({ stEntry with defers := [] } : State) = stEntry := by
      simp [stEntry]
    have hBodySt : runTask p o 98 (.stmt stEntry shortFloatBodyStmt) =
        .ex (.returned (.scalar (.bool b)) stFinal) := by
      simpa [p, stEntry] using hBody
    rw [hde, hBodyEq]
    exact hBodySt
  have hBlock := runTask_stmt_block_returned p o 97 stEntry s100
    appendShortFloatFunc.body (.scalar (.bool b)) stFinal hBody' hDef
  have hBlock99 : runTask p o 99
      (.stmt stEntry (Stmt.block appendShortFloatFunc.span appendShortFloatFunc.body)) =
      .ex (.returned (.scalar (.bool b)) stFinal) := by
    have hdef : ({ stFinal with defers := stEntry.defers } : State) = stFinal := by
      rw [show stEntry.defers = [] from rfl]
      cases stFinal with
      | mk env heap defers next =>
          simp only at hDef
          rw [← hDef]
    rw [hdef] at hBlock
    exact hBlock
  have hfunc : p.func? 1 = some appendShortFloatFunc := by
    simp [p, appendShortFloatProgram, Program.func?, bufferBaseFunc,
      appendShortFloatFunc]
  have hvok : (Val.scalar (.bool b)).hasTy Ty.bool = true := by
    unfold Val.hasTy Val.ty?
    change ((some Ty.bool : Option Ty) == some Ty.bool) = true
    exact ty_beq_self Ty.bool
  have hnotret : (Val.scalar (.bool b)).hasTy
      (.errorUnion (List.range 12) .bool) = false := by
    change tyEqD Ty.bool (.errorUnion (List.range 12) Ty.bool) = false
    decide
  have hret : appendShortFloatFunc.ret =
      .errorUnion (List.range 12) .bool := rfl
  have hcall := sf_call_returned_errorUnion_ok p o 99 1
    [shortFloatReceiver alloc base, .scalar (.f64 bits)] st
    appendShortFloatFunc (List.range 12) Ty.bool (.scalar (.bool b)) stFinal
    hfunc rfl hret hvok hnotret (by simpa [stEntry] using hBlock99)
  have hfinal : ({ stFinal with env := st.env, defers := st.defers } : State) =
      { st with heap := stFinal.heap } := by
    cases st
    cases stFinal
    simp_all
  rw [hfinal] at hcall
  simpa [appendShortFloatFunc, shortFloatEncodeErrorBoolTy] using hcall

theorem appendShortFloat_program_wf : appendShortFloatProgram.wf = true := by
  decide

theorem appendShortFloat_ensure_error
    (o : ExternOracle) (st : State)
    (alloc base : Nat) (bits : UInt64) (code : Nat)
    (hcode : code ∈ List.range 12)
    (hensure : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.error code)) :
    call appendShortFloatProgram o 100 1
      [shortFloatReceiver alloc base, .scalar (.f64 bits)] st =
    .ok (.err shortFloatEncodeErrorBoolTy code) st := by
  let p := appendShortFloatProgram
  let paramEnv : Env :=
    [⟨0, shortFloatReceiver alloc base, .const⟩,
     ⟨1, .scalar (.f64 bits), .const⟩]
  let stEntry : State :=
    { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
  have hEntryEnv : stEntry.env = paramEnv := by
    simp [stEntry, paramEnv, sf_paramEnv_eq]
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hEntryEnv]
    simp [paramEnv, Env.lookup]
  have hensure' : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] stEntry.heap =
      some (.error code) := by
    simpa [stEntry] using hensure
  have herr95 := sf_eval_ensure_err o stEntry alloc base hlook0 code hensure'
  have htry : runTask p o 96 (.expr stEntry shortFloatTryEnsure) =
      .ev (.err code stEntry) := by
    have h := sf_expr_tryE_err p o 95 stEntry stEntry s100 .unit
      (List.range 12) shortFloatEnsureCall code herr95
    simpa [shortFloatTryEnsure] using h
  have htry' : runTask appendShortFloatProgram o 96
      (.expr { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
        shortFloatTryEnsure) = .ev (.err code stEntry) := by
    simpa [p, stEntry] using htry
  have hXdef : stEntry.defers = [] := rfl
  have hXnext : stEntry.nextAlloc = st.nextAlloc := by simp [stEntry]
  have hcall := sf_finish_error o st stEntry alloc base bits code hcode
    hXdef hXnext htry'
  have hfinal : ({ st with heap := stEntry.heap } : State) = st := by
    cases st
    rfl
  rw [hfinal] at hcall
  simp only [call]
  rw [hcall]
  simp [TaskRes.asRun, p]

theorem appendShortFloat_ensure_error_value
    (o : ExternOracle) (st : State)
    (alloc base : Nat) (bits : UInt64) (code : Nat) (hE : Heap)
    (hcode : code ∈ List.range 12)
    (hensure : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.ok (.err shortFloatEncodeErrorVoidTy code, hE))) :
    call appendShortFloatProgram o 100 1
      [shortFloatReceiver alloc base, .scalar (.f64 bits)] st =
    .ok (.err shortFloatEncodeErrorBoolTy code) { st with heap := hE } := by
  let p := appendShortFloatProgram
  let paramEnv : Env :=
    [⟨0, shortFloatReceiver alloc base, .const⟩,
     ⟨1, .scalar (.f64 bits), .const⟩]
  let stEntry : State :=
    { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
  have hEntryEnv : stEntry.env = paramEnv := by
    simp [stEntry, paramEnv, sf_paramEnv_eq]
  have hlook0 : Env.lookup stEntry.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hEntryEnv]
    simp [paramEnv, Env.lookup]
  have hensure' : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] stEntry.heap =
      some (.ok (.err shortFloatEncodeErrorVoidTy code, hE)) := by
    simpa [stEntry] using hensure
  have herr95 := sf_eval_ensure_err_value o stEntry alloc base bits hE code
    hlook0 hensure'
  let stX : State := { stEntry with heap := hE }
  have htry : runTask p o 96 (.expr stEntry shortFloatTryEnsure) =
      .ev (.err code stX) := by
    have h := sf_expr_tryE_err_value p o 95 stEntry stX s100 .unit
      (List.range 12) shortFloatEnsureCall shortFloatEncodeErrorVoidTy code
      (by simpa [stX] using herr95)
    simpa [shortFloatTryEnsure] using h
  have htry' : runTask appendShortFloatProgram o 96
      (.expr { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
        shortFloatTryEnsure) = .ev (.err code stX) := by
    simpa [p, stEntry] using htry
  have hXdef : stX.defers = [] := by simp [stX, stEntry]
  have hXnext : stX.nextAlloc = st.nextAlloc := by simp [stX, stEntry]
  have hcall := sf_finish_error o st stX alloc base bits code hcode
    hXdef hXnext htry'
  have hheapX : stX.heap = hE := rfl
  rw [hheapX] at hcall
  simp only [call]
  rw [hcall]
  simp [TaskRes.asRun, p]

theorem appendShortFloat_success_false
    (o : ExternOracle) (st : State)
    (alloc base slot lenE : Nat) (bits : UInt64)
    (hE hW : Heap) (aE : Alloc)
    (hlookE : hE.lookup alloc = some aE)
    (hcanonE : shortFloatAllocCanonical aE base slot lenE)
    (hensure : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), hE)))
    (hwrite : o.call 1001
      [shortFloatAddedBasePtr alloc base slot lenE, .scalar (.f64 bits)] hE =
      some (.ok (.opt Ty.usize none, hW))) :
    call appendShortFloatProgram o 100 1
      [shortFloatReceiver alloc base, .scalar (.f64 bits)] st =
    .ok (.ok shortFloatEncodeErrorBoolTy (.scalar (.bool false)))
      { st with heap := hW } := by
  let p := appendShortFloatProgram
  let paramEnv : Env :=
    [⟨0, shortFloatReceiver alloc base, .const⟩,
     ⟨1, .scalar (.f64 bits), .const⟩]
  let stEntry : State :=
    { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
  have hEntryEnv : stEntry.env = paramEnv := by
    simp [stEntry, paramEnv, sf_paramEnv_eq]
  have hlook0Entry : Env.lookup stEntry.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hEntryEnv]
    simp [paramEnv, Env.lookup]
  have hlook1Entry : Env.lookup stEntry.env 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    rw [hEntryEnv]
    simp [paramEnv, Env.lookup]
  have hensure' : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] stEntry.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), hE)) := by
    simpa [stEntry] using hensure
  have hA := sf_ensure_success_A o stEntry alloc base bits hE hlook0Entry hensure'
  let stE : State := { stEntry with heap := hE }
  have hA' : runTask p o 97
      (.stmt stEntry (.exprStmt s100 shortFloatTryEnsure)) =
      .ex (.normal stE) := by
    simpa [p, stE] using hA
  have hlook0E : Env.lookup stE.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    simpa [stE] using hlook0Entry
  have hlook1E : Env.lookup stE.env 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    simpa [stE] using hlook1Entry
  let v0 : Val := .scalar (.int false 64 0)
  let stB : State := { stE with env := ⟨2, v0, .var⟩ :: stE.env }
  have hBEnv : stB.env = ⟨2, v0, .var⟩ :: paramEnv := by
    simp [stB, stE, hEntryEnv]
  have hlook0Param : Env.lookup paramEnv 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    simp [paramEnv, Env.lookup]
  have hlook1Param : Env.lookup paramEnv 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    simp [paramEnv, Env.lookup]
  have hlook0B : Env.lookup stB.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hBEnv]
    exact sf_lookup_cons_ne ⟨2, v0, .var⟩ paramEnv 0 _ (by decide) hlook0Param
  have hlook1B : Env.lookup stB.env 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    rw [hBEnv]
    exact sf_lookup_cons_ne ⟨2, v0, .var⟩ paramEnv 1 _ (by decide) hlook1Param
  have hBHeap : stB.heap = hE := by simp [stB, stE]
  have hScrut := sf_eval_writeCall_ok o stB alloc base slot lenE bits
    hE hW aE hBHeap hlookE hcanonE hlook0B hlook1B (.opt Ty.usize none) hwrite
  let stW : State := { stB with heap := hW }
  have hScrut' : runTask p o 95 (.expr stB shortFloatWriteCall) =
      .ev (.ok (.opt Ty.usize none) stW) := by
    simpa [p, stW] using hScrut
  have hFalse95 : runTask p o 95 (.stmt stW shortFloatFalseStmt) =
      .ex (.returned (.scalar (.bool false)) stW) := by
    have hb94 : runTask p o 94 (.expr stW (.boolLit s100 false)) =
        .ev (.ok (.scalar (.bool false)) stW) :=
      sf_expr_boolLit p o 93 stW s100 false
    have hret := runTask_stmt_ret p o 94 stW s100 (.boolLit s100 false)
      (.scalar (.bool false)) stW hb94
    simpa [shortFloatFalseStmt] using hret
  have hIf96 : runTask p o 96
      (.stmt stB (.ifOpt s100 shortFloatWriteCall 3 shortFloatTrueStmt shortFloatFalseStmt)) =
      .ex (.returned (.scalar (.bool false)) stW) := by
    have h := sf_stmt_ifOpt_none p o 95 stB stW s100 shortFloatWriteCall 3
      shortFloatTrueStmt shortFloatFalseStmt Ty.usize _ hScrut' hFalse95
    exact h
  have hInit96 : runTask p o 96 (.expr stE (.intLit s100 Ty.usize 0)) =
      .ev (.ok v0 stE) := by
    apply runTask_expr_intLit p o 95 stE s100 Ty.usize 0 v0
    exact sf_val_ofIntAt_usize 0 (by decide)
  have hDecl : runTask p o 97 (.stmt stE shortFloatWriteStmt) =
      .ex (.returned (.scalar (.bool false)) stW) := by
    have hIfB : runTask p o 96
        (.stmt stB (.ifOpt s100 shortFloatWriteCall 3 shortFloatTrueStmt shortFloatFalseStmt)) =
        .ex (.returned (.scalar (.bool false)) stW) := hIf96
    have hRaw := sf_stmt_decl p o 96 stE s100 .var 2 Ty.usize
      (.intLit s100 Ty.usize 0)
      (.ifOpt s100 shortFloatWriteCall 3 shortFloatTrueStmt shortFloatFalseStmt)
      v0 stE _ hInit96 (by simpa [stB] using hIfB)
    simpa [shortFloatWriteStmt] using hRaw
  have hBody98 : runTask p o 98 (.stmt stEntry shortFloatBodyStmt) =
      .ex (.returned (.scalar (.bool false)) stW) := by
    have h := sf_stmt_seq_normal p o 97 stEntry s100
      (.exprStmt s100 shortFloatTryEnsure) shortFloatWriteStmt
      stE _ hA' hDecl
    simpa [shortFloatBodyStmt] using h
  have hBody98' : runTask p o 98
      (.stmt { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
        shortFloatBodyStmt) =
      .ex (.returned (.scalar (.bool false)) stW) := by
    simpa [p, stEntry] using hBody98
  have hDef : stW.defers = [] := by simp [stW, stB, stE, stEntry]
  have hNext : stW.nextAlloc = st.nextAlloc := by simp [stW, stB, stE, stEntry]
  have hcall := sf_finish_returned_bool o st stW alloc base bits false hDef hNext hBody98'
  simp only [call]
  rw [hcall]
  simp [TaskRes.asRun, stW]

theorem appendShortFloat_success_true
    (o : ExternOracle) (st : State)
    (alloc base slot lenE lenW n : Nat) (bits : UInt64)
    (hE hW : Heap) (aE aW : Alloc)
    (hlookE : hE.lookup alloc = some aE)
    (hcanonE : shortFloatAllocCanonical aE base slot lenE)
    (hlookW : hW.lookup alloc = some aW)
    (hcanonW : shortFloatAllocCanonical aW base slot lenW)
    (hboundLen : lenW + n < 2 ^ 64)
    (hensure : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] st.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), hE)))
    (hwrite : o.call 1001
      [shortFloatAddedBasePtr alloc base slot lenE, .scalar (.f64 bits)] hE =
      some (.ok (.opt Ty.usize (some (.scalar (.int false 64 n))), hW))) :
    call appendShortFloatProgram o 100 1
      [shortFloatReceiver alloc base, .scalar (.f64 bits)] st =
    .ok (.ok shortFloatEncodeErrorBoolTy (.scalar (.bool true)))
      { st with heap := shortFloatHeapWrite hW alloc (base + 552) (lenW + n) 8 } ∧
    readPtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "len"
      (shortFloatHeapWrite hW alloc (base + 552) (lenW + n) 8) =
      .ok (.scalar (.int false 64 (lenW + n))) := by
  let p := appendShortFloatProgram
  let paramEnv : Env :=
    [⟨0, shortFloatReceiver alloc base, .const⟩,
     ⟨1, .scalar (.f64 bits), .const⟩]
  let stEntry : State :=
    { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
  have hEntryEnv : stEntry.env = paramEnv := by
    simp [stEntry, paramEnv, sf_paramEnv_eq]
  have hlook0Entry : Env.lookup stEntry.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hEntryEnv]
    simp [paramEnv, Env.lookup]
  have hlook1Entry : Env.lookup stEntry.env 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    rw [hEntryEnv]
    simp [paramEnv, Env.lookup]
  have hensure' : o.call 1000
      [shortFloatReceiver alloc base, .scalar (.int false 64 32)] stEntry.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), hE)) := by
    simpa [stEntry] using hensure
  have hA := sf_ensure_success_A o stEntry alloc base bits hE hlook0Entry hensure'
  let stE : State := { stEntry with heap := hE }
  have hA' : runTask p o 97
      (.stmt stEntry (.exprStmt s100 shortFloatTryEnsure)) =
      .ex (.normal stE) := by
    simpa [p, stE] using hA
  let v0 : Val := .scalar (.int false 64 0)
  let payload : Val := .scalar (.int false 64 n)
  let stB : State := { stE with env := ⟨2, v0, .var⟩ :: stE.env }
  have hBEnv : stB.env = ⟨2, v0, .var⟩ :: paramEnv := by
    simp [stB, stE, hEntryEnv]
  have hlook0Param : Env.lookup paramEnv 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    simp [paramEnv, Env.lookup]
  have hlook1Param : Env.lookup paramEnv 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    simp [paramEnv, Env.lookup]
  have hlook0B : Env.lookup stB.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hBEnv]
    exact sf_lookup_cons_ne ⟨2, v0, .var⟩ paramEnv 0 _ (by decide) hlook0Param
  have hlook1B : Env.lookup stB.env 1 =
      some ⟨1, .scalar (.f64 bits), .const⟩ := by
    rw [hBEnv]
    exact sf_lookup_cons_ne ⟨2, v0, .var⟩ paramEnv 1 _ (by decide) hlook1Param
  have hBHeap : stB.heap = hE := by simp [stB, stE]
  have hScrut := sf_eval_writeCall_ok o stB alloc base slot lenE bits
    hE hW aE hBHeap hlookE hcanonE hlook0B hlook1B
    (.opt Ty.usize (some (.scalar (.int false 64 n)))) hwrite
  let stW : State := { stB with heap := hW }
  have hScrut' : runTask p o 95 (.expr stB shortFloatWriteCall) =
      .ev (.ok (.opt Ty.usize (some payload)) stW) := by
    simpa [p, stW, payload] using hScrut
  let stT : State := { stW with env := ⟨3, payload, .const⟩ :: stW.env }
  let envT : Env :=
    ⟨3, payload, .const⟩ :: ⟨2, v0, .var⟩ :: paramEnv
  have hTEnv : stT.env = envT := by
    simp [stT, stW, stB, stE, envT, hEntryEnv]
  have hlook3T : Env.lookup stT.env 3 =
      some ⟨3, payload, .const⟩ := by
    rw [hTEnv]
    simp [envT, Env.lookup]
  have hLocal3 : runTask p o 93 (.expr stT (.local s100 3 Ty.usize)) =
      .ev (.ok payload stT) :=
    runTask_expr_local p o 92 stT s100 3 Ty.usize
      ⟨3, payload, .const⟩ hlook3T
  let envA : Env :=
    ⟨3, payload, .const⟩ :: ⟨2, payload, .var⟩ :: paramEnv
  have hAssignEnv : Env.assign? stT.env 2 payload = .ok envA := by
    rw [hTEnv]
    simp [envT, envA, Env.assign?]
  have hAssignRun : runTask p o 94
      (.stmt stT (.assign s100 2 (.local s100 3 Ty.usize))) =
      .ex (.normal { stT with env := envA }) :=
    sf_stmt_assign p o 93 stT s100 2 (.local s100 3 Ty.usize)
      payload stT envA hLocal3 hAssignEnv
  let stA : State := { stT with env := envA }
  have hAEnv : stA.env = envA := rfl
  have hlook0A : Env.lookup stA.env 0 =
      some ⟨0, shortFloatReceiver alloc base, .const⟩ := by
    rw [hAEnv]
    exact sf_lookup_cons_ne ⟨3, payload, .const⟩
      (⟨2, payload, .var⟩ :: paramEnv) 0 _
      (by simp)
      (sf_lookup_cons_ne ⟨2, payload, .var⟩ paramEnv 0 _
        (by simp) hlook0Param)
  have hlook2A : Env.lookup stA.env 2 =
      some ⟨2, payload, .var⟩ := by
    rw [hAEnv]
    exact sf_lookup_cons_ne ⟨3, payload, .const⟩
      (⟨2, payload, .var⟩ :: paramEnv) 2 _
      (by simp) (sf_lookup_cons_self ⟨2, payload, .var⟩ paramEnv)
  have hAHeap : stA.heap = hW := by simp [stA, stT, stW]
  let hFinal : Heap := shortFloatHeapWrite hW alloc (base + 552) (lenW + n) 8
  let sumVal : Val := .scalar (.int false 64 (lenW + n))
  have hlocBase92 : runTask p o 92
      (.expr stA (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (shortFloatReceiver alloc base) stA) :=
    runTask_expr_local p o 91 stA s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0A
  have hloc90 : runTask p o 90
      (.expr stA (.local s100 0 (.ptr false bufferTy))) =
      .ev (.ok (shortFloatReceiver alloc base) stA) :=
    runTask_expr_local p o 89 stA s100 0 (.ptr false bufferTy)
      ⟨0, shortFloatReceiver alloc base, .const⟩ hlook0A
  have hreadLenW : readPtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "len" stA.heap =
      .ok (.scalar (.int false 64 lenW)) := by
    rw [hAHeap]
    exact readPtrField_len_canon alloc base lenW hW aW hlookW hcanonW.2.1
  have hlenField91 : runTask p o 91 (.expr stA shortFloatLenField) =
      .ev (.ok (.scalar (.int false 64 lenW)) stA) := by
    have h := sf_expr_field p o 90 stA stA s100 Ty.usize
      (.local s100 0 (.ptr false bufferTy)) "len"
      (shortFloatReceiverDesc alloc base) bufferTy
      (.scalar (.int false 64 lenW))
      (by simpa [shortFloatReceiver] using hloc90) hreadLenW
    simpa [shortFloatLenField, shortFloatSelfExpr] using h
  have hLocal2 : runTask p o 91 (.expr stA (.local s100 2 Ty.usize)) =
      .ev (.ok payload stA) :=
    runTask_expr_local p o 90 stA s100 2 Ty.usize
      ⟨2, payload, .var⟩ hlook2A
  have haddEval : evalBin .add (.scalar (.int false 64 lenW)) payload =
      .ok sumVal := by
    simpa [payload, sumVal] using sf_evalBin_add_usize lenW n hboundLen
  have hRhs92 : runTask p o 92
      (.expr stA (.binop s100 Ty.usize .add shortFloatLenField
        (.local s100 2 Ty.usize))) =
      .ev (.ok sumVal stA) :=
    runTask_expr_binop p o 91 stA s100 Ty.usize .add
      shortFloatLenField (.local s100 2 Ty.usize)
      (.scalar (.int false 64 lenW)) payload sumVal
      hlenField91 hLocal2 haddEval
  have hstore : storePtrField? appendShortFloatProgram
      (shortFloatReceiverDesc alloc base) bufferTy "len" sumVal stA.heap =
      .ok hFinal := by
    rw [hAHeap]
    simpa [sumVal, hFinal] using
      storePtrField_len alloc base slot lenW (lenW + n) hW aW hlookW hcanonW hboundLen
  have hStore93 : runTask p o 93
      (.stmt stA (.storeField s100 (.local s100 0 (.ptr false bufferTy)) "len"
        (.binop s100 Ty.usize .add shortFloatLenField (.local s100 2 Ty.usize)))) =
      .ex (.normal { stA with heap := hFinal }) :=
    sf_stmt_storeField_ptr p o 92 stA s100 0 (.ptr false bufferTy) "len"
      (.binop s100 Ty.usize .add shortFloatLenField (.local s100 2 Ty.usize))
      (shortFloatReceiverDesc alloc base) bufferTy sumVal stA stA
      ⟨0, shortFloatReceiver alloc base, .const⟩ hFinal
      (by simpa [shortFloatReceiver] using hlocBase92)
      hRhs92 hlook0A hstore
  let stFinalStore : State := { stA with heap := hFinal }
  have hBool92 : runTask p o 92
      (.expr stFinalStore (.boolLit s100 true)) =
      .ev (.ok (.scalar (.bool true)) stFinalStore) :=
    sf_expr_boolLit p o 91 stFinalStore s100 true
  have hRet93 : runTask p o 93
      (.stmt stFinalStore (.ret s100 (.boolLit s100 true))) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) :=
    runTask_stmt_ret p o 92 stFinalStore s100 (.boolLit s100 true)
      (.scalar (.bool true)) stFinalStore hBool92
  have hSeq2_94 : runTask p o 94
      (.stmt stA (.seq s100
        (.storeField s100 (.local s100 0 (.ptr false bufferTy)) "len"
          (.binop s100 Ty.usize .add shortFloatLenField (.local s100 2 Ty.usize)))
        (.ret s100 (.boolLit s100 true)))) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) :=
    sf_stmt_seq_normal p o 93 stA s100
      (.storeField s100 (.local s100 0 (.ptr false bufferTy)) "len"
        (.binop s100 Ty.usize .add shortFloatLenField (.local s100 2 Ty.usize)))
      (.ret s100 (.boolLit s100 true)) stFinalStore _ hStore93 hRet93
  have hTrue95 : runTask p o 95 (.stmt stT shortFloatTrueStmt) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) := by
    have h := sf_stmt_seq_normal p o 94 stT s100
      (.assign s100 2 (.local s100 3 Ty.usize))
      (.seq s100
        (.storeField s100 (.local s100 0 (.ptr false bufferTy)) "len"
          (.binop s100 Ty.usize .add shortFloatLenField (.local s100 2 Ty.usize)))
        (.ret s100 (.boolLit s100 true)))
      stA _ hAssignRun hSeq2_94
    simpa [shortFloatTrueStmt, shortFloatSelfExpr] using h
  have hIf96 : runTask p o 96
      (.stmt stB (.ifOpt s100 shortFloatWriteCall 3 shortFloatTrueStmt shortFloatFalseStmt)) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) := by
    have h := sf_stmt_ifOpt_some p o 95 stB stW s100 shortFloatWriteCall 3
      shortFloatTrueStmt shortFloatFalseStmt Ty.usize payload _
      hScrut' (by simpa [stT] using hTrue95)
    exact h
  have hInit96 : runTask p o 96 (.expr stE (.intLit s100 Ty.usize 0)) =
      .ev (.ok v0 stE) := by
    apply runTask_expr_intLit p o 95 stE s100 Ty.usize 0 v0
    exact sf_val_ofIntAt_usize 0 (by decide)
  have hDecl : runTask p o 97 (.stmt stE shortFloatWriteStmt) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) := by
    have hRaw := sf_stmt_decl p o 96 stE s100 .var 2 Ty.usize
      (.intLit s100 Ty.usize 0)
      (.ifOpt s100 shortFloatWriteCall 3 shortFloatTrueStmt shortFloatFalseStmt)
      v0 stE _ hInit96 (by simpa [stB] using hIf96)
    simpa [shortFloatWriteStmt] using hRaw
  have hBody98 : runTask p o 98 (.stmt stEntry shortFloatBodyStmt) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) := by
    have h := sf_stmt_seq_normal p o 97 stEntry s100
      (.exprStmt s100 shortFloatTryEnsure) shortFloatWriteStmt
      stE _ hA' hDecl
    simpa [shortFloatBodyStmt] using h
  have hBody98' : runTask p o 98
      (.stmt { st with env := Env.ofParams appendShortFloatFunc.params [shortFloatReceiver alloc base, .scalar (.f64 bits)], defers := [] }
        shortFloatBodyStmt) =
      .ex (.returned (.scalar (.bool true)) stFinalStore) := by
    simpa [p, stEntry] using hBody98
  have hDef : stFinalStore.defers = [] := by
    simp [stFinalStore, stA, stT, stW, stB, stE, stEntry]
  have hNext : stFinalStore.nextAlloc = st.nextAlloc := by
    simp [stFinalStore, stA, stT, stW, stB, stE, stEntry]
  have hcall := sf_finish_returned_bool o st stFinalStore alloc base bits true
    hDef hNext hBody98'
  refine ⟨?_, ?_⟩
  · simp only [call]
    rw [hcall]
    simp [TaskRes.asRun, stFinalStore, hFinal]
  · exact shortFloatHeapWrite_len_read hW alloc base lenW n aW hlookW
      hcanonW.2.1.1 hboundLen

private def shortFloatOracle
    (ensureResult writeResult : Option (Except Nat (Val × Heap))) : ExternOracle :=
  { call := fun fid _ _ =>
      if fid = 1000 then ensureResult
      else if fid = 1001 then writeResult
      else none }

private def sfWitnessHeap2 : Heap := shortFloatHeap 0 0 0 2
private def sfWitnessHeap4 : Heap := shortFloatHeap 0 0 0 4
private def sfWitnessTwoHeap : Heap :=
  (shortFloatHeap 0 0 0 2).setAlloc 1 (Alloc.empty 32)

private def sfWitnessOracleTrue : ExternOracle :=
  shortFloatOracle
    (some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), sfWitnessHeap2)))
    (some (.ok (.opt Ty.usize (some (.scalar (.int false 64 3))), sfWitnessHeap2)))

private def sfWitnessOracleFalse : ExternOracle :=
  shortFloatOracle
    (some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), sfWitnessHeap4)))
    (some (.ok (.opt Ty.usize none, sfWitnessHeap4)))

private def sfWitnessOracleError : ExternOracle :=
  shortFloatOracle
    (some (.error 5))
    (some (.ok (.opt Ty.usize (some (.scalar (.int false 64 7))),
      shortFloatHeap 0 0 0 9)))

private def sfWitnessOracleTwo : ExternOracle :=
  shortFloatOracle
    (some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), sfWitnessTwoHeap)))
    (some (.ok (.opt Ty.usize (some (.scalar (.int false 64 3))), sfWitnessTwoHeap)))

private theorem sfWitness_heap2_lookup :
    sfWitnessHeap2.lookup 0 = some (shortFloatAlloc 0 0 2) := by
  simp [sfWitnessHeap2, shortFloatHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem sfWitness_heap4_lookup :
    sfWitnessHeap4.lookup 0 = some (shortFloatAlloc 0 0 4) := by
  simp [sfWitnessHeap4, shortFloatHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem sfWitness_two_lookup0 :
    sfWitnessTwoHeap.lookup 0 = some (shortFloatAlloc 0 0 2) := by
  simp [sfWitnessTwoHeap, shortFloatHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem sfWitness_two_lookup1 :
    sfWitnessTwoHeap.lookup 1 = some (Alloc.empty 32) := by
  simp [sfWitnessTwoHeap, shortFloatHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem sfWitness_alloc2_canon :
    shortFloatAllocCanonical (shortFloatAlloc 0 0 2) 0 0 2 := by
  apply shortFloatAlloc_canonical <;> decide

private theorem sfWitness_alloc4_canon :
    shortFloatAllocCanonical (shortFloatAlloc 0 0 4) 0 0 4 := by
  apply shortFloatAlloc_canonical <;> decide

theorem witness_appendShortFloat_success_true :
    call appendShortFloatProgram sfWitnessOracleTrue 100 1
      [shortFloatReceiver 0 0, .scalar (.f64 0)] initialState =
      .ok (.ok shortFloatEncodeErrorBoolTy (.scalar (.bool true)))
        { initialState with heap := shortFloatHeapWrite sfWitnessHeap2 0 552 5 8 } ∧
    readPtrField? appendShortFloatProgram (shortFloatReceiverDesc 0 0)
      bufferTy "len" (shortFloatHeapWrite sfWitnessHeap2 0 552 5 8) =
      .ok (.scalar (.int false 64 5)) := by
  have hensure : sfWitnessOracleTrue.call 1000
      [shortFloatReceiver 0 0, .scalar (.int false 64 32)] initialState.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), sfWitnessHeap2)) := by
    simp [sfWitnessOracleTrue, shortFloatOracle]
  have hwrite : sfWitnessOracleTrue.call 1001
      [shortFloatAddedBasePtr 0 0 0 2, .scalar (.f64 0)] sfWitnessHeap2 =
      some (.ok (.opt Ty.usize (some (.scalar (.int false 64 3))), sfWitnessHeap2)) := by
    simp [sfWitnessOracleTrue, shortFloatOracle]
  exact appendShortFloat_success_true sfWitnessOracleTrue initialState
    0 0 0 2 2 3 0 sfWitnessHeap2 sfWitnessHeap2
    (shortFloatAlloc 0 0 2) (shortFloatAlloc 0 0 2)
    sfWitness_heap2_lookup sfWitness_alloc2_canon
    sfWitness_heap2_lookup sfWitness_alloc2_canon
    (by decide) hensure hwrite

theorem witness_appendShortFloat_success_false :
    call appendShortFloatProgram sfWitnessOracleFalse 100 1
      [shortFloatReceiver 0 0, .scalar (.f64 0)] initialState =
      .ok (.ok shortFloatEncodeErrorBoolTy (.scalar (.bool false)))
        { initialState with heap := sfWitnessHeap4 } ∧
    readPtrField? appendShortFloatProgram (shortFloatReceiverDesc 0 0)
      bufferTy "len" sfWitnessHeap4 =
      .ok (.scalar (.int false 64 4)) := by
  have hensure : sfWitnessOracleFalse.call 1000
      [shortFloatReceiver 0 0, .scalar (.int false 64 32)] initialState.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), sfWitnessHeap4)) := by
    simp [sfWitnessOracleFalse, shortFloatOracle]
  have hwrite : sfWitnessOracleFalse.call 1001
      [shortFloatAddedBasePtr 0 0 0 4, .scalar (.f64 0)] sfWitnessHeap4 =
      some (.ok (.opt Ty.usize none, sfWitnessHeap4)) := by
    simp [sfWitnessOracleFalse, shortFloatOracle]
  have hcall := appendShortFloat_success_false sfWitnessOracleFalse initialState
    0 0 0 4 0 sfWitnessHeap4 sfWitnessHeap4 (shortFloatAlloc 0 0 4)
    sfWitness_heap4_lookup sfWitness_alloc4_canon hensure hwrite
  refine ⟨?_, ?_⟩
  · simpa [sfWitnessHeap4] using hcall
  · exact readPtrField_len_canon 0 0 4 sfWitnessHeap4 (shortFloatAlloc 0 0 4)
      sfWitness_heap4_lookup sfWitness_alloc4_canon.2.1

theorem witness_appendShortFloat_ensure_error :
    call appendShortFloatProgram sfWitnessOracleError 100 1
      [shortFloatReceiver 0 0, .scalar (.f64 0)] (shortFloatState 0 0 0 4) =
      .ok (.err shortFloatEncodeErrorBoolTy 5) (shortFloatState 0 0 0 4) := by
  have hcode : (5 : Nat) ∈ List.range 12 := by decide
  have hensure : sfWitnessOracleError.call 1000
      [shortFloatReceiver 0 0, .scalar (.int false 64 32)]
      (shortFloatState 0 0 0 4).heap = some (.error 5) := by
    simp [sfWitnessOracleError, shortFloatOracle, shortFloatState]
  exact appendShortFloat_ensure_error sfWitnessOracleError (shortFloatState 0 0 0 4)
    0 0 0 5 hcode hensure

theorem witness_appendShortFloat_bounds_ownership :
    call appendShortFloatProgram sfWitnessOracleTwo 100 1
      [shortFloatReceiver 0 0, .scalar (.f64 0)] initialState =
      .ok (.ok shortFloatEncodeErrorBoolTy (.scalar (.bool true)))
        { initialState with
          heap := shortFloatHeapWrite sfWitnessTwoHeap 0 552 5 8 } ∧
    (shortFloatHeapWrite sfWitnessTwoHeap 0 552 5 8).lookup 1 =
      some (Alloc.empty 32) ∧
    (shortFloatHeapWrite sfWitnessTwoHeap 0 552 5 8).lookup 0 =
      some (shortFloatAllocWrite (shortFloatAlloc 0 0 2) 552 5 8) ∧
    (shortFloatAllocWrite (shortFloatAlloc 0 0 2) 552 5 8).extent = 568 ∧
    552 + 8 ≤ 568 := by
  have hensure : sfWitnessOracleTwo.call 1000
      [shortFloatReceiver 0 0, .scalar (.int false 64 32)] initialState.heap =
      some (.ok (.ok shortFloatEncodeErrorVoidTy (.scalar .unit), sfWitnessTwoHeap)) := by
    simp [sfWitnessOracleTwo, shortFloatOracle]
  have hwrite : sfWitnessOracleTwo.call 1001
      [shortFloatAddedBasePtr 0 0 0 2, .scalar (.f64 0)] sfWitnessTwoHeap =
      some (.ok (.opt Ty.usize (some (.scalar (.int false 64 3))), sfWitnessTwoHeap)) := by
    simp [sfWitnessOracleTwo, shortFloatOracle]
  have hres := appendShortFloat_success_true sfWitnessOracleTwo initialState
    0 0 0 2 2 3 0 sfWitnessTwoHeap sfWitnessTwoHeap
    (shortFloatAlloc 0 0 2) (shortFloatAlloc 0 0 2)
    sfWitness_two_lookup0 sfWitness_alloc2_canon
    sfWitness_two_lookup0 sfWitness_alloc2_canon
    (by decide) hensure hwrite
  have hself := shortFloatHeapWrite_lookup_self sfWitnessTwoHeap 0 552 5 8
    (shortFloatAlloc 0 0 2) sfWitness_two_lookup0
  have hother := shortFloatHeapWrite_lookup_ne sfWitnessTwoHeap 0 552 5 8 1
    (by decide)
  refine ⟨hres.1, ?_, hself, rfl, by decide⟩
  rw [hother]
  exact sfWitness_two_lookup1

#print axioms sf_val_ofIntAt_usize
#print axioms sf_evalBin_add_usize
#print axioms sf_evalBin_add_basePtr
#print axioms sf_bytesNat_of_shiftBytes
#print axioms sf_uninit?_none_of_readable_range
#print axioms readPtrField_heap_canon
#print axioms readPtrField_len_canon
#print axioms shortFloatHeapWrite_lookup_self
#print axioms shortFloatHeapWrite_lookup_ne
#print axioms shortFloatAlloc_heap_readable
#print axioms shortFloatAlloc_heap_byte
#print axioms shortFloatAlloc_len_readable
#print axioms shortFloatAlloc_len_byte
#print axioms shortFloatAlloc_canonical
#print axioms shortFloatAllocWrite_len_canonical
#print axioms shortFloatHeapWrite_len_read
#print axioms sf_writeVal_usize
#print axioms storePtrField_len
#print axioms shortFloat_basePtr_hasTy
#print axioms sf_expr_boolLit
#print axioms sf_expr_field
#print axioms sf_expr_cast
#print axioms sf_expr_orelse_none
#print axioms sf_expr_orelse_some
#print axioms sf_expr_tryE_ok
#print axioms sf_expr_tryE_err_value
#print axioms sf_expr_tryE_err
#print axioms sf_expr_callExtern_ok
#print axioms sf_expr_callExtern_err
#print axioms sf_expr_call
#print axioms sf_stmt_exprStmt_ok
#print axioms sf_stmt_exprStmt_err
#print axioms sf_stmt_seq_normal
#print axioms sf_stmt_seq_errored
#print axioms sf_stmt_block_errored
#print axioms sf_stmt_decl
#print axioms sf_stmt_assign
#print axioms sf_stmt_ifOpt_some
#print axioms sf_stmt_ifOpt_none
#print axioms sf_stmt_storeField_ptr
#print axioms sf_call_returned_errorUnion_ok
#print axioms sf_call_errored_errorUnion
#print axioms sf_list_range_contains
#print axioms sf_paramEnv_eq
#print axioms sf_lookup0_paramEnv
#print axioms sf_lookup1_paramEnv
#print axioms sf_lookup_cons_ne
#print axioms sf_lookup_cons_self
#print axioms sf_eval_ensure_ok
#print axioms sf_eval_ensure_err
#print axioms sf_eval_ensure_err_value
#print axioms sf_ty_bne_self
#print axioms appendShortFloat_bufferBase_eval
#print axioms sf_eval_writeCall_ok
#print axioms sf_ensure_success_A
#print axioms sf_finish_error
#print axioms sf_finish_returned_bool
#print axioms appendShortFloat_program_wf
#print axioms appendShortFloat_ensure_error
#print axioms appendShortFloat_ensure_error_value
#print axioms appendShortFloat_success_false
#print axioms appendShortFloat_success_true
#print axioms sfWitness_heap2_lookup
#print axioms sfWitness_heap4_lookup
#print axioms sfWitness_two_lookup0
#print axioms sfWitness_two_lookup1
#print axioms sfWitness_alloc2_canon
#print axioms sfWitness_alloc4_canon
#print axioms witness_appendShortFloat_success_true
#print axioms witness_appendShortFloat_success_false
#print axioms witness_appendShortFloat_ensure_error
#print axioms witness_appendShortFloat_bounds_ownership

end Zjson.Theory.ZigSubset.SourceClosure
