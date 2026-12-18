/-
Source closure of the shipped `Buffer.ensure` owner-growth call
(`python/src/zigolean_dumps.zig:140-141`):

    const raw = owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse
        return error.NoMemory;

The exact two-line slice is embedded in a synthetic harness that binds the
`Owner` function-pointer field receiver, the `Buffer` receiver, and the new
capacity.  The extended parser and Z0 source encoder lower the field call to
`callIndirect` through the `grow` function-pointer field and lower the
`orelse return error.NoMemory` bind to an optional capture.  The recorded
program is proved well formed and its denotation is proved for both the
present-old-pointer success path and the null-old-pointer error path, with
concrete witnesses.  The `grow` callback itself is the program's concrete
function `growImpl`, which returns the supplied old pointer.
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
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def ownerGrowSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pin -/

def ownerGrowSourceText : String :=
  "            const raw = owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse\n" ++
  "                return error.NoMemory;\n"

def ownerGrowSha256 : String :=
  "0e425c1e7a628b1a9ca0cb040532efb961046fcf836fa598b5d9fc1f8668ecbc"

def ownerGrowPins : List SourcePin :=
  [⟨"Buffer.ensure owner.grow", "python/src/zigolean_dumps.zig", 140, 141,
     ownerGrowSourceText, ownerGrowSha256⟩]

private def ownerGrowDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem ownerGrowPins_count : ownerGrowPins.length = 1 := by
  decide

theorem ownerGrowPins_digests :
    ownerGrowPins.all (fun p => ownerGrowDigestShape p.sha256) = true := by
  decide

#eval do
  for p in ownerGrowPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"OwnerGrow source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError
        s!"OwnerGrow source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"OwnerGrow source pins: {ownerGrowPins.length} slices, all occur verbatim"

/-! ## Harness, types and recorded Z0 program -/

def ownerGrowHarnessText : String :=
  "fn __fragment(owner: Owner, self: *Buffer, new_cap: usize) EncodeError![*]u8 {\n" ++
  ownerGrowSourceText ++
  "    return raw;\n}\n"

def ownerGrowEncodeErrorTy : Ty := .errorUnion (List.range 12) .unit

def ownerGrowRetTy : Ty :=
  .errorUnion (List.range 12) (.manyPtr false Ty.u8)

def ownerGrowCtxTy : Ty := .ptr false .opaque

def ownerGrowOldTy : Ty := .optional (.manyPtr false Ty.u8)

def ownerGrowFieldFnTy : Ty :=
  .fnPtr
    [ownerGrowCtxTy, ownerGrowOldTy, Ty.usize, Ty.usize]
    ownerGrowOldTy false

def ownerGrowImplFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, ownerGrowCtxTy⟩,
       ⟨s100, 1, ownerGrowOldTy⟩,
       ⟨s100, 2, Ty.usize⟩,
       ⟨s100, 3, Ty.usize⟩]
    ret := ownerGrowOldTy
    body := .ret s100 (.local s100 1 ownerGrowOldTy) }

def ownerGrowCalleeExpr : Expr :=
  .field s100 ownerGrowFieldFnTy
    (.local s100 0 bufferOwnerTy) "grow"

def ownerGrowCallArgs : List Expr :=
  [ .field s100 ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx",
    .field s100 ownerGrowOldTy (.local s100 1 (.ptr false bufferTy)) "heap",
    .field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
    .local s100 2 Ty.usize ]

def ownerGrowCallExpr : Expr :=
  .callIndirect s100 ownerGrowOldTy ownerGrowCalleeExpr ownerGrowCallArgs

def ownerGrowFunc : Func :=
  { span := s100
    id := 1
    params :=
      [⟨s100, 0, bufferOwnerTy⟩,
       ⟨s100, 1, .ptr false bufferTy⟩,
       ⟨s100, 2, Ty.usize⟩]
    ret := ownerGrowRetTy
    body :=
      .ifOpt s100 ownerGrowCallExpr 3
        (.ret s100 (.local s100 3 (.manyPtr false Ty.u8)))
        (.ret s100 (.errLit s100 ownerGrowRetTy 0)) }

def ownerGrowProgram : Program :=
  { funcs := [ownerGrowImplFunc, ownerGrowFunc],
    externs := [], asserts := [], entry := 1,
    layout := bufferLayout, globals := [], tables := [] }

private def ownerGrowEncCtx : EncCtx :=
  { types := [("Owner", bufferOwnerTy), ("Buffer", bufferTy),
      ("EncodeError", ownerGrowEncodeErrorTy)],
    errorNames := encodeErrorMembers,
    layout := bufferLayout,
    baseFuncs := [ownerGrowImplFunc],
    spans := ownerGrowSpans }

#guard (match encodeSourceExt? ownerGrowEncCtx ownerGrowHarnessText with
  | some p =>
      p.funcs == [ownerGrowImplFunc, ownerGrowFunc] &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == ownerGrowProgram.entry &&
        p.layout == ownerGrowProgram.layout &&
        p.globals == ownerGrowProgram.globals &&
        p.tables == ownerGrowProgram.tables
  | none => false)

/-! ## Buffer heap with initialized `heap` and `len` slots -/

/-- The receiver allocation with the `heap` slot `[512, 520)` initialized to
the little-endian 64-bit optional-pointer slot `slot` and the `len` slot
`[552, 560)` initialized to `len`; the rest of the record is uninitialized. -/
def ownerGrowAlloc (slot len : Nat) : Alloc :=
  { extent := 568
    bytes := fun j =>
      if 512 ≤ j ∧ j < 520 then
        UInt8.ofNat (Nat.shiftRight slot (8 * (j - 512)))
      else if 552 ≤ j ∧ j < 560 then
        UInt8.ofNat (Nat.shiftRight len (8 * (j - 552)))
      else 0
    init := fun j => decide ((512 ≤ j ∧ j < 520) ∨ (552 ≤ j ∧ j < 560)) }

def ownerGrowHeap (slot len : Nat) : Heap :=
  Heap.empty.setAlloc 0 (ownerGrowAlloc slot len)

private theorem ownerGrowHeap_lookup (slot len : Nat) :
    (ownerGrowHeap slot len).lookup 0 = some (ownerGrowAlloc slot len) := by
  simp [ownerGrowHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem ownerGrow_readable_heap (slot len j : Nat)
    (h1 : 512 ≤ j) (h2 : j < 520) :
    (ownerGrowAlloc slot len).readable j = true := by
  have hbound : j < (ownerGrowAlloc slot len).extent := by
    simp [ownerGrowAlloc]; omega
  have hinit : (ownerGrowAlloc slot len).init j = true := by
    simp [ownerGrowAlloc, h1, h2]
  simp [Alloc.readable, Alloc.inBounds, hbound, hinit]

private theorem ownerGrow_readable_len (slot len j : Nat)
    (h1 : 552 ≤ j) (h2 : j < 560) :
    (ownerGrowAlloc slot len).readable j = true := by
  have hbound : j < (ownerGrowAlloc slot len).extent := by
    simp [ownerGrowAlloc]; omega
  have hinit : (ownerGrowAlloc slot len).init j = true := by
    simp [ownerGrowAlloc, h1, h2]
  simp [Alloc.readable, Alloc.inBounds, hbound, hinit]

private theorem ownerGrow_uninit_none (a : Alloc) (base n : Nat)
    (h : ∀ k, k < n → a.readable (base + k) = true) :
    Ptr.uninit? a base n = none := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hk := h k (Nat.lt_succ_self k)
      simp [Ptr.uninit?, hk, ih base (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem ownerGrowAlloc_uninit_heap (slot len : Nat) :
    Ptr.uninit? (ownerGrowAlloc slot len) 512 8 = none := by
  apply ownerGrow_uninit_none
  intro k hk
  apply ownerGrow_readable_heap
  · omega
  · omega

private theorem ownerGrowAlloc_uninit_len (slot len : Nat) :
    Ptr.uninit? (ownerGrowAlloc slot len) 552 8 = none := by
  apply ownerGrow_uninit_none
  intro k hk
  apply ownerGrow_readable_len
  · omega
  · omega

private theorem ownerGrowAlloc_byte_heap (slot len k : Nat) (hk : k < 8) :
    (ownerGrowAlloc slot len).bytes (512 + k) =
      UInt8.ofNat (Nat.shiftRight slot (8 * k)) := by
  have h1 : (512 : Nat) ≤ 512 + k := by omega
  have h2 : 512 + k < 520 := by omega
  have hsub : 512 + k - 512 = k := by omega
  simp [ownerGrowAlloc, h1, h2, hsub]

private theorem ownerGrowAlloc_byte_len (slot len k : Nat) (hk : k < 8) :
    (ownerGrowAlloc slot len).bytes (552 + k) =
      UInt8.ofNat (Nat.shiftRight len (8 * k)) := by
  have h1 : ¬ ((512 : Nat) ≤ 552 + k ∧ 552 + k < 520) := by omega
  have h2 : (552 : Nat) ≤ 552 + k := by omega
  have h3 : 552 + k < 560 := by omega
  have hsub : 552 + k - 552 = k := by omega
  simp [ownerGrowAlloc, h1, h2, h3, hsub]

private theorem ownerGrow_bytesNat_of_shift (a : Alloc) (base v : Nat) :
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

private theorem ownerGrowAlloc_bytesNat_heap (slot len : Nat)
    (hslot : slot < 2 ^ 64) :
    Ptr.bytesNat (ownerGrowAlloc slot len) 512 8 = slot := by
  have hb : ∀ j, j < 8 → (ownerGrowAlloc slot len).bytes (512 + j) =
      UInt8.ofNat (Nat.shiftRight slot (8 * j)) :=
    fun j hj => ownerGrowAlloc_byte_heap slot len j hj
  have h := ownerGrow_bytesNat_of_shift (ownerGrowAlloc slot len) 512 slot 8 hb
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hslot] at h
  exact h

private theorem ownerGrowAlloc_bytesNat_len (slot len : Nat)
    (hlen : len < 2 ^ 64) :
    Ptr.bytesNat (ownerGrowAlloc slot len) 552 8 = len := by
  have hb : ∀ j, j < 8 → (ownerGrowAlloc slot len).bytes (552 + j) =
      UInt8.ofNat (Nat.shiftRight len (8 * j)) :=
    fun j hj => ownerGrowAlloc_byte_len slot len j hj
  have h := ownerGrow_bytesNat_of_shift (ownerGrowAlloc slot len) 552 len 8 hb
  rw [show 8 * 8 = 64 by decide, Nat.mod_eq_of_lt hlen] at h
  exact h

private theorem ownerGrow_read_heap (slot len : Nat) (hslot : slot < 2 ^ 64) :
    readPtrField? ownerGrowProgram
      { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }
      bufferTy "heap" (ownerGrowHeap slot len) =
    .ok (.opt (.manyPtr false Ty.u8)
      (if slot = 0 then none
       else some (.manyPtr
         { alloc := (slot - 1) / 2 ^ 32,
           offset := (slot - 1) % 2 ^ 32,
           elem := .u8, isConst := false, many := true } Ty.u8))) := by
  let fd : PtrDesc :=
    { alloc := 0, offset := 512,
      elem := Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8,
      isConst := false, many := false }
  have hlook : (ownerGrowHeap slot len).lookup 0 = some (ownerGrowAlloc slot len) :=
    ownerGrowHeap_lookup slot len
  have hbound : 512 + 8 ≤ (ownerGrowAlloc slot len).extent := by
    simp [ownerGrowAlloc]
  have hle : decide (512 + 8 ≤ (ownerGrowAlloc slot len).extent) = true :=
    decide_eq_true hbound
  have huninit : Ptr.uninit? (ownerGrowAlloc slot len) 512 8 = none :=
    ownerGrowAlloc_uninit_heap slot len
  have hbytes : Ptr.bytesNat (ownerGrowAlloc slot len) 512 8 = slot :=
    ownerGrowAlloc_bytesNat_heap slot len hslot
  have hcore : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hfault : Ptr.readFault? fd (ownerGrowHeap slot len) 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hread : Ptr.read? fd (ownerGrowHeap slot len) 0 = .ok slot := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes]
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
  have hval : PtrOps.readVal? fd (.optional (.manyPtr false Ty.u8))
      (ownerGrowHeap slot len) 0 =
      .ok (.opt (.manyPtr false Ty.u8)
        (if slot = 0 then none
         else some (.manyPtr
           { alloc := (slot - 1) / 2 ^ 32,
             offset := (slot - 1) % 2 ^ 32,
             elem := .u8, isConst := false, many := true } Ty.u8))) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, hread, hof]
  unfold readPtrField?
  simp [ownerGrowProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?, ptrFieldOK,
    liftAccessExcept, fd, hval]

private theorem ownerGrow_read_len (slot len : Nat) (hlen : len < 2 ^ 64) :
    readPtrField? ownerGrowProgram
      { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }
      bufferTy "len" (ownerGrowHeap slot len) =
    .ok (.scalar (.int false 64 len)) := by
  let fd : PtrDesc :=
    { alloc := 0, offset := 552, elem := .u64, isConst := false, many := false }
  have hlook : (ownerGrowHeap slot len).lookup 0 = some (ownerGrowAlloc slot len) :=
    ownerGrowHeap_lookup slot len
  have hbound : 552 + 8 ≤ (ownerGrowAlloc slot len).extent := by
    simp [ownerGrowAlloc]
  have hle : decide (552 + 8 ≤ (ownerGrowAlloc slot len).extent) = true :=
    decide_eq_true hbound
  have huninit : Ptr.uninit? (ownerGrowAlloc slot len) 552 8 = none :=
    ownerGrowAlloc_uninit_len slot len
  have hbytes : Ptr.bytesNat (ownerGrowAlloc slot len) 552 8 = len :=
    ownerGrowAlloc_bytesNat_len slot len hlen
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault : Ptr.readFault? fd (ownerGrowHeap slot len) 0 = none := by
    simp [Ptr.readFault?, fd, hcore, hlook, hle, huninit]
  have hread : Ptr.read? fd (ownerGrowHeap slot len) 0 = .ok len := by
    simp [Ptr.read?, fd, hcore, hfault, hlook, hbytes]
  have hof : Val.ofIntAt? Ty.usize len = some (.scalar (.int false 64 len)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hlen]
  have hval : PtrOps.readVal? fd Ty.usize (ownerGrowHeap slot len) 0 =
      .ok (.scalar (.int false 64 len)) := by
    simp [PtrOps.readVal?, fd, hcore, Ty.byteSize?, Ty.usize, hread, hof]
  unfold readPtrField?
  simp [ownerGrowProgram, bufferTy, bufferFields, bufferLayout,
    LayoutTable.lookup, lookupPair?, Ty.byteSize?, Ty.toCoreTy?, ptrFieldOK,
    liftAccessExcept, fd, hval]

/-! ## State, values and runTask helpers -/

def ownerGrowCtxDesc : PtrDesc :=
  { alloc := 2, offset := 0, elem := .u8, isConst := false, many := false }

def ownerGrowSelfDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

def ownerGrowReleaseFnTy : Ty := .fnPtr [.ptr false .opaque] .unit false

def ownerGrowOwnerVal : Val :=
  .strct bufferOwnerTy
    [("ctx", .singlePtr ownerGrowCtxDesc .opaque),
     ("grow", .fnPtr ownerGrowFieldFnTy 0),
     ("release", .fnPtr ownerGrowReleaseFnTy 0)]

def ownerGrowSelfVal : Val := .singlePtr ownerGrowSelfDesc bufferTy

def ownerGrowStartState (slot len : Nat) : State :=
  { initialState with heap := ownerGrowHeap slot len }

private theorem og_runTask_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (t : Ty) (n : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s t n)) =
      .ev (.ok (.err t n) st) := by
  rw [runTask.eq_def]

private theorem og_runTask_expr_field_struct (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (base : Expr)
    (name : String) (bty : Ty) (fields : List (String × Val)) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.strct bty fields) st'))
    (hfind : lookupPair? fields name = some v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, Val.field?, hfind]

private theorem og_runTask_expr_field_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (ty : Ty) (base : Expr)
    (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elemTy) st'))
    (hread : readPtrField? p d elemTy name st'.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty base name)) =
      .ev (.ok v st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem og_runTask_expr_callIndirect (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 st2 st3 : State) (s : Span) (ty : Ty)
    (callee : Expr) (args : List Expr) (fty : Ty) (fid : Nat)
    (vs : List Val) (v : Val)
    (hcallee : runTask p o fuel (.expr st callee) =
      .ev (.ok (.fnPtr fty fid) st1))
    (hargs : runTask p o fuel (.args st1 args) =
      .evArgs (.ok vs st2))
    (hcall : (runTask p o fuel (.call fid vs st2)).asRun = .ok v st3) :
    runTask p o (fuel + 1) (.expr st (.callIndirect s ty callee args)) =
      .ev (.ok v st3) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs, hcallee,
    hargs, hcall]

private theorem og_runTask_stmt_ifOpt_some (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (scrut : Expr) (x : LocalId)
    (t e : Stmt) (elem : Ty) (payload : Val) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt elem (some payload)) st'))
    (hbody : runTask p o fuel
      (.stmt { st' with env := ⟨x, payload, .const⟩ :: st'.env } t) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbody]

private theorem og_runTask_stmt_ifOpt_none (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st' : State) (s : Span) (scrut : Expr) (x : LocalId)
    (t e : Stmt) (elem : Ty) (r : TaskRes)
    (hscrut : runTask p o fuel (.expr st scrut) =
      .ev (.ok (.opt elem none) st'))
    (hbody : runTask p o fuel (.stmt st' e) = r) :
    runTask p o (fuel + 1) (.stmt st (.ifOpt s scrut x t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hscrut, hbody]

private theorem og_call_returned_errorUnion_ok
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

/-! ## Denotation witnesses -/

def ownerGrowOldSlot : Nat := 2 ^ 32 + 9

def ownerGrowOldDesc : PtrDesc :=
  { alloc := 1, offset := 8, elem := .u8, isConst := false, many := true }

private theorem ownerGrowOldSlot_lt : ownerGrowOldSlot < 2 ^ 64 := by
  decide

private theorem ownerGrowOldSlot_decode :
    (ownerGrowOldSlot - 1) / 2 ^ 32 = 1 ∧
      (ownerGrowOldSlot - 1) % 2 ^ 32 = 8 := by
  decide

private theorem ownerGrow_success_denotation :
    let st0 := ownerGrowStartState ownerGrowOldSlot 7
    let rawVal : Val := .manyPtr ownerGrowOldDesc Ty.u8
    call ownerGrowProgram ExternOracle.never 100 1
      [ownerGrowOwnerVal, ownerGrowSelfVal,
       .scalar (.int false 64 99)] st0 =
    .ok (.ok ownerGrowRetTy rawVal) st0 := by
  let p := ownerGrowProgram
  let o := ExternOracle.never
  let st0 := ownerGrowStartState ownerGrowOldSlot 7
  let ownerVal := ownerGrowOwnerVal
  let selfVal := ownerGrowSelfVal
  let capVal : Val := .scalar (.int false 64 99)
  let lenVal : Val := .scalar (.int false 64 7)
  let ctxVal : Val := .singlePtr ownerGrowCtxDesc .opaque
  let rawVal : Val := .manyPtr ownerGrowOldDesc Ty.u8
  let oldVal : Val := .opt (.manyPtr false Ty.u8) (some rawVal)
  let args := [ownerVal, selfVal, capVal]
  let penv := Env.ofParams ownerGrowFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hlookOwner : Env.lookup stEntry.env 0 = some ⟨0, ownerVal, .const⟩ := by
    simp [stEntry, penv, args, ownerGrowFunc, Env.ofParams, Env.lookup,
      ownerVal, selfVal, capVal]
  have hlookSelf : Env.lookup stEntry.env 1 = some ⟨1, selfVal, .const⟩ := by
    simp [stEntry, penv, args, ownerGrowFunc, Env.ofParams, Env.lookup,
      ownerVal, selfVal, capVal]
  have hlookCap : Env.lookup stEntry.env 2 = some ⟨2, capVal, .const⟩ := by
    simp [stEntry, penv, args, ownerGrowFunc, Env.ofParams, Env.lookup,
      ownerVal, selfVal, capVal]
  -- callee field owner.grow at fuel 96
  have hcalleeBase : runTask p o 95
      (.expr stEntry (.local s100 0 bufferOwnerTy)) =
      .ev (.ok ownerVal stEntry) :=
    runTask_expr_local p o 94 stEntry s100 0 bufferOwnerTy
      ⟨0, ownerVal, .const⟩ hlookOwner
  have hownerFields : lookupPair?
      [("ctx", ctxVal), ("grow", .fnPtr ownerGrowFieldFnTy 0),
       ("release", .fnPtr ownerGrowReleaseFnTy 0)] "grow" =
      some (.fnPtr ownerGrowFieldFnTy 0) := by simp [lookupPair?]
  have hcallee : runTask p o 96 (.expr stEntry ownerGrowCalleeExpr) =
      .ev (.ok (.fnPtr ownerGrowFieldFnTy 0) stEntry) := by
    unfold ownerGrowCalleeExpr
    apply og_runTask_expr_field_struct p o 95 stEntry stEntry s100
      ownerGrowFieldFnTy (.local s100 0 bufferOwnerTy) "grow" bufferOwnerTy
      [("ctx", ctxVal), ("grow", .fnPtr ownerGrowFieldFnTy 0),
       ("release", .fnPtr ownerGrowReleaseFnTy 0)]
    · simpa [ownerVal, ownerGrowOwnerVal, ctxVal] using hcalleeBase
    · exact hownerFields
  -- argument 0: owner.ctx at fuel 95
  have hctxBase : runTask p o 94
      (.expr stEntry (.local s100 0 bufferOwnerTy)) =
      .ev (.ok ownerVal stEntry) :=
    runTask_expr_local p o 93 stEntry s100 0 bufferOwnerTy
      ⟨0, ownerVal, .const⟩ hlookOwner
  have hctxFind : lookupPair?
      [("ctx", ctxVal), ("grow", .fnPtr ownerGrowFieldFnTy 0),
       ("release", .fnPtr ownerGrowReleaseFnTy 0)] "ctx" =
      some ctxVal := by simp [lookupPair?]
  have hctx : runTask p o 95
      (.expr stEntry
        (.field s100 ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx")) =
      .ev (.ok ctxVal stEntry) := by
    apply og_runTask_expr_field_struct p o 94 stEntry stEntry s100
      ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx" bufferOwnerTy
    · simpa [ownerVal, ownerGrowOwnerVal, ctxVal] using hctxBase
    · exact hctxFind
  -- argument 1: self.heap at fuel 94
  have hselfBase93 : runTask p o 93
      (.expr stEntry (.local s100 1 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 1 (.ptr false bufferTy)
      ⟨1, selfVal, .const⟩ hlookSelf
  have hheapRead := ownerGrow_read_heap ownerGrowOldSlot 7 ownerGrowOldSlot_lt
  have hheapVal :
      oldVal = .opt (.manyPtr false Ty.u8)
        (if ownerGrowOldSlot = 0 then none
         else some (.manyPtr
          { alloc := (ownerGrowOldSlot - 1) / 2 ^ 32,
            offset := (ownerGrowOldSlot - 1) % 2 ^ 32,
            elem := .u8, isConst := false, many := true } Ty.u8)) := by
    have h0 : ownerGrowOldSlot ≠ 0 := by decide
    rw [if_neg h0]
    rcases ownerGrowOldSlot_decode with ⟨hd, hm⟩
    simp [oldVal, rawVal, ownerGrowOldDesc, hd, hm]
  have hheap : runTask p o 94
      (.expr stEntry
        (.field s100 ownerGrowOldTy
          (.local s100 1 (.ptr false bufferTy)) "heap")) =
      .ev (.ok oldVal stEntry) := by
    have hread' : readPtrField? p ownerGrowSelfDesc bufferTy "heap"
        stEntry.heap = .ok oldVal := by
      have hr := hheapRead
      rw [← hheapVal] at hr
      simpa [p, ownerGrowProgram, stEntry, st0, ownerGrowStartState,
        ownerGrowSelfVal, ownerGrowSelfDesc] using hr
    exact og_runTask_expr_field_ptr p o 93 stEntry stEntry s100
      ownerGrowOldTy (.local s100 1 (.ptr false bufferTy)) "heap"
      ownerGrowSelfDesc bufferTy oldVal hselfBase93 hread'
  -- argument 2: self.len at fuel 93
  have hselfBase92 : runTask p o 92
      (.expr stEntry (.local s100 1 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    runTask_expr_local p o 91 stEntry s100 1 (.ptr false bufferTy)
      ⟨1, selfVal, .const⟩ hlookSelf
  have hlenRead := ownerGrow_read_len ownerGrowOldSlot 7 (by decide)
  have hlen : runTask p o 93
      (.expr stEntry
        (.field s100 Ty.usize
          (.local s100 1 (.ptr false bufferTy)) "len")) =
      .ev (.ok lenVal stEntry) := by
    have hread' : readPtrField? p ownerGrowSelfDesc bufferTy "len"
        stEntry.heap = .ok lenVal := by
      simpa [p, ownerGrowProgram, stEntry, st0, ownerGrowStartState,
        ownerGrowSelfVal, ownerGrowSelfDesc, lenVal] using hlenRead
    exact og_runTask_expr_field_ptr p o 92 stEntry stEntry s100 Ty.usize
      (.local s100 1 (.ptr false bufferTy)) "len" ownerGrowSelfDesc bufferTy
      lenVal hselfBase92 hread'
  -- argument 3: new_cap at fuel 92
  have hcap : runTask p o 92
      (.expr stEntry (.local s100 2 Ty.usize)) =
      .ev (.ok capVal stEntry) :=
    runTask_expr_local p o 91 stEntry s100 2 Ty.usize
      ⟨2, capVal, .const⟩ hlookCap
  have hargsNil : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 91 stEntry
  have hargsCap : runTask p o 93
      (.args stEntry [.local s100 2 Ty.usize]) =
      .evArgs (.ok [capVal] stEntry) := by
    have h := runTask_args_cons p o 92 stEntry (.local s100 2 Ty.usize) []
      capVal stEntry [] stEntry hcap (by simpa using hargsNil)
    simpa using h
  have hargsLen : runTask p o 94
      (.args stEntry
        [.field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
         .local s100 2 Ty.usize]) =
      .evArgs (.ok [lenVal, capVal] stEntry) := by
    have h := runTask_args_cons p o 93 stEntry
      (.field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len")
      [.local s100 2 Ty.usize] lenVal stEntry [capVal] stEntry
      hlen (by simpa using hargsCap)
    simpa using h
  have hargsHeap : runTask p o 95
      (.args stEntry
        [.field s100 ownerGrowOldTy
           (.local s100 1 (.ptr false bufferTy)) "heap",
         .field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
         .local s100 2 Ty.usize]) =
      .evArgs (.ok [oldVal, lenVal, capVal] stEntry) := by
    have h := runTask_args_cons p o 94 stEntry
      (.field s100 ownerGrowOldTy
        (.local s100 1 (.ptr false bufferTy)) "heap")
      [.field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
       .local s100 2 Ty.usize]
      oldVal stEntry [lenVal, capVal] stEntry
      hheap (by simpa using hargsLen)
    simpa using h
  have hargsAll : runTask p o 96 (.args stEntry ownerGrowCallArgs) =
      .evArgs (.ok [ctxVal, oldVal, lenVal, capVal] stEntry) := by
    unfold ownerGrowCallArgs
    have h := runTask_args_cons p o 95 stEntry
      (.field s100 ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx")
      [.field s100 ownerGrowOldTy
         (.local s100 1 (.ptr false bufferTy)) "heap",
       .field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
       .local s100 2 Ty.usize]
      ctxVal stEntry [oldVal, lenVal, capVal] stEntry
      (by simpa [ctxVal] using hctx) (by simpa using hargsHeap)
    simpa using h
  -- indirect call to growImpl at fuel 96
  have hgrowFunc : p.func? 0 = some ownerGrowImplFunc := by
    simp [p, ownerGrowProgram, Program.func?, ownerGrowImplFunc]
  let growArgs : List Val := [ctxVal, oldVal, lenVal, capVal]
  let growEnv := Env.ofParams ownerGrowImplFunc.params growArgs
  let stGrow : State := { stEntry with env := growEnv, defers := [] }
  have hlookGrowOld : Env.lookup stGrow.env 1 = some ⟨1, oldVal, .const⟩ := by
    simp [stGrow, growEnv, growArgs, ownerGrowImplFunc, Env.ofParams,
      Env.lookup, ctxVal, oldVal, lenVal, capVal]
  have hgrowLocal : runTask p o 93
      (.expr stGrow (.local s100 1 ownerGrowOldTy)) =
      .ev (.ok oldVal stGrow) :=
    runTask_expr_local p o 92 stGrow s100 1 ownerGrowOldTy
      ⟨1, oldVal, .const⟩ hlookGrowOld
  have hgrowRet : runTask p o 94
      (.stmt stGrow (.ret s100 (.local s100 1 ownerGrowOldTy))) =
      .ex (.returned oldVal stGrow) :=
    runTask_stmt_ret p o 93 stGrow s100 _ oldVal stGrow hgrowLocal
  have hgrowBlock : runTask p o 95
      (.stmt stGrow
        (Stmt.block ownerGrowImplFunc.span ownerGrowImplFunc.body)) =
      .ex (.returned oldVal stGrow) := by
    have hb : runTask p o 94
        (.stmt { stGrow with defers := [] } ownerGrowImplFunc.body) =
        .ex (.returned oldVal stGrow) := by
      simpa [ownerGrowImplFunc] using hgrowRet
    have hdef : stGrow.defers = [] := rfl
    simpa [stGrow] using runTask_stmt_block_returned p o 93 stGrow
      ownerGrowImplFunc.span ownerGrowImplFunc.body oldVal stGrow hb hdef
  have hgrowLen : growArgs.length = ownerGrowImplFunc.params.length := rfl
  have hgrowTy : oldVal.hasTy ownerGrowImplFunc.ret = true := by
    simp [oldVal, rawVal, ownerGrowImplFunc, ownerGrowOldTy, Val.hasTy,
      Val.ty?, ty_beq_self]
  have hgrowCallRun : runTask p o 96 (.call 0 growArgs stEntry) =
      .run (.ok oldVal stEntry) := by
    have h := runTask_call_returned p o 95 0 growArgs stEntry
      ownerGrowImplFunc oldVal stGrow hgrowFunc hgrowLen
      (by simpa [stGrow] using hgrowBlock) hgrowTy
    have hfinal : ({ stGrow with env := stEntry.env, defers := stEntry.defers } : State)
        = stEntry := by
      simp [stGrow, stEntry]
    simpa [hfinal] using h
  have hgrowAsRun : (runTask p o 96 (.call 0 growArgs stEntry)).asRun =
      .ok oldVal stEntry := by
    rw [hgrowCallRun]
    simp [TaskRes.asRun]
  have hcallIndirect : runTask p o 97 (.expr stEntry ownerGrowCallExpr) =
      .ev (.ok oldVal stEntry) := by
    unfold ownerGrowCallExpr
    apply og_runTask_expr_callIndirect p o 96 stEntry stEntry stEntry stEntry
      s100 ownerGrowOldTy ownerGrowCalleeExpr ownerGrowCallArgs
      ownerGrowFieldFnTy 0 growArgs oldVal
    · exact hcallee
    · exact hargsAll
    · exact hgrowAsRun
  -- ifOpt success branch at fuel 98
  let stBranch : State :=
    { stEntry with env := ⟨3, rawVal, .const⟩ :: stEntry.env }
  have hlookRaw : Env.lookup stBranch.env 3 = some ⟨3, rawVal, .const⟩ := by
    simp [stBranch, Env.lookup]
  have hlocalRaw : runTask p o 96
      (.expr stBranch (.local s100 3 (.manyPtr false Ty.u8))) =
      .ev (.ok rawVal stBranch) :=
    runTask_expr_local p o 95 stBranch s100 3 (.manyPtr false Ty.u8)
      ⟨3, rawVal, .const⟩ hlookRaw
  have hretRaw : runTask p o 97
      (.stmt stBranch (.ret s100 (.local s100 3 (.manyPtr false Ty.u8)))) =
      .ex (.returned rawVal stBranch) :=
    runTask_stmt_ret p o 96 stBranch s100 _ rawVal stBranch hlocalRaw
  have hifOpt : runTask p o 98
      (.stmt stEntry ownerGrowFunc.body) =
      .ex (.returned rawVal stBranch) := by
    have hscrut : runTask p o 97 (.expr stEntry ownerGrowCallExpr) =
        .ev (.ok (.opt (.manyPtr false Ty.u8) (some rawVal)) stEntry) := by
      simpa [oldVal] using hcallIndirect
    have h := og_runTask_stmt_ifOpt_some p o 97 stEntry stEntry s100
      ownerGrowCallExpr 3
      (.ret s100 (.local s100 3 (.manyPtr false Ty.u8)))
      (.ret s100 (.errLit s100 ownerGrowRetTy 0))
      (.manyPtr false Ty.u8) rawVal (.ex (.returned rawVal stBranch))
      hscrut hretRaw
    simpa [ownerGrowFunc] using h
  have hblock : runTask p o 99
      (.stmt stEntry
        (Stmt.block ownerGrowFunc.span ownerGrowFunc.body)) =
      .ex (.returned rawVal stBranch) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } ownerGrowFunc.body) =
        .ex (.returned rawVal stBranch) := by
      simpa [stEntry] using hifOpt
    have hdef : stBranch.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 97 stEntry
      ownerGrowFunc.span ownerGrowFunc.body rawVal stBranch hb hdef
    simpa [stBranch, stEntry] using h
  have hfunc : p.func? 1 = some ownerGrowFunc := by
    simp [p, ownerGrowProgram, Program.func?, ownerGrowFunc, ownerGrowImplFunc]
  have hlen : args.length = ownerGrowFunc.params.length := rfl
  have hnotret : rawVal.hasTy (.errorUnion (List.range 12)
      (.manyPtr false Ty.u8)) = false := by
    decide
  have hvok : rawVal.hasTy (.manyPtr false Ty.u8) = true := by
    simp [rawVal, ownerGrowOldDesc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun := og_call_returned_errorUnion_ok p o 99 1 args st0
    ownerGrowFunc (List.range 12) (.manyPtr false Ty.u8) rawVal stBranch
    hfunc hlen rfl hvok hnotret (by simpa [stEntry] using hblock)
  have hfinal : ({ stBranch with env := st0.env, defers := st0.defers } : State)
      = st0 := by
    simp [stBranch, stEntry, st0, ownerGrowStartState]
  rw [hfinal] at hcallRun
  have hcall : call p o 100 1 args st0 =
      .ok (.ok ownerGrowRetTy rawVal) st0 := by
    simp only [call]
    rw [hcallRun]
    simp [TaskRes.asRun, ownerGrowFunc]
  simpa [p, o, st0, args, ownerVal, selfVal, capVal, rawVal,
    ownerGrowOwnerVal, ownerGrowSelfVal] using hcall

private theorem ownerGrow_error_denotation :
    let st0 := ownerGrowStartState 0 7
    call ownerGrowProgram ExternOracle.never 100 1
      [ownerGrowOwnerVal, ownerGrowSelfVal,
       .scalar (.int false 64 99)] st0 =
    .ok (.err ownerGrowRetTy 0) st0 := by
  let p := ownerGrowProgram
  let o := ExternOracle.never
  let st0 := ownerGrowStartState 0 7
  let ownerVal := ownerGrowOwnerVal
  let selfVal := ownerGrowSelfVal
  let capVal : Val := .scalar (.int false 64 99)
  let lenVal : Val := .scalar (.int false 64 7)
  let ctxVal : Val := .singlePtr ownerGrowCtxDesc .opaque
  let oldVal : Val := .opt (.manyPtr false Ty.u8) none
  let args := [ownerVal, selfVal, capVal]
  let penv := Env.ofParams ownerGrowFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hlookOwner : Env.lookup stEntry.env 0 = some ⟨0, ownerVal, .const⟩ := by
    simp [stEntry, penv, args, ownerGrowFunc, Env.ofParams, Env.lookup,
      ownerVal, selfVal, capVal]
  have hlookSelf : Env.lookup stEntry.env 1 = some ⟨1, selfVal, .const⟩ := by
    simp [stEntry, penv, args, ownerGrowFunc, Env.ofParams, Env.lookup,
      ownerVal, selfVal, capVal]
  have hlookCap : Env.lookup stEntry.env 2 = some ⟨2, capVal, .const⟩ := by
    simp [stEntry, penv, args, ownerGrowFunc, Env.ofParams, Env.lookup,
      ownerVal, selfVal, capVal]
  have hcalleeBase : runTask p o 95
      (.expr stEntry (.local s100 0 bufferOwnerTy)) =
      .ev (.ok ownerVal stEntry) :=
    runTask_expr_local p o 94 stEntry s100 0 bufferOwnerTy
      ⟨0, ownerVal, .const⟩ hlookOwner
  have hownerFields : lookupPair?
      [("ctx", ctxVal), ("grow", .fnPtr ownerGrowFieldFnTy 0),
       ("release", .fnPtr ownerGrowReleaseFnTy 0)] "grow" =
      some (.fnPtr ownerGrowFieldFnTy 0) := by simp [lookupPair?]
  have hcallee : runTask p o 96 (.expr stEntry ownerGrowCalleeExpr) =
      .ev (.ok (.fnPtr ownerGrowFieldFnTy 0) stEntry) := by
    unfold ownerGrowCalleeExpr
    apply og_runTask_expr_field_struct p o 95 stEntry stEntry s100
      ownerGrowFieldFnTy (.local s100 0 bufferOwnerTy) "grow" bufferOwnerTy
      [("ctx", ctxVal), ("grow", .fnPtr ownerGrowFieldFnTy 0),
       ("release", .fnPtr ownerGrowReleaseFnTy 0)]
    · simpa [ownerVal, ownerGrowOwnerVal, ctxVal] using hcalleeBase
    · exact hownerFields
  have hctxBase : runTask p o 94
      (.expr stEntry (.local s100 0 bufferOwnerTy)) =
      .ev (.ok ownerVal stEntry) :=
    runTask_expr_local p o 93 stEntry s100 0 bufferOwnerTy
      ⟨0, ownerVal, .const⟩ hlookOwner
  have hctxFind : lookupPair?
      [("ctx", ctxVal), ("grow", .fnPtr ownerGrowFieldFnTy 0),
       ("release", .fnPtr ownerGrowReleaseFnTy 0)] "ctx" =
      some ctxVal := by simp [lookupPair?]
  have hctx : runTask p o 95
      (.expr stEntry
        (.field s100 ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx")) =
      .ev (.ok ctxVal stEntry) := by
    apply og_runTask_expr_field_struct p o 94 stEntry stEntry s100
      ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx" bufferOwnerTy
    · simpa [ownerVal, ownerGrowOwnerVal, ctxVal] using hctxBase
    · exact hctxFind
  have hselfBase93 : runTask p o 93
      (.expr stEntry (.local s100 1 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 1 (.ptr false bufferTy)
      ⟨1, selfVal, .const⟩ hlookSelf
  have hheapRead := ownerGrow_read_heap 0 7 (by decide)
  have hheap : runTask p o 94
      (.expr stEntry
        (.field s100 ownerGrowOldTy
          (.local s100 1 (.ptr false bufferTy)) "heap")) =
      .ev (.ok oldVal stEntry) := by
    have hread' : readPtrField? p ownerGrowSelfDesc bufferTy "heap"
        stEntry.heap = .ok oldVal := by
      simpa [p, ownerGrowProgram, stEntry, st0, ownerGrowStartState,
        ownerGrowSelfVal, ownerGrowSelfDesc, oldVal] using hheapRead
    exact og_runTask_expr_field_ptr p o 93 stEntry stEntry s100
      ownerGrowOldTy (.local s100 1 (.ptr false bufferTy)) "heap"
      ownerGrowSelfDesc bufferTy oldVal hselfBase93 hread'
  have hselfBase92 : runTask p o 92
      (.expr stEntry (.local s100 1 (.ptr false bufferTy))) =
      .ev (.ok selfVal stEntry) :=
    runTask_expr_local p o 91 stEntry s100 1 (.ptr false bufferTy)
      ⟨1, selfVal, .const⟩ hlookSelf
  have hlenRead := ownerGrow_read_len 0 7 (by decide)
  have hlen : runTask p o 93
      (.expr stEntry
        (.field s100 Ty.usize
          (.local s100 1 (.ptr false bufferTy)) "len")) =
      .ev (.ok lenVal stEntry) := by
    have hread' : readPtrField? p ownerGrowSelfDesc bufferTy "len"
        stEntry.heap = .ok lenVal := by
      simpa [p, ownerGrowProgram, stEntry, st0, ownerGrowStartState,
        ownerGrowSelfVal, ownerGrowSelfDesc, lenVal] using hlenRead
    exact og_runTask_expr_field_ptr p o 92 stEntry stEntry s100 Ty.usize
      (.local s100 1 (.ptr false bufferTy)) "len" ownerGrowSelfDesc bufferTy
      lenVal hselfBase92 hread'
  have hcap : runTask p o 92
      (.expr stEntry (.local s100 2 Ty.usize)) =
      .ev (.ok capVal stEntry) :=
    runTask_expr_local p o 91 stEntry s100 2 Ty.usize
      ⟨2, capVal, .const⟩ hlookCap
  have hargsNil : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 91 stEntry
  have hargsCap : runTask p o 93
      (.args stEntry [.local s100 2 Ty.usize]) =
      .evArgs (.ok [capVal] stEntry) := by
    have h := runTask_args_cons p o 92 stEntry (.local s100 2 Ty.usize) []
      capVal stEntry [] stEntry hcap (by simpa using hargsNil)
    simpa using h
  have hargsLen : runTask p o 94
      (.args stEntry
        [.field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
         .local s100 2 Ty.usize]) =
      .evArgs (.ok [lenVal, capVal] stEntry) := by
    have h := runTask_args_cons p o 93 stEntry
      (.field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len")
      [.local s100 2 Ty.usize] lenVal stEntry [capVal] stEntry
      hlen (by simpa using hargsCap)
    simpa using h
  have hargsHeap : runTask p o 95
      (.args stEntry
        [.field s100 ownerGrowOldTy
           (.local s100 1 (.ptr false bufferTy)) "heap",
         .field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
         .local s100 2 Ty.usize]) =
      .evArgs (.ok [oldVal, lenVal, capVal] stEntry) := by
    have h := runTask_args_cons p o 94 stEntry
      (.field s100 ownerGrowOldTy
        (.local s100 1 (.ptr false bufferTy)) "heap")
      [.field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
       .local s100 2 Ty.usize]
      oldVal stEntry [lenVal, capVal] stEntry
      hheap (by simpa using hargsLen)
    simpa using h
  have hargsAll : runTask p o 96 (.args stEntry ownerGrowCallArgs) =
      .evArgs (.ok [ctxVal, oldVal, lenVal, capVal] stEntry) := by
    unfold ownerGrowCallArgs
    have h := runTask_args_cons p o 95 stEntry
      (.field s100 ownerGrowCtxTy (.local s100 0 bufferOwnerTy) "ctx")
      [.field s100 ownerGrowOldTy
         (.local s100 1 (.ptr false bufferTy)) "heap",
       .field s100 Ty.usize (.local s100 1 (.ptr false bufferTy)) "len",
       .local s100 2 Ty.usize]
      ctxVal stEntry [oldVal, lenVal, capVal] stEntry
      (by simpa [ctxVal] using hctx) (by simpa using hargsHeap)
    simpa using h
  have hgrowFunc : p.func? 0 = some ownerGrowImplFunc := by
    simp [p, ownerGrowProgram, Program.func?, ownerGrowImplFunc]
  let growArgs : List Val := [ctxVal, oldVal, lenVal, capVal]
  let growEnv := Env.ofParams ownerGrowImplFunc.params growArgs
  let stGrow : State := { stEntry with env := growEnv, defers := [] }
  have hlookGrowOld : Env.lookup stGrow.env 1 = some ⟨1, oldVal, .const⟩ := by
    simp [stGrow, growEnv, growArgs, ownerGrowImplFunc, Env.ofParams,
      Env.lookup, ctxVal, oldVal, lenVal, capVal]
  have hgrowLocal : runTask p o 93
      (.expr stGrow (.local s100 1 ownerGrowOldTy)) =
      .ev (.ok oldVal stGrow) :=
    runTask_expr_local p o 92 stGrow s100 1 ownerGrowOldTy
      ⟨1, oldVal, .const⟩ hlookGrowOld
  have hgrowRet : runTask p o 94
      (.stmt stGrow (.ret s100 (.local s100 1 ownerGrowOldTy))) =
      .ex (.returned oldVal stGrow) :=
    runTask_stmt_ret p o 93 stGrow s100 _ oldVal stGrow hgrowLocal
  have hgrowBlock : runTask p o 95
      (.stmt stGrow
        (Stmt.block ownerGrowImplFunc.span ownerGrowImplFunc.body)) =
      .ex (.returned oldVal stGrow) := by
    have hb : runTask p o 94
        (.stmt { stGrow with defers := [] } ownerGrowImplFunc.body) =
        .ex (.returned oldVal stGrow) := by
      simpa [ownerGrowImplFunc] using hgrowRet
    have hdef : stGrow.defers = [] := rfl
    simpa [stGrow] using runTask_stmt_block_returned p o 93 stGrow
      ownerGrowImplFunc.span ownerGrowImplFunc.body oldVal stGrow hb hdef
  have hgrowLen : growArgs.length = ownerGrowImplFunc.params.length := rfl
  have hgrowTy : oldVal.hasTy ownerGrowImplFunc.ret = true := by
    simp [oldVal, ownerGrowImplFunc, ownerGrowOldTy, Val.hasTy, Val.ty?,
      ty_beq_self]
  have hgrowCallRun : runTask p o 96 (.call 0 growArgs stEntry) =
      .run (.ok oldVal stEntry) := by
    have h := runTask_call_returned p o 95 0 growArgs stEntry
      ownerGrowImplFunc oldVal stGrow hgrowFunc hgrowLen
      (by simpa [stGrow] using hgrowBlock) hgrowTy
    have hfinal : ({ stGrow with env := stEntry.env, defers := stEntry.defers } : State)
        = stEntry := by
      simp [stGrow, stEntry]
    simpa [hfinal] using h
  have hgrowAsRun : (runTask p o 96 (.call 0 growArgs stEntry)).asRun =
      .ok oldVal stEntry := by
    rw [hgrowCallRun]
    simp [TaskRes.asRun]
  have hcallIndirect : runTask p o 97 (.expr stEntry ownerGrowCallExpr) =
      .ev (.ok oldVal stEntry) := by
    unfold ownerGrowCallExpr
    apply og_runTask_expr_callIndirect p o 96 stEntry stEntry stEntry stEntry
      s100 ownerGrowOldTy ownerGrowCalleeExpr ownerGrowCallArgs
      ownerGrowFieldFnTy 0 growArgs oldVal
    · exact hcallee
    · exact hargsAll
    · exact hgrowAsRun
  have herrExpr : runTask p o 96
      (.expr stEntry (.errLit s100 ownerGrowRetTy 0)) =
      .ev (.ok (.err ownerGrowRetTy 0) stEntry) :=
    og_runTask_expr_errLit p o 95 stEntry s100 ownerGrowRetTy 0
  have hretErr : runTask p o 97
      (.stmt stEntry (.ret s100 (.errLit s100 ownerGrowRetTy 0))) =
      .ex (.returned (.err ownerGrowRetTy 0) stEntry) :=
    runTask_stmt_ret p o 96 stEntry s100 _ (.err ownerGrowRetTy 0)
      stEntry herrExpr
  have hifOpt : runTask p o 98
      (.stmt stEntry ownerGrowFunc.body) =
      .ex (.returned (.err ownerGrowRetTy 0) stEntry) := by
    have hscrut : runTask p o 97 (.expr stEntry ownerGrowCallExpr) =
        .ev (.ok (.opt (.manyPtr false Ty.u8) none) stEntry) :=
      hcallIndirect
    have h := og_runTask_stmt_ifOpt_none p o 97 stEntry stEntry s100
      ownerGrowCallExpr 3
      (.ret s100 (.local s100 3 (.manyPtr false Ty.u8)))
      (.ret s100 (.errLit s100 ownerGrowRetTy 0))
      (.manyPtr false Ty.u8) (.ex (.returned (.err ownerGrowRetTy 0) stEntry))
      hscrut hretErr
    simpa [ownerGrowFunc, oldVal] using h
  have hblock : runTask p o 99
      (.stmt stEntry
        (Stmt.block ownerGrowFunc.span ownerGrowFunc.body)) =
      .ex (.returned (.err ownerGrowRetTy 0) stEntry) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } ownerGrowFunc.body) =
        .ex (.returned (.err ownerGrowRetTy 0) stEntry) := by
      simpa [stEntry] using hifOpt
    have hdef : stEntry.defers = [] := rfl
    have h := runTask_stmt_block_returned p o 97 stEntry
      ownerGrowFunc.span ownerGrowFunc.body (.err ownerGrowRetTy 0)
      stEntry hb hdef
    simpa [stEntry] using h
  have hfunc : p.func? 1 = some ownerGrowFunc := by
    simp [p, ownerGrowProgram, Program.func?, ownerGrowFunc, ownerGrowImplFunc]
  have hlen : args.length = ownerGrowFunc.params.length := rfl
  have hty : (.err ownerGrowRetTy 0 : Val).hasTy ownerGrowFunc.ret = true := by
    simp [ownerGrowFunc, ownerGrowRetTy, Val.hasTy, Val.ty?, ty_beq_self]
  have hcallRun : runTask p o 100 (.call 1 args st0) =
      .run (.ok (.err ownerGrowRetTy 0) st0) := by
    have h := runTask_call_returned p o 99 1 args st0 ownerGrowFunc
      (.err ownerGrowRetTy 0) stEntry hfunc hlen
      (by simpa [stEntry] using hblock) hty
    simpa [stEntry, st0, ownerGrowStartState] using h
  have hcall : call p o 100 1 args st0 =
      .ok (.err ownerGrowRetTy 0) st0 := by
    simp only [call]
    rw [hcallRun]
    simp [TaskRes.asRun, stEntry, st0, ownerGrowStartState]
  simpa [p, o, st0, args, ownerVal, selfVal, capVal,
    ownerGrowOwnerVal, ownerGrowSelfVal] using hcall

theorem witness_ownerGrow_success :
    call ownerGrowProgram ExternOracle.never 100 1
      [ownerGrowOwnerVal, ownerGrowSelfVal,
       .scalar (.int false 64 99)]
      (ownerGrowStartState ownerGrowOldSlot 7) =
    .ok (.ok ownerGrowRetTy (.manyPtr ownerGrowOldDesc Ty.u8))
      (ownerGrowStartState ownerGrowOldSlot 7) :=
  ownerGrow_success_denotation

theorem witness_ownerGrow_error :
    call ownerGrowProgram ExternOracle.never 100 1
      [ownerGrowOwnerVal, ownerGrowSelfVal,
       .scalar (.int false 64 99)]
      (ownerGrowStartState 0 7) =
    .ok (.err ownerGrowRetTy 0) (ownerGrowStartState 0 7) :=
  ownerGrow_error_denotation

theorem ownerGrow_program_wf : ownerGrowProgram.wf = true := by
  decide

#print axioms ownerGrowPins_count
#print axioms ownerGrowPins_digests
#print axioms ownerGrow_program_wf
#print axioms ownerGrow_success_denotation
#print axioms ownerGrow_error_denotation
#print axioms witness_ownerGrow_success
#print axioms witness_ownerGrow_error

end Zjson.Theory.ZigSubset.SourceClosure
