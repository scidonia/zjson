/-
The source denotation of the shipped `Parser.fail` and `Parser.failDepth`
slices (`python/src/zigolean_fused_ext.zig:212-220`): the source encoder
produces `failFunc` and `failDepthFunc` from the exact slice, and the programs
write the whole `Refusal` record through the `self: *Parser` parameter using the
externally supplied plain-struct field layouts (`parserErrorLayout`), then
return the `error.Refused` error value at the `ScanError` type.

The layouts follow declaration order with natural scalar alignment for the
plain `Refusal` and `Parser` records; they are model facts like the pinned
`LoadsError` C layout, not derived from the Zig declaration. The error value is
carried at Z0's finite error-union type with a unit payload because Z0 has no
standalone error-set type.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

/-- A byte-range field write on one heap allocation: the low bytes of `v` are
written little-endian at `[base, base + n)` and initialized. -/
def parserHeapWrite (h : Heap) (id : Nat) (base v n : Nat) : Heap :=
  match h.lookup id with
  | none => h
  | some a =>
      h.setAlloc id
        { a with
          bytes := fun j =>
            if j < base + n ∧ base ≤ j then
              UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
            else a.bytes j
          init := fun j =>
            if j < base + n ∧ base ≤ j then true else a.init j }

/-- The uninitialized 72-byte `Parser` allocation at identity 0. -/
def parserStartHeap : Heap :=
  Heap.empty.setAlloc 0 (Alloc.empty 72)

/-- The `*Parser` argument descriptor: a writable single pointer at byte
offset 0 of allocation 0. -/
def parserPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

/-- The final heap after writing the `Refusal` record at `Parser.refusal`
offset 40: `reason` at 40, `offset` at 48, `depth` at 56 (0 or 1). -/
def parserFailHeap (depth reason offset : Nat) : Heap :=
  parserHeapWrite (parserHeapWrite (parserHeapWrite parserStartHeap 0 40 reason 4) 0 48 offset 8)
    0 56 depth 1

/-- The theorem starts from a synthetic caller state whose heap holds the
72-byte `Parser` allocation at identity 0; the functions allocate nothing. -/
def parserStartState : State :=
  { initialState with heap := parserStartHeap }

private theorem parserStartHeap_lookup :
    parserStartHeap.lookup 0 = some (Alloc.empty 72) := by
  simp [parserStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem heapWrite_lookup_some (h : Heap) (id : Nat)
    (base v n : Nat) (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (parserHeapWrite h id base v n).lookup id = some a' ∧
      a'.extent = a.extent := by
  let a' : Alloc :=
    { a with
      bytes := fun j =>
        if j < base + n ∧ base ≤ j then
          UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
        else a.bytes j
      init := fun j =>
        if j < base + n ∧ base ≤ j then true else a.init j }
  simp only [Heap.lookup] at hlook
  refine ⟨a', ?_, rfl⟩
  simp [parserHeapWrite, hlook, a', Heap.setAlloc, Heap.lookup]

private theorem writeVal_cInt (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 32)
    (hbound : base + 4 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false }
        Ty.cInt h 0 (.scalar (.int true 32 val)) =
      .ok (parserHeapWrite h 0 base val 4) := by
  have hmax : val ≤ 2 ^ 32 - 1 := by omega
  have hbytes : Ty.cInt.byteSize? = some 4 := rfl
  have hcore : (Zjson.Core.Ty.u32).bytes = 4 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hmax]
  simp only [hcore, if_true]
  have hwrite :
      Ptr.write?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h 0 base val 4 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h 0 a hlook base val 4 0 (by omega)]
  simp [parserHeapWrite, hlook]

private theorem writeVal_u64 (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (parserHeapWrite h 0 base val 8) := by
  have hmax : val ≤ 2 ^ 64 - 1 := by omega
  have hbytes : Ty.u64.byteSize? = some 8 := rfl
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := 0, offset := base, elem := .u64, isConst := false,
          many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hmax]
  simp only [hcore, if_true]
  have hwrite :
      Ptr.write?
        { alloc := 0, offset := base, elem := .u64, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h 0 base val 8 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h 0 a hlook base val 8 0 (by omega)]
  simp [parserHeapWrite, hlook]

private theorem writeVal_bool (h : Heap) (base : Nat) (a : Alloc) (b : Bool)
    (hlook : h.lookup 0 = some a)
    (hbound : base + 1 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .bool, isConst := false,
          many := false }
        .bool h 0 (.scalar (.bool b)) =
      .ok (parserHeapWrite h 0 base (if b then 1 else 0) 1) := by
  have hbytes : (Ty.byteSize? .bool) = some 1 := rfl
  have hcore : (Zjson.Core.Ty.bool).bytes = 1 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := 0, offset := base, elem := .bool, isConst := false,
          many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  cases b with
  | false =>
      unfold PtrOps.writeVal?
      simp only [hbytes, Val.asNat?, Ty.maxValue?, hcore,
        Bool.false_eq_true, if_false, if_true]
      have hwrite :
          Ptr.write?
            { alloc := 0, offset := base, elem := .bool, isConst := false,
              many := false } h 0 0 =
            .ok (Ptr.storeLoop h 0 base 0 1 0) := by
        simp [Ptr.write?, hfault, hcore]
      rw [hwrite]
      rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h 0 a hlook base 0 1 0 (by omega)]
      simp [parserHeapWrite, hlook]
  | true =>
      unfold PtrOps.writeVal?
      simp only [hbytes, Val.asNat?, Ty.maxValue?, hcore,
        if_true]
      have hwrite :
          Ptr.write?
            { alloc := 0, offset := base, elem := .bool, isConst := false,
              many := false } h 0 1 =
            .ok (Ptr.storeLoop h 0 base 1 1 0) := by
        simp [Ptr.write?, hfault, hcore]
      rw [hwrite]
      rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h 0 a hlook base 1 1 0 (by omega)]
      simp [parserHeapWrite, hlook]

private theorem storePtrField_refusal (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 72)
    (reason offset : Nat) (depth : Bool)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    storePtrField? fusedErrorProgram parserPtr parserTy "refusal"
        (.strct refusalTy
          [("reason", .scalar (.int true 32 reason)),
           ("offset", .scalar (.int false 64 offset)),
           ("depth", .scalar (.bool depth))]) h =
      .ok (parserHeapWrite (parserHeapWrite (parserHeapWrite h 0 40 reason 4) 0 48 offset 8)
        0 56 (if depth then 1 else 0) 1) := by
  have h1look : h.lookup 0 = some a := hlook
  have hbound1 : 40 + 4 ≤ a.extent := by omega
  have hw1 := writeVal_cInt h 40 reason a hlook hr hbound1
  obtain ⟨a1, hlook1, hext1⟩ :=
    heapWrite_lookup_some h 0 40 reason 4 a hlook
  have hbound2 : 48 + 8 ≤ a1.extent := by omega
  have hw2 := writeVal_u64 (parserHeapWrite h 0 40 reason 4) 48 offset a1 hlook1 ho hbound2
  obtain ⟨a2, hlook2, hext2⟩ :=
    heapWrite_lookup_some (parserHeapWrite h 0 40 reason 4) 0 48 offset 8 a1 hlook1
  have hbound3 : 56 + 1 ≤ a2.extent := by omega
  have hw3 := writeVal_bool
    (parserHeapWrite (parserHeapWrite h 0 40 reason 4) 0 48 offset 8) 56 a2 depth hlook2 hbound3
  simp [storePtrField?, writeStructFields?, fusedErrorProgram, parserErrorLayout,
    parserLayoutEntry, refusalLayoutEntry, parserTy, refusalTy, parserPtr,
    LayoutTable.lookup, lookupPair?, Ty.toCoreTy?, Ty.byteSize?, Ty.maxValue?,
    Ty.cInt, Ty.u64, Val.field?, ty_beq_self]
  rw [hw1]
  simp only [liftAccessExcept]
  rw [hw2]
  simp only [liftAccessExcept]
  rw [hw3]

/-! ## RunTask unfolding helpers -/

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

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

private theorem runTask_expr_boolLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (b : Bool) :
    runTask p o (fuel + 1) (.expr st (.boolLit s b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  rw [runTask.eq_def]

private theorem runTask_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s ty name)) =
      .ev (.ok (.err ty name) st) := by
  rw [runTask.eq_def]

/-! ## `Parser.fail` -/

theorem parserFail_program_denotation (reason offset : Nat)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call fusedErrorProgram ExternOracle.never 100 0
        [.singlePtr parserPtr parserTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        parserStartState = .ok v st ∧
      v = .err scanErrorTy refusedCode ∧
      st = { initialState with heap := parserFailHeap 0 reason offset } := by
  let p : Program := fusedErrorProgram
  let o : ExternOracle := ExternOracle.never
  let selfVal : Val := .singlePtr parserPtr parserTy
  let reasonVal : Val := .scalar (.int true 32 reason)
  let offsetVal : Val := .scalar (.int false 64 offset)
  let depthVal : Val := .scalar (.bool false)
  let args : List Val := [selfVal, reasonVal, offsetVal]
  let st0 : State := parserStartState
  let f : Func := failFunc
  let penv : Env := Env.ofParams f.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, selfVal, .const⟩, ⟨1, reasonVal, .const⟩, ⟨2, offsetVal, .const⟩] := by
    simp [penv, args, f, failFunc, selfVal, reasonVal, offsetVal, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, selfVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, reasonVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook2 : Env.lookup penv 2 = some ⟨2, offsetVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook0' : ∀ (h : Heap), Env.lookup { stEntry with heap := h }.env 0 =
      some ⟨0, selfVal, .const⟩ := by
    intro h; simpa [stEntry] using hlook0
  -- Body: store refusal at fuel 97, return error at 97, seq at 98.
  have hbase : runTask p o 96
      (.expr stEntry (.local s100 0 parserPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    runTask_expr_local p o 95 stEntry s100 0 parserPtrTy
      ⟨0, selfVal, .const⟩ (by simpa [stEntry, penv, f, failFunc] using hlook0)
  have hReasonExpr : runTask p o 94
      (.expr stEntry (.local s100 1 Ty.cInt)) =
      .ev (.ok reasonVal stEntry) :=
    runTask_expr_local p o 93 stEntry s100 1 Ty.cInt
      ⟨1, reasonVal, .const⟩ (by simpa [stEntry, penv, f, failFunc] using hlook1)
  have hOffsetExpr : runTask p o 93
      (.expr stEntry (.local s100 2 Ty.u64)) =
      .ev (.ok offsetVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 2 Ty.u64
      ⟨2, offsetVal, .const⟩ (by simpa [stEntry, penv, f, failFunc] using hlook2)
  have hDepthExpr : runTask p o 92
      (.expr stEntry (.boolLit s100 false)) =
      .ev (.ok depthVal stEntry) := by
    simpa [depthVal] using runTask_expr_boolLit p o 91 stEntry s100 false
  have hArgsNil : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 91 stEntry
  have hArgsDepth : runTask p o 93
      (.args stEntry [.boolLit s100 false]) =
      .evArgs (.ok [depthVal] stEntry) :=
    runTask_args_cons p o 92 stEntry (.boolLit s100 false) [] depthVal
      stEntry [] stEntry hDepthExpr hArgsNil
  have hArgsOffset : runTask p o 94
      (.args stEntry [.local s100 2 Ty.u64, .boolLit s100 false]) =
      .evArgs (.ok [offsetVal, depthVal] stEntry) :=
    runTask_args_cons p o 93 stEntry (.local s100 2 Ty.u64)
      [.boolLit s100 false] offsetVal stEntry [depthVal] stEntry
      hOffsetExpr hArgsDepth
  have hArgsAll : runTask p o 95
      (.args stEntry
        [.local s100 1 Ty.cInt, .local s100 2 Ty.u64, .boolLit s100 false]) =
      .evArgs (.ok [reasonVal, offsetVal, depthVal] stEntry) :=
    runTask_args_cons p o 94 stEntry (.local s100 1 Ty.cInt)
      [.local s100 2 Ty.u64, .boolLit s100 false] reasonVal stEntry
      [offsetVal, depthVal] stEntry hReasonExpr hArgsOffset
  let refusalVal : Val :=
    .strct refusalTy
      [("reason", reasonVal), ("offset", offsetVal), ("depth", depthVal)]
  have hStruct : runTask p o 96
      (.expr stEntry
        (.structLit s100 refusalTy
          [("reason", .local s100 1 Ty.cInt),
           ("offset", .local s100 2 Ty.u64),
           ("depth", .boolLit s100 false)])) =
      .ev (.ok refusalVal stEntry) := by
    have h := runTask_expr_structLit p o 95 stEntry s100 refusalTy
      [("reason", .local s100 1 Ty.cInt),
       ("offset", .local s100 2 Ty.u64),
       ("depth", .boolLit s100 false)]
      [reasonVal, offsetVal, depthVal] stEntry hArgsAll
    simpa [refusalVal] using h
  have hStoreResult : storePtrField? p parserPtr parserTy "refusal"
      refusalVal stEntry.heap =
      .ok (parserFailHeap 0 reason offset) := by
    have hlookHeap : stEntry.heap.lookup 0 = some (Alloc.empty 72) := by
      simpa [stEntry, st0, parserStartState] using parserStartHeap_lookup
    have hstore := storePtrField_refusal stEntry.heap (Alloc.empty 72)
      hlookHeap rfl reason offset false hr ho
    simpa [p, parserFailHeap, refusalVal, reasonVal, offsetVal, depthVal,
      stEntry, st0, parserStartState, initialState] using hstore
  let st1 : State := { stEntry with heap := parserFailHeap 0 reason offset }
  have hStoreStmt : runTask p o 97
      (.stmt stEntry
        (.storeField s100 (.local s100 0 parserPtrTy) "refusal"
          (.structLit s100 refusalTy
            [("reason", .local s100 1 Ty.cInt),
             ("offset", .local s100 2 Ty.u64),
             ("depth", .boolLit s100 false)]))) =
      .ex (.normal st1) :=
    runTask_stmt_storeField_ptr p o 96 stEntry s100 0 parserPtrTy "refusal"
      (.structLit s100 refusalTy
        [("reason", .local s100 1 Ty.cInt),
         ("offset", .local s100 2 Ty.u64),
         ("depth", .boolLit s100 false)])
      parserPtr parserTy refusalVal stEntry stEntry
      ⟨0, selfVal, .const⟩ _ hbase hStruct
      (by simpa [stEntry, penv, f, failFunc] using hlook0) hStoreResult
  have hErrExpr : runTask p o 96
      (.expr st1 (.errLit s100 scanErrorTy refusedCode)) =
      .ev (.ok (.err scanErrorTy refusedCode) st1) :=
    runTask_expr_errLit p o 95 st1 s100 scanErrorTy refusedCode
  have hRetStmt : runTask p o 97
      (.stmt st1 (.ret s100 (.errLit s100 scanErrorTy refusedCode))) =
      .ex (.returned (.err scanErrorTy refusedCode) st1) :=
    runTask_stmt_ret p o 96 st1 s100 (.errLit s100 scanErrorTy refusedCode)
      (.err scanErrorTy refusedCode) st1 hErrExpr
  have hBody : runTask p o 98
      (.stmt stEntry
        (.seq s100
          (.storeField s100 (.local s100 0 parserPtrTy) "refusal"
            (.structLit s100 refusalTy
              [("reason", .local s100 1 Ty.cInt),
               ("offset", .local s100 2 Ty.u64),
               ("depth", .boolLit s100 false)]))
          (.ret s100 (.errLit s100 scanErrorTy refusedCode)))) =
      .ex (.returned (.err scanErrorTy refusedCode) st1) :=
    runTask_stmt_seq p o 97 stEntry s100 _ _ st1 _
      hStoreStmt hRetStmt
  have hdefers1 : st1.defers = [] := by simp [st1, stEntry, st0, parserStartState, initialState]
  have hBlock : runTask p o 99
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.err scanErrorTy refusedCode) st1) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.err scanErrorTy refusedCode) st1) := by
      simpa [f, failFunc] using hBody
    have h := runTask_stmt_block_returned p o 97 stEntry f.span f.body
      (.err scanErrorTy refusedCode) st1 hb hdefers1
    simpa [stEntry] using h
  have hlen : args.length = f.params.length := by
    simp [args, f, failFunc]
  have hty : (.err scanErrorTy refusedCode : Val).hasTy f.ret = true := by
    simp [f, failFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun : runTask p o 100 (.call 0 args st0) =
      .run (.ok (.err scanErrorTy refusedCode)
        { st1 with env := st0.env, defers := st0.defers }) := by
    have hfunc : p.func? 0 = some f := by
      simp [p, fusedErrorProgram, f, failFunc, failDepthFunc, Program.func?]
    have hBlock' : runTask p o 99
        (.stmt { st0 with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) =
        .ex (.returned (.err scanErrorTy refusedCode) st1) := by
      simpa [stEntry, penv] using hBlock
    exact runTask_call_returned p o 99 0 args st0 f
      (.err scanErrorTy refusedCode) st1 hfunc hlen hBlock' hty
  have hCall : call fusedErrorProgram ExternOracle.never 100 0 args
      parserStartState = .ok (.err scanErrorTy refusedCode)
        { st1 with env := st0.env, defers := st0.defers } := by
    simp only [call]
    rw [show fusedErrorProgram = p from rfl, show ExternOracle.never = o from rfl]
    rw [hCallRun]
    rfl
  have hfinal : { st1 with env := st0.env, defers := st0.defers } =
      { initialState with heap := parserFailHeap 0 reason offset } := by
    simp [st1, stEntry, st0, parserStartState, initialState]
  refine ⟨.err scanErrorTy refusedCode, _, ?_, rfl, hfinal⟩
  simpa [args, selfVal, reasonVal, offsetVal] using hCall

/-! ## `Parser.failDepth` -/

theorem parserFailDepth_program_denotation (offset : Nat)
    (ho : offset < 2 ^ 64) :
    ∃ v st, call fusedErrorProgram ExternOracle.never 100 1
        [.singlePtr parserPtr parserTy,
         .scalar (.int false 64 offset)]
        parserStartState = .ok v st ∧
      v = .err scanErrorTy refusedCode ∧
      st = { initialState with heap := parserFailHeap 1 18 offset } := by
  let p : Program := fusedErrorProgram
  let o : ExternOracle := ExternOracle.never
  let selfVal : Val := .singlePtr parserPtr parserTy
  let reasonVal : Val := .scalar (.int true 32 18)
  let offsetVal : Val := .scalar (.int false 64 offset)
  let depthVal : Val := .scalar (.bool true)
  let args : List Val := [selfVal, offsetVal]
  let st0 : State := parserStartState
  let f : Func := failDepthFunc
  let penv : Env := Env.ofParams f.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, selfVal, .const⟩, ⟨1, offsetVal, .const⟩] := by
    simp [penv, args, f, failDepthFunc, selfVal, offsetVal, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, selfVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, offsetVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hfindGlobal : p.globals.find? (fun d => d.name == "reason_depth_exceeded") =
      some reasonDepthGlobal := by
    simp [p, fusedErrorProgram, fusedErrorGlobals, reasonDepthGlobal]
  have hglobalVal : Val.ofIntAt? reasonDepthGlobal.ty reasonDepthGlobal.value =
      some reasonVal := by
    simp [reasonDepthGlobal, reasonVal, Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt]
  have hReasonExpr : runTask p o 94
      (.expr stEntry
        (.comptimeConst s100 Ty.cInt "reason_depth_exceeded")) =
      .ev (.ok reasonVal stEntry) := by
    have h := comptimeConst_eval_global p o 93 stEntry s100 Ty.cInt
      "reason_depth_exceeded" reasonDepthGlobal reasonVal
      hfindGlobal rfl hglobalVal
    simpa [p, reasonDepthGlobal] using h
  have hOffsetExpr : runTask p o 93
      (.expr stEntry (.local s100 1 Ty.u64)) =
      .ev (.ok offsetVal stEntry) :=
    runTask_expr_local p o 92 stEntry s100 1 Ty.u64
      ⟨1, offsetVal, .const⟩ (by simpa [stEntry, penv, f, failDepthFunc] using hlook1)
  have hDepthExpr : runTask p o 92
      (.expr stEntry (.boolLit s100 true)) =
      .ev (.ok depthVal stEntry) := by
    simpa [depthVal] using runTask_expr_boolLit p o 91 stEntry s100 true
  have hArgsNil : runTask p o 92 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 91 stEntry
  have hArgsDepth : runTask p o 93
      (.args stEntry [.boolLit s100 true]) =
      .evArgs (.ok [depthVal] stEntry) :=
    runTask_args_cons p o 92 stEntry (.boolLit s100 true) [] depthVal
      stEntry [] stEntry hDepthExpr hArgsNil
  have hArgsOffset : runTask p o 94
      (.args stEntry [.local s100 1 Ty.u64, .boolLit s100 true]) =
      .evArgs (.ok [offsetVal, depthVal] stEntry) :=
    runTask_args_cons p o 93 stEntry (.local s100 1 Ty.u64)
      [.boolLit s100 true] offsetVal stEntry [depthVal] stEntry
      hOffsetExpr hArgsDepth
  have hArgsAll : runTask p o 95
      (.args stEntry
        [.comptimeConst s100 Ty.cInt "reason_depth_exceeded",
         .local s100 1 Ty.u64, .boolLit s100 true]) =
      .evArgs (.ok [reasonVal, offsetVal, depthVal] stEntry) :=
    runTask_args_cons p o 94 stEntry
      (.comptimeConst s100 Ty.cInt "reason_depth_exceeded")
      [.local s100 1 Ty.u64, .boolLit s100 true] reasonVal stEntry
      [offsetVal, depthVal] stEntry hReasonExpr hArgsOffset
  let refusalVal : Val :=
    .strct refusalTy
      [("reason", reasonVal), ("offset", offsetVal), ("depth", depthVal)]
  have hStruct : runTask p o 96
      (.expr stEntry
        (.structLit s100 refusalTy
          [("reason", .comptimeConst s100 Ty.cInt "reason_depth_exceeded"),
           ("offset", .local s100 1 Ty.u64),
           ("depth", .boolLit s100 true)])) =
      .ev (.ok refusalVal stEntry) := by
    have h := runTask_expr_structLit p o 95 stEntry s100 refusalTy
      [("reason", .comptimeConst s100 Ty.cInt "reason_depth_exceeded"),
       ("offset", .local s100 1 Ty.u64),
       ("depth", .boolLit s100 true)]
      [reasonVal, offsetVal, depthVal] stEntry hArgsAll
    simpa [refusalVal] using h
  have hbase : runTask p o 96
      (.expr stEntry (.local s100 0 parserPtrTy)) =
      .ev (.ok selfVal stEntry) :=
    runTask_expr_local p o 95 stEntry s100 0 parserPtrTy
      ⟨0, selfVal, .const⟩ (by simpa [stEntry, penv, f, failDepthFunc] using hlook0)
  have hStoreResult : storePtrField? p parserPtr parserTy "refusal"
      refusalVal stEntry.heap =
      .ok (parserFailHeap 1 18 offset) := by
    have hlookHeap : stEntry.heap.lookup 0 = some (Alloc.empty 72) := by
      simpa [stEntry, st0, parserStartState] using parserStartHeap_lookup
    have hstore := storePtrField_refusal stEntry.heap (Alloc.empty 72)
      hlookHeap rfl 18 offset true (by decide) ho
    simpa [p, parserFailHeap, refusalVal, reasonVal, offsetVal, depthVal,
      stEntry, st0, parserStartState, initialState] using hstore
  let st1 : State := { stEntry with heap := parserFailHeap 1 18 offset }
  have hStoreStmt : runTask p o 97
      (.stmt stEntry
        (.storeField s100 (.local s100 0 parserPtrTy) "refusal"
          (.structLit s100 refusalTy
            [("reason", .comptimeConst s100 Ty.cInt "reason_depth_exceeded"),
             ("offset", .local s100 1 Ty.u64),
             ("depth", .boolLit s100 true)]))) =
      .ex (.normal st1) :=
    runTask_stmt_storeField_ptr p o 96 stEntry s100 0 parserPtrTy "refusal"
      (.structLit s100 refusalTy
        [("reason", .comptimeConst s100 Ty.cInt "reason_depth_exceeded"),
         ("offset", .local s100 1 Ty.u64),
         ("depth", .boolLit s100 true)])
      parserPtr parserTy refusalVal stEntry stEntry
      ⟨0, selfVal, .const⟩ _ hbase hStruct
      (by simpa [stEntry, penv, f, failDepthFunc] using hlook0) hStoreResult
  have hErrExpr : runTask p o 96
      (.expr st1 (.errLit s100 scanErrorTy refusedCode)) =
      .ev (.ok (.err scanErrorTy refusedCode) st1) :=
    runTask_expr_errLit p o 95 st1 s100 scanErrorTy refusedCode
  have hRetStmt : runTask p o 97
      (.stmt st1 (.ret s100 (.errLit s100 scanErrorTy refusedCode))) =
      .ex (.returned (.err scanErrorTy refusedCode) st1) :=
    runTask_stmt_ret p o 96 st1 s100 (.errLit s100 scanErrorTy refusedCode)
      (.err scanErrorTy refusedCode) st1 hErrExpr
  have hBody : runTask p o 98
      (.stmt stEntry
        (.seq s100
          (.storeField s100 (.local s100 0 parserPtrTy) "refusal"
            (.structLit s100 refusalTy
              [("reason", .comptimeConst s100 Ty.cInt "reason_depth_exceeded"),
               ("offset", .local s100 1 Ty.u64),
               ("depth", .boolLit s100 true)]))
          (.ret s100 (.errLit s100 scanErrorTy refusedCode)))) =
      .ex (.returned (.err scanErrorTy refusedCode) st1) :=
    runTask_stmt_seq p o 97 stEntry s100 _ _ st1 _
      hStoreStmt hRetStmt
  have hdefers1 : st1.defers = [] := by simp [st1, stEntry, st0, parserStartState, initialState]
  have hBlock : runTask p o 99
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned (.err scanErrorTy refusedCode) st1) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned (.err scanErrorTy refusedCode) st1) := by
      simpa [f, failDepthFunc] using hBody
    have h := runTask_stmt_block_returned p o 97 stEntry f.span f.body
      (.err scanErrorTy refusedCode) st1 hb hdefers1
    simpa [stEntry] using h
  have hlen : args.length = f.params.length := by
    simp [args, f, failDepthFunc]
  have hty : (.err scanErrorTy refusedCode : Val).hasTy f.ret = true := by
    simp [f, failDepthFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun : runTask p o 100 (.call 1 args st0) =
      .run (.ok (.err scanErrorTy refusedCode)
        { st1 with env := st0.env, defers := st0.defers }) := by
    have hfunc : p.func? 1 = some f := by
      simp [p, fusedErrorProgram, f, failFunc, failDepthFunc, Program.func?]
    have hBlock' : runTask p o 99
        (.stmt { st0 with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) =
        .ex (.returned (.err scanErrorTy refusedCode) st1) := by
      simpa [stEntry, penv] using hBlock
    exact runTask_call_returned p o 99 1 args st0 f
      (.err scanErrorTy refusedCode) st1 hfunc hlen hBlock' hty
  have hCall : call fusedErrorProgram ExternOracle.never 100 1 args
      parserStartState = .ok (.err scanErrorTy refusedCode)
        { st1 with env := st0.env, defers := st0.defers } := by
    simp only [call]
    rw [show fusedErrorProgram = p from rfl, show ExternOracle.never = o from rfl]
    rw [hCallRun]
    rfl
  have hfinal : { st1 with env := st0.env, defers := st0.defers } =
      { initialState with heap := parserFailHeap 1 18 offset } := by
    simp [st1, stEntry, st0, parserStartState, initialState]
  refine ⟨.err scanErrorTy refusedCode, _, ?_, rfl, hfinal⟩
  simpa [args, selfVal, offsetVal] using hCall

theorem fusedError_program_wf : fusedErrorProgram.wf = true := by
  decide

#print axioms fusedError_program_wf
#print axioms parserFail_program_denotation
#print axioms parserFailDepth_program_denotation

end Zjson.Theory.ZigSubset.SourceClosure
