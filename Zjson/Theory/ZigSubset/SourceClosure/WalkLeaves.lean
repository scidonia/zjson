/-
The source denotation of the shipped `walk.zig` `walkInvalid`/`walkLimit`
slices (`python/src/zigolean_walk.zig:197-209`): the source encoder produces
`walkFileInvalidFunc` and `walkFileLimitFunc` from the exact slice, and the
programs write the three scalar fields of the `loads_error` record through a
`*loads_error` parameter using the offsets from the externally supplied x86-64
C layout fact (`walkFileLoadsErrorLayout`; the record declaration itself is
source-encoded), then return the walk status.

The layout is an externally supplied model fact consistent with, but not
derived from or pinned by, the unencoded comptime assertions at
`zigolean_walk.zig:109-114`; it is a model fact like the pinned `LoadsError` C
layout. The walk-level `isWs` slice is the same predicate as the fused and sink
slices and is denoted by `isWs_program_denotation`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

/-- The uninitialized 16-byte `loads_error` allocation at identity 0. -/
def walkFileStartHeap : Heap :=
  Heap.empty.setAlloc 0 (Alloc.empty 16)

/-- The `*loads_error` argument descriptor: a writable single pointer at byte
offset 0 of allocation 0. -/
def walkFilePtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

/-- The final heap after writing `result`, `reason`, and `offset` at their
pinned field offsets. -/
def walkFileHeap (result reason offset : Nat) : Heap :=
  heapWrite (heapWrite (heapWrite walkFileStartHeap 0 0 result 4) 0 4 reason 4)
    0 8 offset 8

/-- The theorem starts from a synthetic caller state whose heap already holds
the 16-byte `loads_error` allocation at identity 0. -/
def walkFileStartState : State :=
  { initialState with heap := walkFileStartHeap }

private theorem walkFileStartHeap_lookup :
    walkFileStartHeap.lookup 0 = some (Alloc.empty 16) := by
  simp [walkFileStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem walkFileHeapWrite_lookup_some (h : Heap) (id : Nat)
    (base v n : Nat) (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (heapWrite h id base v n).lookup id = some a' ∧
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
  simp [heapWrite, hlook, a', Heap.setAlloc, Heap.lookup]

private theorem walkWriteVal_cInt (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 32)
    (hbound : base + 4 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false }
        Ty.cInt h 0 (.scalar (.int true 32 val)) =
      .ok (heapWrite h 0 base val 4) := by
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
  simp [heapWrite, hlook]

private theorem walkWriteVal_u64 (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (heapWrite h 0 base val 8) := by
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
  simp [heapWrite, hlook]

private theorem walkFile_storePtrField_result (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 16) (val : Nat)
    (hval : val < 2 ^ 32) :
    storePtrField? walkFileProgram walkFilePtr walkFileLoadsErrorTy "result"
        (.scalar (.int true 32 val)) h =
      .ok (heapWrite h 0 0 val 4) := by
  have hbound : 0 + 4 ≤ a.extent := by omega
  have hw := walkWriteVal_cInt h 0 val a hlook hval hbound
  simp [storePtrField?, walkFileProgram, walkFileLoadsErrorLayout,
    walkFileLoadsErrorTy, walkFilePtr, LayoutTable.lookup, lookupPair?,
    Ty.cInt, Ty.toCoreTy?, Ty.byteSize?]
  rw [hw]
  rfl

private theorem walkFile_storePtrField_reason (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 16) (val : Nat)
    (hval : val < 2 ^ 32) :
    storePtrField? walkFileProgram walkFilePtr walkFileLoadsErrorTy "reason"
        (.scalar (.int true 32 val)) h =
      .ok (heapWrite h 0 4 val 4) := by
  have hbound : 4 + 4 ≤ a.extent := by omega
  have hw := walkWriteVal_cInt h 4 val a hlook hval hbound
  simp [storePtrField?, walkFileProgram, walkFileLoadsErrorLayout,
    walkFileLoadsErrorTy, walkFilePtr, LayoutTable.lookup, lookupPair?,
    Ty.cInt, Ty.toCoreTy?, Ty.byteSize?]
  rw [hw]
  rfl

private theorem walkFile_storePtrField_offset (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 16) (val : Nat)
    (hval : val < 2 ^ 64) :
    storePtrField? walkFileProgram walkFilePtr walkFileLoadsErrorTy "offset"
        (.scalar (.int false 64 val)) h =
      .ok (heapWrite h 0 8 val 8) := by
  have hbound : 8 + 8 ≤ a.extent := by omega
  have hw := walkWriteVal_u64 h 8 val a hlook hval hbound
  simp [storePtrField?, walkFileProgram, walkFileLoadsErrorLayout,
    walkFileLoadsErrorTy, walkFilePtr, LayoutTable.lookup, lookupPair?,
    Ty.u64, Ty.toCoreTy?, Ty.byteSize?]
  rw [hw]
  rfl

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

private theorem walkFile_spec (fid : Nat) (f : Func) (status : Nat)
    (g : GlobalDecl) (gname : String)
    (hfunc : walkFileProgram.func? fid = some f)
    (hparams : f.params =
      [⟨s100, 0, walkFileLoadsErrorPtrTy⟩,
       ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩])
    (hret : f.ret = Ty.cInt)
    (hbody : f.body =
      .seq s100
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt gname))
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt gname)))))
    (hfind : walkFileProgram.globals.find? (fun d => d.name == gname) = some g)
    (hgty : g.ty = Ty.cInt) (hval : g.value = status)
    (hstatus : status < 2 ^ 32)
    (reason offset : Nat) (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call walkFileProgram ExternOracle.never 100 fid
        [.singlePtr walkFilePtr walkFileLoadsErrorTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        walkFileStartState = .ok v st ∧
      v = .scalar (.int true 32 status) ∧
      st = { initialState with heap := walkFileHeap status reason offset } := by
  let p : Program := walkFileProgram
  let o : ExternOracle := ExternOracle.never
  let errVal : Val := .singlePtr walkFilePtr walkFileLoadsErrorTy
  let reasonVal : Val := .scalar (.int true 32 reason)
  let offsetVal : Val := .scalar (.int false 64 offset)
  let args : List Val := [errVal, reasonVal, offsetVal]
  let st0 : State := walkFileStartState
  let penv : Env := Env.ofParams f.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  let statusVal : Val := .scalar (.int true 32 status)
  have hpenv : penv =
      [⟨0, errVal, .const⟩, ⟨1, reasonVal, .const⟩, ⟨2, offsetVal, .const⟩] := by
    simp [penv, args, hparams, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, errVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, reasonVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook2 : Env.lookup penv 2 = some ⟨2, offsetVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook0' : ∀ (h : Heap), Env.lookup { stEntry with heap := h }.env 0 =
      some ⟨0, errVal, .const⟩ := by
    intro h; simpa [stEntry] using hlook0
  have hlook1' : ∀ (h : Heap), Env.lookup { stEntry with heap := h }.env 1 =
      some ⟨1, reasonVal, .const⟩ := by
    intro h; simpa [stEntry] using hlook1
  have hlook2' : ∀ (h : Heap), Env.lookup { stEntry with heap := h }.env 2 =
      some ⟨2, offsetVal, .const⟩ := by
    intro h; simpa [stEntry] using hlook2
  have hofInt : Val.ofIntAt? Ty.cInt status = some statusVal := by
    simp [statusVal, Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt, hstatus]
  have hglobal : ∀ (K : Nat) (st : State),
      runTask p o (K + 1) (.expr st (.comptimeConst s100 Ty.cInt gname)) =
        .ev (.ok statusVal st) := by
    intro K st
    exact comptimeConst_eval_global p o K st s100 Ty.cInt gname g statusVal
      hfind hgty (by rw [hgty, hval]; exact hofInt)
  have hbase0 : runTask p o 96
      (.expr stEntry (.local s100 0 walkFileLoadsErrorPtrTy)) =
      .ev (.ok errVal stEntry) :=
    runTask_expr_local p o 95 stEntry s100 0 walkFileLoadsErrorPtrTy
      ⟨0, errVal, .const⟩ (by simpa [stEntry, penv] using hlook0)
  have hrhs0 : runTask p o 96
      (.expr stEntry (.comptimeConst s100 Ty.cInt gname)) =
      .ev (.ok statusVal stEntry) :=
    hglobal 95 stEntry
  have hstore0 : storePtrField? p walkFilePtr walkFileLoadsErrorTy "result"
      statusVal stEntry.heap = .ok (heapWrite stEntry.heap 0 0 status 4) := by
    have hlook : stEntry.heap.lookup 0 = some (Alloc.empty 16) := by
      simpa [stEntry, st0, walkFileStartState] using walkFileStartHeap_lookup
    simpa [statusVal, stEntry, st0, walkFileStartState] using
      walkFile_storePtrField_result stEntry.heap (Alloc.empty 16) hlook rfl status hstatus
  let st1 : State := { stEntry with heap := heapWrite stEntry.heap 0 0 status 4 }
  have hs0 : runTask p o 97
      (.stmt stEntry
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt gname))) =
      .ex (.normal st1) :=
    runTask_stmt_storeField_ptr p o 96 stEntry s100 0 walkFileLoadsErrorPtrTy
      "result" (.comptimeConst s100 Ty.cInt gname) walkFilePtr
      walkFileLoadsErrorTy statusVal stEntry stEntry ⟨0, errVal, .const⟩ _
      hbase0 hrhs0 (by simpa [stEntry, penv] using hlook0) hstore0
  have hbase1 : runTask p o 95
      (.expr st1 (.local s100 0 walkFileLoadsErrorPtrTy)) =
      .ev (.ok errVal st1) :=
    runTask_expr_local p o 94 st1 s100 0 walkFileLoadsErrorPtrTy
      ⟨0, errVal, .const⟩ (hlook0' _)
  have hrhs1 : runTask p o 95
      (.expr st1 (.comptimeConst s100 Ty.cInt gname)) =
      .ev (.ok statusVal st1) :=
    hglobal 94 st1
  have hlookAfter1 : ∃ a1, st1.heap.lookup 0 = some a1 ∧ a1.extent = 16 := by
    have hlook : stEntry.heap.lookup 0 = some (Alloc.empty 16) := by
      simpa [stEntry, st0, walkFileStartState] using walkFileStartHeap_lookup
    obtain ⟨a1, h1, he1⟩ := walkFileHeapWrite_lookup_some stEntry.heap 0 0 status 4
      (Alloc.empty 16) hlook
    exact ⟨a1, by simpa [st1] using h1, by simpa [Alloc.empty] using he1⟩
  obtain ⟨a1, hlookS1, hext1⟩ := hlookAfter1
  have hstore1 : storePtrField? p walkFilePtr walkFileLoadsErrorTy "reason"
      reasonVal st1.heap = .ok (heapWrite st1.heap 0 4 reason 4) := by
    have hlookS1' : st1.heap.lookup 0 = some a1 := hlookS1
    simpa [reasonVal] using
      walkFile_storePtrField_reason st1.heap a1 hlookS1' hext1 reason hr
  let st2 : State := { st1 with heap := heapWrite st1.heap 0 4 reason 4 }
  have hs1 : runTask p o 96
      (.stmt st1
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
          (.local s100 1 Ty.cInt))) =
      .ex (.normal st2) :=
    runTask_stmt_storeField_ptr p o 95 st1 s100 0 walkFileLoadsErrorPtrTy
      "reason" (.local s100 1 Ty.cInt) walkFilePtr walkFileLoadsErrorTy
      reasonVal st1 st1 ⟨0, errVal, .const⟩ _ hbase1
      (by
        exact runTask_expr_local p o 94 st1 s100 1 Ty.cInt
          ⟨1, reasonVal, .const⟩ (hlook1' _))
      (hlook0' _) hstore1
  have hbase2 : runTask p o 94
      (.expr st2 (.local s100 0 walkFileLoadsErrorPtrTy)) =
      .ev (.ok errVal st2) :=
    runTask_expr_local p o 93 st2 s100 0 walkFileLoadsErrorPtrTy
      ⟨0, errVal, .const⟩ (hlook0' _)
  have hrhs2 : runTask p o 94
      (.expr st2 (.local s100 2 Ty.u64)) =
      .ev (.ok offsetVal st2) :=
    runTask_expr_local p o 93 st2 s100 2 Ty.u64
      ⟨2, offsetVal, .const⟩ (hlook2' _)
  have hlookAfter2 : ∃ a2, st2.heap.lookup 0 = some a2 ∧ a2.extent = 16 := by
    obtain ⟨a2, h2, he2⟩ := walkFileHeapWrite_lookup_some st1.heap 0 4 reason 4 a1 hlookS1
    exact ⟨a2, by simpa [st2] using h2, by rw [he2, hext1]⟩
  obtain ⟨a2, hlookS2, hext2⟩ := hlookAfter2
  have hstore2 : storePtrField? p walkFilePtr walkFileLoadsErrorTy "offset"
      offsetVal st2.heap = .ok (heapWrite st2.heap 0 8 offset 8) := by
    simpa [offsetVal] using
      walkFile_storePtrField_offset st2.heap a2 hlookS2 hext2 offset ho
  let st3 : State := { st2 with heap := heapWrite st2.heap 0 8 offset 8 }
  have hs2 : runTask p o 95
      (.stmt st2
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
          (.local s100 2 Ty.u64))) =
      .ex (.normal st3) :=
    runTask_stmt_storeField_ptr p o 94 st2 s100 0 walkFileLoadsErrorPtrTy
      "offset" (.local s100 2 Ty.u64) walkFilePtr walkFileLoadsErrorTy
      offsetVal st2 st2 ⟨0, errVal, .const⟩ _ hbase2 hrhs2
      (hlook0' _) hstore2
  have hretExpr : runTask p o 94
      (.expr st3 (.comptimeConst s100 Ty.cInt gname)) =
      .ev (.ok statusVal st3) :=
    hglobal 93 st3
  have hretRun : runTask p o 95
      (.stmt st3 (.ret s100 (.comptimeConst s100 Ty.cInt gname))) =
      .ex (.returned statusVal st3) :=
    runTask_stmt_ret p o 94 st3 s100
      (.comptimeConst s100 Ty.cInt gname) statusVal st3 hretExpr
  have hinner2 : runTask p o 96
      (.stmt st2
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
            (.local s100 2 Ty.u64))
          (.ret s100 (.comptimeConst s100 Ty.cInt gname)))) =
      .ex (.returned statusVal st3) :=
    runTask_stmt_seq p o 95 st2 s100 _ _ st3 _ hs2 hretRun
  have hinner1 : runTask p o 97
      (.stmt st1
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt gname))))) =
      .ex (.returned statusVal st3) :=
    runTask_stmt_seq p o 96 st1 s100 _ _ st2 _ hs1 hinner2
  have hbodyRun : runTask p o 98
      (.stmt stEntry
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "result"
            (.comptimeConst s100 Ty.cInt gname))
          (.seq s100
            (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
              (.local s100 1 Ty.cInt))
            (.seq s100
              (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
                (.local s100 2 Ty.u64))
              (.ret s100 (.comptimeConst s100 Ty.cInt gname)))))) =
      .ex (.returned statusVal st3) := by
    have hbodyEq := hbody
    have hRun := runTask_stmt_seq p o 97 stEntry s100
      (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "result"
        (.comptimeConst s100 Ty.cInt gname))
      (.seq s100
        (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "reason"
          (.local s100 1 Ty.cInt))
        (.seq s100
          (.storeField s100 (.local s100 0 walkFileLoadsErrorPtrTy) "offset"
            (.local s100 2 Ty.u64))
          (.ret s100 (.comptimeConst s100 Ty.cInt gname))))
      st1 _ hs0 hinner1
    simpa [hbodyEq] using hRun
  have hdefers3 : st3.defers = [] := by simp [st3, st2, st1, stEntry]
  have hBlock : runTask p o 99
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned statusVal st3) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned statusVal st3) := by
      rw [hbody]
      simpa [stEntry] using hbodyRun
    have hblk := runTask_stmt_block_returned p o 97 stEntry f.span f.body
      statusVal st3 hb hdefers3
    simpa [stEntry] using hblk
  have hlen : args.length = f.params.length := by
    simp [args, hparams]
  have hty : statusVal.hasTy f.ret = true := by
    rw [hret]
    simp [statusVal, Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun : runTask p o 100 (.call fid args st0) =
      .run (.ok statusVal
        { st3 with env := st0.env, defers := st0.defers }) := by
    have hblockCall : runTask p o 99
        (.stmt { st0 with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.returned statusVal st3) := by
      simpa only [stEntry, penv] using hBlock
    exact runTask_call_returned p o 99 fid args st0 f statusVal st3
      hfunc hlen hblockCall hty
  have hCall : call walkFileProgram ExternOracle.never 100 fid args
      walkFileStartState = .ok statusVal
        { st3 with env := st0.env, defers := st0.defers } := by
    simp only [call]
    rw [show walkFileProgram = p from rfl, show ExternOracle.never = o from rfl,
      show args = [.singlePtr walkFilePtr walkFileLoadsErrorTy,
        .scalar (.int true 32 reason), .scalar (.int false 64 offset)] from rfl,
      show walkFileStartState = st0 from rfl]
    rw [hCallRun]
    rfl
  have hfinal : { st3 with env := st0.env, defers := st0.defers } =
      { initialState with heap := walkFileHeap status reason offset } := by
    simp [st3, st2, st1, stEntry, st0, walkFileStartState, walkFileHeap,
      walkFileStartHeap, initialState]
  refine ⟨statusVal, _, hCall, rfl, ?_⟩
  exact hfinal

theorem walkInvalidFile_program_denotation (reason offset : Nat)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call walkFileProgram ExternOracle.never 100 0
        [.singlePtr walkFilePtr walkFileLoadsErrorTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        walkFileStartState = .ok v st ∧
      v = .scalar (.int true 32 1) ∧
      st = { initialState with heap := walkFileHeap 1 reason offset } :=
  walkFile_spec 0 walkFileInvalidFunc 1
    ⟨"LOADS_INVALID", Ty.cInt, 1⟩ "LOADS_INVALID"
    (by simp [walkFileProgram, walkFileInvalidFunc, walkFileLimitFunc, Program.func?])
    rfl rfl rfl
    (by simp [walkFileProgram, walkFileGlobals])
    rfl rfl (by decide) reason offset hr ho

theorem walkLimitFile_program_denotation (reason offset : Nat)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call walkFileProgram ExternOracle.never 100 1
        [.singlePtr walkFilePtr walkFileLoadsErrorTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        walkFileStartState = .ok v st ∧
      v = .scalar (.int true 32 2) ∧
      st = { initialState with heap := walkFileHeap 2 reason offset } :=
  walkFile_spec 1 walkFileLimitFunc 2
    ⟨"LOADS_LIMIT", Ty.cInt, 2⟩ "LOADS_LIMIT"
    (by simp [walkFileProgram, walkFileInvalidFunc, walkFileLimitFunc, Program.func?])
    rfl rfl rfl
    (by simp [walkFileProgram, walkFileGlobals])
    rfl rfl (by decide) reason offset hr ho

theorem walkFile_program_wf : walkFileProgram.wf = true := by
  decide

#print axioms walkFile_program_wf
#print axioms walkInvalidFile_program_denotation
#print axioms walkLimitFile_program_denotation

end Zjson.Theory.ZigSubset.SourceClosure
