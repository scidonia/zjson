/-
The source denotation of the shipped `sink.walkInvalid` and `sink.walkLimit`
slices (`python/src/zigolean_sink.zig:283-295`): the source encoder produces
`walkInvalidFunc` and `walkLimitFunc` from the exact slice, and the programs
write the three scalar fields of the `LoadsError` record through a `*LoadsError`
parameter using the field offsets from the externally supplied x86-64 C layout
fact (`loadsErrorLayout`; the record declaration itself is source-encoded),
then return the walk status.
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
def heapWrite (h : Heap) (id : Nat) (base v n : Nat) : Heap :=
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

/-- The uninitialized 16-byte `LoadsError` allocation at identity 0. -/
def walkErrStartHeap : Heap :=
  Heap.empty.setAlloc 0 (Alloc.empty 16)

/-- The `*LoadsError` argument descriptor: a writable single pointer at byte
offset 0 of allocation 0. -/
def walkErrPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

/-- The final heap after the `result`, `reason`, and `offset` writes at their
pinned field offsets. -/
def walkErrHeap (result reason offset : Nat) : Heap :=
  heapWrite (heapWrite (heapWrite walkErrStartHeap 0 0 result 4) 0 4 reason 4)
    0 8 offset 8

/-- The theorem starts from a synthetic caller state whose heap already holds
the 16-byte `LoadsError` allocation at identity 0; `nextAlloc` is left at its
initial value because these functions allocate nothing and the final state
preserves the unchanged field, matching the externally supplied caller heap
convention of `Hex4`. -/
def walkErrStartState : State :=
  { initialState with heap := walkErrStartHeap }

private theorem walkErrStartHeap_lookup :
    walkErrStartHeap.lookup 0 = some (Alloc.empty 16) := by
  simp [walkErrStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem heapWrite_lookup_some (h : Heap) (id : Nat)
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

private theorem writeVal_cInt (h : Heap) (base val : Nat) (a : Alloc)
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

private theorem writeVal_u64 (h : Heap) (base val : Nat) (a : Alloc)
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

private theorem storePtrField_result (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 16) (val : Nat)
    (hval : val < 2 ^ 32) :
    storePtrField? sinkWalkProgram walkErrPtr loadsErrorTy "result"
        (.scalar (.int true 32 val)) h =
      .ok (heapWrite h 0 0 val 4) := by
  have hbound : 0 + 4 ≤ a.extent := by omega
  have hw := writeVal_cInt h 0 val a hlook hval hbound
  simp [storePtrField?, sinkWalkProgram, loadsErrorLayout, loadsErrorTy,
    walkErrPtr, LayoutTable.lookup, lookupPair?, Ty.cInt, Ty.toCoreTy?,
    Ty.byteSize?]
  rw [hw]
  rfl

private theorem storePtrField_reason (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 16) (val : Nat)
    (hval : val < 2 ^ 32) :
    storePtrField? sinkWalkProgram walkErrPtr loadsErrorTy "reason"
        (.scalar (.int true 32 val)) h =
      .ok (heapWrite h 0 4 val 4) := by
  have hbound : 4 + 4 ≤ a.extent := by omega
  have hw := writeVal_cInt h 4 val a hlook hval hbound
  simp [storePtrField?, sinkWalkProgram, loadsErrorLayout, loadsErrorTy,
    walkErrPtr, LayoutTable.lookup, lookupPair?, Ty.cInt, Ty.toCoreTy?,
    Ty.byteSize?]
  rw [hw]
  rfl

private theorem storePtrField_offset (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 16) (val : Nat)
    (hval : val < 2 ^ 64) :
    storePtrField? sinkWalkProgram walkErrPtr loadsErrorTy "offset"
        (.scalar (.int false 64 val)) h =
      .ok (heapWrite h 0 8 val 8) := by
  have hbound : 8 + 8 ≤ a.extent := by omega
  have hw := writeVal_u64 h 8 val a hlook hval hbound
  simp [storePtrField?, sinkWalkProgram, loadsErrorLayout, loadsErrorTy,
    walkErrPtr, LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?]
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

private theorem sinkWalk_spec (fid : Nat) (f : Func) (status : Nat)
    (g : GlobalDecl) (gname : String)
    (hfunc : sinkWalkProgram.func? fid = some f)
    (hparams : f.params =
      [⟨s100, 0, loadsErrorPtrTy⟩, ⟨s100, 1, Ty.cInt⟩, ⟨s100, 2, Ty.u64⟩])
    (hret : f.ret = Ty.cInt)
    (hbody : f.body =
      .seq s100
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt gname))
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt gname)))))
    (hfind : sinkWalkProgram.globals.find? (fun d => d.name == gname) = some g)
    (hgty : g.ty = Ty.cInt) (hval : g.value = status)
    (hstatus : status < 2 ^ 32)
    (reason offset : Nat) (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call sinkWalkProgram ExternOracle.never 100 fid
        [.singlePtr walkErrPtr loadsErrorTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        walkErrStartState = .ok v st ∧
      v = .scalar (.int true 32 status) ∧
      st = { initialState with heap := walkErrHeap status reason offset } := by
  let p : Program := sinkWalkProgram
  let o : ExternOracle := ExternOracle.never
  let errVal : Val := .singlePtr walkErrPtr loadsErrorTy
  let reasonVal : Val := .scalar (.int true 32 reason)
  let offsetVal : Val := .scalar (.int false 64 offset)
  let args : List Val := [errVal, reasonVal, offsetVal]
  let st0 : State := walkErrStartState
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
  -- First field store at fuel 97.
  have hbase0 : runTask p o 96
      (.expr stEntry (.local s100 0 loadsErrorPtrTy)) =
      .ev (.ok errVal stEntry) :=
    runTask_expr_local p o 95 stEntry s100 0 loadsErrorPtrTy
      ⟨0, errVal, .const⟩ (by simpa [stEntry, penv] using hlook0)
  have hrhs0 : runTask p o 96
      (.expr stEntry (.comptimeConst s100 Ty.cInt gname)) =
      .ev (.ok statusVal stEntry) :=
    hglobal 95 stEntry
  have hstore0 : storePtrField? p walkErrPtr loadsErrorTy "result" statusVal
      stEntry.heap = .ok (heapWrite stEntry.heap 0 0 status 4) := by
    have hlook : stEntry.heap.lookup 0 = some (Alloc.empty 16) := by
      simpa [stEntry, st0, walkErrStartState] using walkErrStartHeap_lookup
    simpa [statusVal, stEntry, st0, walkErrStartState] using
      storePtrField_result stEntry.heap (Alloc.empty 16) hlook rfl status hstatus
  let st1 : State := { stEntry with heap := heapWrite stEntry.heap 0 0 status 4 }
  have hs0 : runTask p o 97
      (.stmt stEntry
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "result"
          (.comptimeConst s100 Ty.cInt gname))) =
      .ex (.normal st1) :=
    runTask_stmt_storeField_ptr p o 96 stEntry s100 0 loadsErrorPtrTy "result"
      (.comptimeConst s100 Ty.cInt gname) walkErrPtr loadsErrorTy statusVal
      stEntry stEntry ⟨0, errVal, .const⟩ _ hbase0 hrhs0
      (by simpa [stEntry, penv] using hlook0) hstore0
  -- Second field store at fuel 96.
  have hbase1 : runTask p o 95
      (.expr st1 (.local s100 0 loadsErrorPtrTy)) =
      .ev (.ok errVal st1) :=
    runTask_expr_local p o 94 st1 s100 0 loadsErrorPtrTy
      ⟨0, errVal, .const⟩ (hlook0' _)
  have hrhs1 : runTask p o 95
      (.expr st1 (.comptimeConst s100 Ty.cInt gname)) =
      .ev (.ok statusVal st1) :=
    hglobal 94 st1
  have hlookAfter1 : ∃ a1, st1.heap.lookup 0 = some a1 ∧ a1.extent = 16 := by
    have hlook : stEntry.heap.lookup 0 = some (Alloc.empty 16) := by
      simpa [stEntry, st0, walkErrStartState] using walkErrStartHeap_lookup
    obtain ⟨a1, h1, he1⟩ := heapWrite_lookup_some stEntry.heap 0 0 status 4
      (Alloc.empty 16) hlook
    exact ⟨a1, by simpa [st1] using h1, by simpa [Alloc.empty] using he1⟩
  obtain ⟨a1, hlookS1, hext1⟩ := hlookAfter1
  have hstore1 : storePtrField? p walkErrPtr loadsErrorTy "reason" reasonVal
      st1.heap = .ok (heapWrite st1.heap 0 4 reason 4) := by
    have hlookS1' : st1.heap.lookup 0 = some a1 := hlookS1
    simpa [reasonVal] using
      storePtrField_reason st1.heap a1 hlookS1' hext1 reason hr
  let st2 : State := { st1 with heap := heapWrite st1.heap 0 4 reason 4 }
  have hs1 : runTask p o 96
      (.stmt st1
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
          (.local s100 1 Ty.cInt))) =
      .ex (.normal st2) :=
    runTask_stmt_storeField_ptr p o 95 st1 s100 0 loadsErrorPtrTy "reason"
      (.local s100 1 Ty.cInt) walkErrPtr loadsErrorTy reasonVal
      st1 st1 ⟨0, errVal, .const⟩ _ hbase1 (by
        exact runTask_expr_local p o 94 st1 s100 1 Ty.cInt
          ⟨1, reasonVal, .const⟩ (hlook1' _)) (hlook0' _) hstore1
  -- Third field store at fuel 95.
  have hbase2 : runTask p o 94
      (.expr st2 (.local s100 0 loadsErrorPtrTy)) =
      .ev (.ok errVal st2) :=
    runTask_expr_local p o 93 st2 s100 0 loadsErrorPtrTy
      ⟨0, errVal, .const⟩ (hlook0' _)
  have hrhs2 : runTask p o 94
      (.expr st2 (.local s100 2 Ty.u64)) =
      .ev (.ok offsetVal st2) :=
    runTask_expr_local p o 93 st2 s100 2 Ty.u64
      ⟨2, offsetVal, .const⟩ (hlook2' _)
  have hlookAfter2 : ∃ a2, st2.heap.lookup 0 = some a2 ∧ a2.extent = 16 := by
    obtain ⟨a2, h2, he2⟩ := heapWrite_lookup_some st1.heap 0 4 reason 4 a1 hlookS1
    exact ⟨a2, by simpa [st2] using h2, by rw [he2, hext1]⟩
  obtain ⟨a2, hlookS2, hext2⟩ := hlookAfter2
  have hstore2 : storePtrField? p walkErrPtr loadsErrorTy "offset" offsetVal
      st2.heap = .ok (heapWrite st2.heap 0 8 offset 8) := by
    simpa [offsetVal] using
      storePtrField_offset st2.heap a2 hlookS2 hext2 offset ho
  let st3 : State := { st2 with heap := heapWrite st2.heap 0 8 offset 8 }
  have hs2 : runTask p o 95
      (.stmt st2
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
          (.local s100 2 Ty.u64))) =
      .ex (.normal st3) :=
    runTask_stmt_storeField_ptr p o 94 st2 s100 0 loadsErrorPtrTy "offset"
      (.local s100 2 Ty.u64) walkErrPtr loadsErrorTy offsetVal
      st2 st2 ⟨0, errVal, .const⟩ _ hbase2 hrhs2 (hlook0' _) hstore2
  -- Return at fuel 95.
  have hretExpr : runTask p o 94
      (.expr st3 (.comptimeConst s100 Ty.cInt gname)) =
      .ev (.ok statusVal st3) :=
    hglobal 93 st3
  have hretRun : runTask p o 95
      (.stmt st3 (.ret s100 (.comptimeConst s100 Ty.cInt gname))) =
      .ex (.returned statusVal st3) :=
    runTask_stmt_ret p o 94 st3 s100
      (.comptimeConst s100 Ty.cInt gname) statusVal st3 hretExpr
  -- Sequence assembly at fuel 96, 97, 98.
  have hinner2 : runTask p o 96
      (.stmt st2
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
            (.local s100 2 Ty.u64))
          (.ret s100 (.comptimeConst s100 Ty.cInt gname)))) =
      .ex (.returned statusVal st3) :=
    runTask_stmt_seq p o 95 st2 s100 _ _ st3 _ hs2 hretRun
  have hinner1 : runTask p o 97
      (.stmt st1
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
            (.local s100 1 Ty.cInt))
          (.seq s100
            (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
              (.local s100 2 Ty.u64))
            (.ret s100 (.comptimeConst s100 Ty.cInt gname))))) =
      .ex (.returned statusVal st3) :=
    runTask_stmt_seq p o 96 st1 s100 _ _ st2 _ hs1 hinner2
  have hbodyRun : runTask p o 98
      (.stmt stEntry
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "result"
            (.comptimeConst s100 Ty.cInt gname))
          (.seq s100
            (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
              (.local s100 1 Ty.cInt))
            (.seq s100
              (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
                (.local s100 2 Ty.u64))
              (.ret s100 (.comptimeConst s100 Ty.cInt gname)))))) =
      .ex (.returned statusVal st3) := by
    have hbodyEq := hbody
    have hRun := runTask_stmt_seq p o 97 stEntry s100
      (.storeField s100 (.local s100 0 loadsErrorPtrTy) "result"
        (.comptimeConst s100 Ty.cInt gname))
      (.seq s100
        (.storeField s100 (.local s100 0 loadsErrorPtrTy) "reason"
          (.local s100 1 Ty.cInt))
        (.seq s100
          (.storeField s100 (.local s100 0 loadsErrorPtrTy) "offset"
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
  -- Call at fuel 100.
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
  have hCall : call sinkWalkProgram ExternOracle.never 100 fid args
      walkErrStartState = .ok statusVal
        { st3 with env := st0.env, defers := st0.defers } := by
    simp only [call]
    rw [show sinkWalkProgram = p from rfl, show ExternOracle.never = o from rfl,
      show args = [.singlePtr walkErrPtr loadsErrorTy,
        .scalar (.int true 32 reason), .scalar (.int false 64 offset)] from rfl,
      show walkErrStartState = st0 from rfl]
    rw [hCallRun]
    rfl
  have hfinal : { st3 with env := st0.env, defers := st0.defers } =
      { initialState with heap := walkErrHeap status reason offset } := by
    simp [st3, st2, st1, stEntry, st0, walkErrStartState, walkErrHeap,
      walkErrStartHeap, initialState]
  refine ⟨statusVal, _, hCall, rfl, ?_⟩
  exact hfinal

theorem walkInvalid_program_denotation (reason offset : Nat)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call sinkWalkProgram ExternOracle.never 100 0
        [.singlePtr walkErrPtr loadsErrorTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        walkErrStartState = .ok v st ∧
      v = .scalar (.int true 32 1) ∧
      st = { initialState with heap := walkErrHeap 1 reason offset } :=
  sinkWalk_spec 0 walkInvalidFunc 1 walkInvalidGlobal "walk_invalid"
    (by simp [sinkWalkProgram, walkInvalidFunc, walkLimitFunc, Program.func?])
    rfl rfl rfl
    (by simp [sinkWalkProgram, sinkWalkGlobals, walkInvalidGlobal, walkLimitGlobal])
    rfl rfl (by decide) reason offset hr ho

theorem walkLimit_program_denotation (reason offset : Nat)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    ∃ v st, call sinkWalkProgram ExternOracle.never 100 1
        [.singlePtr walkErrPtr loadsErrorTy,
         .scalar (.int true 32 reason),
         .scalar (.int false 64 offset)]
        walkErrStartState = .ok v st ∧
      v = .scalar (.int true 32 2) ∧
      st = { initialState with heap := walkErrHeap 2 reason offset } :=
  sinkWalk_spec 1 walkLimitFunc 2 walkLimitGlobal "walk_limit"
    (by simp [sinkWalkProgram, walkInvalidFunc, walkLimitFunc, Program.func?])
    rfl rfl rfl
    (by simp [sinkWalkProgram, sinkWalkGlobals, walkInvalidGlobal, walkLimitGlobal])
    rfl rfl (by decide) reason offset hr ho

theorem sinkWalk_program_wf : sinkWalkProgram.wf = true := by
  decide

#print axioms sinkWalk_program_wf
#print axioms walkInvalid_program_denotation
#print axioms walkLimit_program_denotation

end Zjson.Theory.ZigSubset.SourceClosure
