/-
Pinned witnesses for the two Z0 source features added with the parser/walk
closure: array `@splat` produces the expected-length repeated fixed array, and
a scalar pointer-field read with compound field assignment reads the field at
its layout-table offset, adds the source delta, and stores the result back.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model
open Zjson.Theory.ZigSubset

private abbrev s100 : Span := ⟨0, 100⟩

/-! ## Array `@splat` -/

theorem runTask_expr_splatArray (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (n : Nat) (elem : Ty) (a : Expr)
    (va : Val) (st1 : State)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st1))
    (hty : va.hasTy elem = true) :
    runTask p o (fuel + 2)
        (.expr st (.builtin s (.array n elem) .splat [a])) =
      .ev (.ok (.array elem (List.replicate n va)) st1) := by
  cases fuel with
  | zero => simp [runTask] at ha
  | succ k =>
      have hr : runTask p o (k + 1) (.args st1 []) = .evArgs (.ok [] st1) :=
        runTask_args_nil p o k st1
      have hargs : runTask p o (k + 2) (.args st [a]) =
          .evArgs (.ok [va] st1) :=
        runTask_args_cons p o (k + 1) st a [] va st1 [] st1 ha hr
      rw [show (Nat.succ k + 2) = (k + 2) + 1 by omega, runTask.eq_def]
      simp [argsThen, TaskRes.asArgs, hargs, hty]

private theorem runTask_expr_unitLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.expr st (.unitLit s)) =
      .ev (.ok (.scalar .unit) st) := by
  rw [runTask.eq_def]

private def splatArrayProgram : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

theorem witness_arraySplat_eval :
    runTask splatArrayProgram ExternOracle.never 3
        (.expr initialState
          (.builtin s100 (.array 2 Ty.u8) .splat
            [.intLit s100 Ty.u8 7])) =
      .ev (.ok (.array Ty.u8
          [.scalar (.int false 8 7), .scalar (.int false 8 7)]) initialState) := by
  let v : Val := .scalar (.int false 8 7)
  have h7 : Val.ofIntAt? Ty.u8 7 = some v := by
    simp [v, Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have ha : runTask splatArrayProgram ExternOracle.never 1 (.expr initialState
      (.intLit s100 Ty.u8 7)) = .ev (.ok v initialState) :=
    runTask_expr_intLit splatArrayProgram ExternOracle.never 0 initialState s100
      Ty.u8 7 v h7
  have hty : v.hasTy Ty.u8 = true := by
    simp [v, Val.hasTy, Val.ty?, ty_beq_self]
  have h := runTask_expr_splatArray splatArrayProgram ExternOracle.never 1
    initialState s100 2 Ty.u8 (.intLit s100 Ty.u8 7) v initialState ha hty
  simpa [v] using h

/-! ## Scalar pointer-field read and compound field assignment -/

private def fieldBoxTy : Ty := .strct "Box" false [("i", Ty.u64)]
private def fieldBoxPtrTy : Ty := .ptr false fieldBoxTy
private def fieldBoxLayout : LayoutTable := [("Box", ⟨8, [("i", 0)]⟩)]

private def fieldAlloc : Alloc :=
  { extent := 8
    bytes := fun j =>
      if j = 0 then 41 else if j = 1 then 0 else if j = 2 then 0 else
        if j = 3 then 0 else if j = 4 then 0 else if j = 5 then 0 else
          if j = 6 then 0 else if j = 7 then 0 else 0
    init := fun j => decide (j < 8) }

private def fieldHeap : Heap :=
  Heap.empty.setAlloc 0 fieldAlloc

private def fieldPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

private def fieldFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, fieldBoxPtrTy⟩]
    ret := .unit
    body :=
      .seq s100
        (.storeField s100 (.local s100 0 fieldBoxPtrTy) "i"
          (.binop s100 Ty.u64 .add
            (.field s100 Ty.u64 (.local s100 0 fieldBoxPtrTy) "i")
            (.intLit s100 Ty.u64 1)))
        (.ret s100 (.unitLit s100)) }

private def fieldProgram : Program :=
  { funcs := [fieldFunc], externs := [], asserts := [], entry := 0,
    layout := fieldBoxLayout, globals := [], tables := [] }

private theorem fieldHeap_lookup :
    fieldHeap.lookup 0 = some fieldAlloc := by
  simp [fieldHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem fieldAlloc_bytesNat :
    Ptr.bytesNat fieldAlloc 0 8 = 41 := by
  simp [Ptr.bytesNat, fieldAlloc, Nat.shiftLeft_eq]

private abbrev fieldReadDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u64, isConst := false, many := false }

private theorem fieldReadDesc_read :
    Ptr.read? fieldReadDesc fieldHeap 0 = .ok 41 := by
  have hfault : Ptr.readFault? fieldReadDesc fieldHeap 0 = none := by
    simp [Ptr.readFault?, fieldReadDesc, fieldHeap_lookup, fieldAlloc,
      Alloc.readable, Alloc.inBounds, Ptr.uninit?]
  simp [Ptr.read?, hfault, fieldReadDesc, fieldHeap_lookup,
    fieldAlloc_bytesNat]

theorem fieldReadPtr_return :
    readPtrField? fieldProgram fieldPtr fieldBoxTy "i" fieldHeap =
      .ok (.scalar (.int false 64 41)) := by
  have hread := fieldReadDesc_read
  have hof : Val.ofIntAt? Ty.u64 41 = some (.scalar (.int false 64 41)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hval : PtrOps.readVal? fieldReadDesc Ty.u64 fieldHeap 0 =
      .ok (.scalar (.int false 64 41)) := by
    simp [PtrOps.readVal?, fieldReadDesc, Ty.u64, Ty.byteSize?,
      Ty.toCoreTy?, Val.ofIntAt?, SVal.ofIntAt?, hread, hof]
  unfold readPtrField?
  simp [fieldProgram, fieldBoxLayout, fieldBoxTy, fieldPtr,
    LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, fieldReadDesc, hval]

private theorem runTask_expr_field_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (x : LocalId) (bty : Ty)
    (name : String) (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st (.local s x bty)) =
      .ev (.ok (.singlePtr d elemTy) st))
    (hread : readPtrField? p d elemTy name st.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty (.local s x bty) name)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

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

private theorem fieldWriteVal_u64 (h : Heap) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : 42 < 2 ^ 64)
    (hbound : 0 + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := 0, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 42)) =
      .ok (heapWrite h 0 0 42 8) := by
  have hmax : (42 : Nat) ≤ 2 ^ 64 - 1 := by omega
  have hbytes : Ty.u64.byteSize? = some 8 := rfl
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := 0, offset := 0, elem := .u64, isConst := false,
          many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hmax]
  simp only [hcore, if_true]
  have hwrite :
      Ptr.write?
        { alloc := 0, offset := 0, elem := .u64, isConst := false,
          many := false } h 0 42 =
        .ok (Ptr.storeLoop h 0 0 42 8 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h 0 a hlook 0 42 8 0 (by omega)]
  simp [heapWrite, hlook]

private theorem field_storePtrField :
    storePtrField? fieldProgram fieldPtr fieldBoxTy "i"
        (.scalar (.int false 64 42)) fieldHeap =
      .ok (heapWrite fieldHeap 0 0 42 8) := by
  have hbound : 0 + 8 ≤ fieldAlloc.extent := by decide
  have hw := fieldWriteVal_u64 fieldHeap fieldAlloc fieldHeap_lookup
    (by decide) hbound
  simp [storePtrField?, fieldProgram, fieldBoxLayout, fieldBoxTy, fieldPtr,
    LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?, Ty.byteSize?,
    liftAccessExcept, hw]

theorem witness_fieldRead_compoundAssign :
    call fieldProgram ExternOracle.never 16 0
        [.singlePtr fieldPtr fieldBoxTy]
        { initialState with heap := fieldHeap } =
      .ok (.scalar .unit)
        { initialState with heap := heapWrite fieldHeap 0 0 42 8 } := by
  let p : Program := fieldProgram
  let o : ExternOracle := ExternOracle.never
  let arg : Val := .singlePtr fieldPtr fieldBoxTy
  let st0 : State := { initialState with heap := fieldHeap }
  let penv : Env := Env.ofParams fieldFunc.params [arg]
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv = [⟨0, arg, .const⟩] := by
    simp [penv, arg, fieldFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hbase12 : runTask p o 12
      (.expr stEntry (.local s100 0 fieldBoxPtrTy)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 11 stEntry s100 0 fieldBoxPtrTy
      ⟨0, arg, .const⟩ (by simpa [penv] using hlook0)
  have hbase10 : runTask p o 10
      (.expr stEntry (.local s100 0 fieldBoxPtrTy)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p o 9 stEntry s100 0 fieldBoxPtrTy
      ⟨0, arg, .const⟩ (by simpa [penv] using hlook0)
  have hread11 : runTask p o 11
      (.expr stEntry (.field s100 Ty.u64
        (.local s100 0 fieldBoxPtrTy) "i")) =
      .ev (.ok (.scalar (.int false 64 41)) stEntry) :=
    runTask_expr_field_ptr p o 10 stEntry s100 Ty.u64 0 fieldBoxPtrTy "i"
      fieldPtr fieldBoxTy (.scalar (.int false 64 41))
      (by simpa [arg] using hbase10)
      (by simpa [stEntry, st0, p, fieldProgram] using fieldReadPtr_return)
  have hlit11 : runTask p o 11
      (.expr stEntry (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) stEntry) :=
    runTask_expr_intLit p o 10 stEntry s100 Ty.u64 1 (.scalar (.int false 64 1))
      (by simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64])
  have hadd : evalBin .add (.scalar (.int false 64 41))
      (.scalar (.int false 64 1)) = .ok (.scalar (.int false 64 42)) := by
    simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hbin12 : runTask p o 12
      (.expr stEntry
        (.binop s100 Ty.u64 .add
          (.field s100 Ty.u64 (.local s100 0 fieldBoxPtrTy) "i")
          (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 42)) stEntry) :=
    runTask_expr_binop p o 11 stEntry s100 Ty.u64 .add _ _
      (.scalar (.int false 64 41)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 42)) hread11 hlit11 hadd
  have hstore13 : runTask p o 13
      (.stmt stEntry
        (.storeField s100 (.local s100 0 fieldBoxPtrTy) "i"
          (.binop s100 Ty.u64 .add
            (.field s100 Ty.u64 (.local s100 0 fieldBoxPtrTy) "i")
            (.intLit s100 Ty.u64 1)))) =
      .ex (.normal { stEntry with heap := heapWrite fieldHeap 0 0 42 8 }) :=
    runTask_stmt_storeField_ptr p o 12 stEntry s100 0 fieldBoxPtrTy "i"
      _ fieldPtr fieldBoxTy (.scalar (.int false 64 42)) stEntry stEntry
      ⟨0, arg, .const⟩ _ hbase12 hbin12
      (by simpa [penv] using hlook0)
      (by simpa [stEntry, st0, p, fieldProgram] using field_storePtrField)
  let stStore : State :=
    { stEntry with heap := heapWrite fieldHeap 0 0 42 8 }
  have hretExpr : runTask p o 12
      (.expr stStore (.unitLit s100)) =
      .ev (.ok (.scalar .unit) stStore) :=
    runTask_expr_unitLit p o 11 stStore s100
  have hret13 : runTask p o 13
      (.stmt stStore (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stStore) :=
    runTask_stmt_ret p o 12 stStore s100 (.unitLit s100)
      (.scalar .unit) stStore hretExpr
  have hseq14 : runTask p o 14
      (.stmt stEntry (.seq s100
        (.storeField s100 (.local s100 0 fieldBoxPtrTy) "i"
          (.binop s100 Ty.u64 .add
            (.field s100 Ty.u64 (.local s100 0 fieldBoxPtrTy) "i")
            (.intLit s100 Ty.u64 1)))
        (.ret s100 (.unitLit s100)))) =
      .ex (.returned (.scalar .unit) stStore) :=
    runTask_stmt_seq p o 13 stEntry s100 _ _ stStore _ hstore13 hret13
  have hbodyEq : fieldFunc.body =
      .seq s100
        (.storeField s100 (.local s100 0 fieldBoxPtrTy) "i"
          (.binop s100 Ty.u64 .add
            (.field s100 Ty.u64 (.local s100 0 fieldBoxPtrTy) "i")
            (.intLit s100 Ty.u64 1)))
        (.ret s100 (.unitLit s100)) := rfl
  have hdefers : stStore.defers = [] := by simp [stStore, stEntry]
  have hblock15 : runTask p o 15
      (.stmt stEntry (Stmt.block fieldFunc.span fieldFunc.body)) =
      .ex (.returned (.scalar .unit) stStore) := by
    have hb : runTask p o 14
        (.stmt { stEntry with defers := [] } fieldFunc.body) =
        .ex (.returned (.scalar .unit) stStore) := by
      rw [hbodyEq]
      simpa [stEntry] using hseq14
    have hblk := runTask_stmt_block_returned p o 13 stEntry fieldFunc.span
      fieldFunc.body (.scalar .unit) stStore hb hdefers
    simpa [stEntry] using hblk
  have hlen : ([arg] : List Val).length = fieldFunc.params.length := rfl
  have hty : (.scalar .unit : Val).hasTy fieldFunc.ret = true := by
    simp [fieldFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hfunc : p.func? 0 = some fieldFunc := by
    simp [p, fieldProgram, Program.func?, fieldFunc]
  have hcall16 : runTask p o 16 (.call 0 [arg] st0) =
      .run (.ok (.scalar .unit)
        { stStore with env := st0.env, defers := st0.defers }) := by
    have hblockCall : runTask p o 15
        (.stmt stEntry (Stmt.block fieldFunc.span fieldFunc.body)) =
        .ex (.returned (.scalar .unit) stStore) :=
      hblock15
    exact runTask_call_returned p o 15 0 [arg] st0 fieldFunc
      (.scalar .unit) stStore hfunc hlen hblockCall hty
  have hcall : call p o 16 0 [arg] st0 =
      .ok (.scalar .unit)
        { stStore with env := st0.env, defers := st0.defers } := by
    simp only [call]
    rw [hcall16]
    rfl
  have hfinal : { stStore with env := st0.env, defers := st0.defers } =
      { initialState with heap := heapWrite fieldHeap 0 0 42 8 } := by
    simp [stStore, stEntry, st0, initialState]
  have hcall' : call p o 16 0 [arg] st0 =
      .ok (.scalar .unit)
        { initialState with heap := heapWrite fieldHeap 0 0 42 8 } := by
    rw [hcall, hfinal]
  simpa [p, o, arg, st0] using hcall'

theorem fieldInc_program_wf : fieldProgram.wf = true := by
  decide

private def offTy : Ty := .strct "Off" false [("pad", Ty.u64), ("i", Ty.u64)]

private def offProgram : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0,
    layout := [("Off", ⟨16, [("pad", 0), ("i", 8)]⟩)],
    globals := [], tables := [] }

private def offAlloc : Alloc :=
  { extent := 16
    bytes := fun j => if j = 8 then 41 else 0
    init := fun j => decide (j < 16) }

private def offHeap : Heap := Heap.empty.setAlloc 0 offAlloc

private abbrev offDesc : PtrDesc :=
  { alloc := 0, offset := 8, elem := .u64, isConst := false, many := false }

private theorem offAlloc_bytesNat :
    Ptr.bytesNat offAlloc 8 8 = 41 := by
  simp [Ptr.bytesNat, offAlloc, Nat.shiftLeft_eq]

theorem witness_fieldRead_offset8 :
    readPtrField? offProgram fieldPtr offTy "i" offHeap =
      .ok (.scalar (.int false 64 41)) := by
  have hlookup : offHeap.lookup 0 = some offAlloc := by
    simp [offHeap, Heap.setAlloc, Heap.lookup, Heap.empty]
  have hfault : Ptr.readFault? offDesc offHeap 0 = none := by
    simp [Ptr.readFault?, offDesc, offAlloc, hlookup, Ptr.uninit?,
      Alloc.readable, Alloc.inBounds]
  have hread : Ptr.read? offDesc offHeap 0 = .ok 41 := by
    simp [Ptr.read?, hfault, offDesc, hlookup, offAlloc_bytesNat]
  have hof : Val.ofIntAt? Ty.u64 41 = some (.scalar (.int false 64 41)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hval : PtrOps.readVal? offDesc Ty.u64 offHeap 0 =
      .ok (.scalar (.int false 64 41)) := by
    simp [PtrOps.readVal?, offDesc, Ty.u64, Ty.byteSize?,
      Ty.toCoreTy?, Val.ofIntAt?, SVal.ofIntAt?, hread, hof]
  unfold readPtrField?
  simp [offProgram, offTy, fieldPtr, LayoutTable.lookup, lookupPair?,
    Ty.u64, Ty.toCoreTy?, Ty.byteSize?, liftAccessExcept, offDesc, hval]

private def ptrFieldTy : Ty :=
  .strct "PtrField" false [("p", .manyPtr true Ty.u8)]

private def ptrFieldProgram : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0,
    layout := [("PtrField", ⟨8, [("p", 0)]⟩)],
    globals := [], tables := [] }

private def ptrFieldHeap : Heap :=
  Heap.empty.setAlloc 0
    { extent := 8, bytes := fun _ => 0, init := fun j => decide (j < 8) }

private def ptrFieldAlloc : Alloc :=
  { extent := 8, bytes := fun _ => 0, init := fun j => decide (j < 8) }

private theorem ptrFieldAlloc_uninit (n : Nat) (hn : n ≤ 8) :
    Ptr.uninit? ptrFieldAlloc 0 n = none := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hk : k < 8 := by omega
      have hread : ptrFieldAlloc.readable (0 + k) = true := by
        simp [ptrFieldAlloc, Alloc.readable, Alloc.inBounds, hk]
      change (if ptrFieldAlloc.readable (0 + k) then
        Ptr.uninit? ptrFieldAlloc 0 k
        else some MemFault.uninitializedRead) = none
      rw [hread]
      simpa using ih (by omega)

private theorem ptrFieldAlloc_bytes (base n : Nat) :
    Ptr.bytesNat ptrFieldAlloc base n = 0 := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
      have hb : ptrFieldAlloc.bytes (base + k) = 0 := rfl
      change Nat.shiftLeft (ptrFieldAlloc.bytes (base + k)).toNat (8 * k) +
        Ptr.bytesNat ptrFieldAlloc base k = 0
      rw [hb]
      simp [ih base]

theorem witness_fieldRead_pointerField_zero :
    readPtrField? ptrFieldProgram fieldPtr ptrFieldTy "p" ptrFieldHeap =
      .ok (.manyPtr
        { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }
        Ty.u8) := by
  have hbytes : (Zjson.Core.Ty.manyPtr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  have hext : ptrFieldAlloc.extent = 8 := rfl
  have hlook : ptrFieldHeap.lookup 0 = some ptrFieldAlloc := by
    simp [ptrFieldHeap, ptrFieldAlloc, Heap.setAlloc, Heap.lookup, Heap.empty]
  simp [readPtrField?, ptrFieldProgram, ptrFieldTy, fieldPtr,
    LayoutTable.lookup, lookupPair?, Ty.manyPtr, Ty.toCoreTy?, Ty.byteSize?,
    PtrOps.readVal?, Ptr.read?, Ptr.readFault?, hlook, hbytes, hext,
    ptrFieldAlloc_uninit 8 (by omega), ptrFieldAlloc_bytes 0 8,
    Val.ofIntAt?, Val.decodePackedPtr?, liftAccessExcept, ptrFieldOK]

#print axioms runTask_expr_splatArray
#print axioms witness_arraySplat_eval
#print axioms fieldReadPtr_return
#print axioms witness_fieldRead_compoundAssign
#print axioms fieldInc_program_wf
#print axioms witness_fieldRead_offset8
#print axioms witness_fieldRead_pointerField_zero

end Zjson.Theory.ZigSubset.SourceClosure
