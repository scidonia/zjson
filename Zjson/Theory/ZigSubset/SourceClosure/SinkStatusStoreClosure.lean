/-
Source closure of the fused `materializeInner` status initialisation
(`python/src/zigolean_fused_ext.zig:1491`) and the sink status constant
(`python/src/zigolean_sink.zig:72`).

The pinned store `out.status = sink.status_ok;` writes the module global
`status_ok = 0` into the `status` field of the C-layout `Outcome` record at
offset 0 while leaving the sentinel `reason` and `offset` fields in slots 1
and 2 untouched.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def sinkStatusStoreSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pins and harness -/

def sinkStatusStorePinnedLine : String :=
  "    out.status = sink.status_ok;\n"

def sinkStatusStoreSha256 : String :=
  "1c3c20d2ba979d256d596b1eefba755ceb569b73974b4d45d70682f55e137735"

def sinkStatusOkPinnedLine : String :=
  "pub const status_ok: u64 = 0;\n"

def sinkStatusOkSha256 : String :=
  "9ba63ea373b784908a75ce5a4e687e59ea0ed8a7eadce98c1cf2a1ce727a2dbf"

def sinkStatusStoreSourceText : String :=
  "fn __fragment(out: *sink.Outcome) void {\n" ++
  sinkStatusStorePinnedLine ++
  "}\n"

def sinkStatusStorePins : List SourcePin :=
  [⟨"materialize_status_init", "python/src/zigolean_fused_ext.zig", 1491, 1491,
     sinkStatusStorePinnedLine, sinkStatusStoreSha256⟩,
   ⟨"sink_status_ok", "python/src/zigolean_sink.zig", 72, 72,
     sinkStatusOkPinnedLine, sinkStatusOkSha256⟩]

private def sinkStatusStoreDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem sinkStatusStorePins_count : sinkStatusStorePins.length = 2 := by
  decide

theorem sinkStatusStorePins_digests :
    sinkStatusStorePins.all (fun p => sinkStatusStoreDigestShape p.sha256) = true := by
  decide

/-! ## Recorded Z0 program and encoding guard -/

def sinkStatusStoreGlobals : List GlobalDecl :=
  [⟨"status_ok", Ty.u64, 0⟩]

def sinkStatusStoreOutExpr : Expr :=
  .local s100 0 (.ptr false sinkOutcomeTy)

def sinkStatusStoreStmt : Stmt :=
  .seq s100
    (.storeField s100 sinkStatusStoreOutExpr "status"
      (.comptimeConst s100 Ty.u64 "status_ok"))
    (.skip s100)

def sinkStatusStoreFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .ptr false sinkOutcomeTy⟩]
    ret := .unit
    body := sinkStatusStoreStmt }

def sinkStatusStoreProgram : Program :=
  { funcs := [sinkStatusStoreFunc],
    externs := [], asserts := [], entry := 0,
    layout := materializeOutcomeLayout,
    globals := sinkStatusStoreGlobals,
    tables := [] }

private def sinkStatusStoreCtx : EncCtx :=
  { types := [("sink.Outcome", sinkOutcomeTy)],
    globals := sinkStatusStoreGlobals,
    layout := materializeOutcomeLayout,
    spans := sinkStatusStoreSpans }

#guard (match encodeSourceExt? sinkStatusStoreCtx sinkStatusStoreSourceText with
  | some p =>
      p.funcs == [sinkStatusStoreFunc] &&
        p.externs.isEmpty &&
        p.asserts.isEmpty &&
        p.entry == sinkStatusStoreProgram.entry &&
        p.layout == sinkStatusStoreProgram.layout &&
        p.globals == sinkStatusStoreProgram.globals &&
        p.tables == sinkStatusStoreProgram.tables
  | none => false)

/-! ## Outcome heap model and store denotation -/

def sinkStatusStoreAlloc (base status reason offset : Nat) : Alloc :=
  { extent := base + 24,
    bytes := fun j =>
      if base ≤ j ∧ j < base + 8 then
        UInt8.ofNat (Nat.shiftRight status (8 * (j - base)))
      else if base + 8 ≤ j ∧ j < base + 16 then
        UInt8.ofNat (Nat.shiftRight reason (8 * (j - (base + 8))))
      else if base + 16 ≤ j ∧ j < base + 24 then
        UInt8.ofNat (Nat.shiftRight offset (8 * (j - (base + 16))))
      else 0,
    init := fun j => decide (base ≤ j ∧ j < base + 24) }

def sinkStatusStoreHeap (alloc base status reason offset : Nat) : Heap :=
  Heap.empty.setAlloc alloc (sinkStatusStoreAlloc base status reason offset)

def sinkStatusStoreOutDesc (alloc base : Nat) : PtrDesc :=
  { alloc := alloc, offset := base, elem := .u8,
    isConst := false, many := false }

def sinkStatusStoreStartState (alloc base status reason offset : Nat) : State :=
  { initialState with
      heap := sinkStatusStoreHeap alloc base status reason offset }

theorem sinkStatusStore_program_wf :
    sinkStatusStoreProgram.wf = true := by
  decide

/-! ## Proof helpers -/

private theorem sinkStatusStore_heap_ext {h1 h2 : Heap}
    (h : ∀ id, h1.lookup id = h2.lookup id) : h1 = h2 := by
  cases h1 with
  | mk a1 =>
    cases h2 with
    | mk a2 =>
      congr
      funext id
      simpa [Heap.lookup] using h id

private theorem sinkStatusStore_alloc_ext {a1 a2 : Alloc}
    (he : a1.extent = a2.extent)
    (hb : ∀ j, a1.bytes j = a2.bytes j)
    (hi : ∀ j, a1.init j = a2.init j) : a1 = a2 := by
  cases a1 with
  | mk e1 b1 i1 =>
    cases a2 with
    | mk e2 b2 i2 =>
      simp only at he
      subst he
      congr
      · funext j
        exact hb j
      · funext j
        exact hi j

private theorem sinkStatusStore_setAlloc_lookup_same (h : Heap) (id : Nat)
    (a : Alloc) :
    (h.setAlloc id a).lookup id = some a := by
  simp [Heap.setAlloc, Heap.lookup]

private theorem sinkStatusStore_setAlloc_lookup_ne (h : Heap) (id id' : Nat)
    (a : Alloc) (hne : id' ≠ id) :
    (h.setAlloc id a).lookup id' = h.lookup id' := by
  simp [Heap.setAlloc, Heap.lookup, hne]

private theorem sinkStatusStoreHeap_lookup_self
    (alloc base status reason offset : Nat) :
    (sinkStatusStoreHeap alloc base status reason offset).lookup alloc =
      some (sinkStatusStoreAlloc base status reason offset) := by
  simp [sinkStatusStoreHeap, Heap.setAlloc, Heap.lookup]

private theorem sinkStatusStoreHeap_byte_range
    (alloc base status reason offset k : Nat) (hk : k < 8) :
    (sinkStatusStoreHeap alloc base status reason offset).byte?
        alloc (base + k) =
      some (UInt8.ofNat (Nat.shiftRight status (8 * k))) := by
  have hlook := sinkStatusStoreHeap_lookup_self alloc base status reason offset
  have hcond : base ≤ base + k ∧ base + k < base + 8 := by omega
  have hsub : base + k - base = k := by omega
  have hin : (sinkStatusStoreAlloc base status reason offset).inBounds
      (base + k) = true := by
    unfold Alloc.inBounds
    apply decide_eq_true
    simp [sinkStatusStoreAlloc]
    omega
  unfold Heap.byte?
  rw [hlook]
  simp only [Option.bind_some]
  rw [if_pos hin]
  simp [sinkStatusStoreAlloc, hcond, hsub]

private theorem sinkStatusStoreHeap_init_range
    (alloc base status reason offset k : Nat) (hk : k < 8) :
    Heap.initialized (sinkStatusStoreHeap alloc base status reason offset)
        alloc (base + k) = true := by
  have hlook := sinkStatusStoreHeap_lookup_self alloc base status reason offset
  have hcond : base ≤ base + k ∧ base + k < base + 24 := by omega
  have hin : (sinkStatusStoreAlloc base status reason offset).inBounds
      (base + k) = true := by
    unfold Alloc.inBounds
    apply decide_eq_true
    simp [sinkStatusStoreAlloc]
    omega
  have hinit : (sinkStatusStoreAlloc base status reason offset).init
      (base + k) = true := by
    simp [sinkStatusStoreAlloc, hcond]
  unfold Heap.initialized
  rw [hlook]
  unfold Alloc.readable
  simp [hin, hinit]

private theorem sinkStatusStoreAlloc_bytes_preserved
    (base status reason offset j : Nat)
    (hj : j < base ∨ base + 8 ≤ j) :
    (sinkStatusStoreAlloc base 0 reason offset).bytes j =
      (sinkStatusStoreAlloc base status reason offset).bytes j := by
  rcases hj with hj | hj
  · have h1 : ¬ (base ≤ j ∧ j < base + 8) := by omega
    have h2 : ¬ (base + 8 ≤ j ∧ j < base + 16) := by omega
    have h3 : ¬ (base + 16 ≤ j ∧ j < base + 24) := by omega
    simp [sinkStatusStoreAlloc, h1, h2, h3]
  · by_cases h16 : j < base + 16
    · have h1 : ¬ (base ≤ j ∧ j < base + 8) := by omega
      have h2 : base + 8 ≤ j ∧ j < base + 16 := ⟨hj, h16⟩
      simp [sinkStatusStoreAlloc, h1, h2]
    · by_cases h24 : j < base + 24
      · have h1 : ¬ (base ≤ j ∧ j < base + 8) := by omega
        have h2 : ¬ (base + 8 ≤ j ∧ j < base + 16) := by omega
        have h3 : base + 16 ≤ j ∧ j < base + 24 := ⟨by omega, h24⟩
        simp [sinkStatusStoreAlloc, h1, h2, h3]
      · have h1 : ¬ (base ≤ j ∧ j < base + 8) := by omega
        have h2 : ¬ (base + 8 ≤ j ∧ j < base + 16) := by omega
        have h3 : ¬ (base + 16 ≤ j ∧ j < base + 24) := by omega
        simp [sinkStatusStoreAlloc, h1, h2, h3]

private theorem sinkStatusStore_writeVal_u64 (h : Heap) (id base val : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (Ptr.storeLoop h id base val 8 0) := by
  have hmax : val ≤ 2 ^ 64 - 1 := by omega
  have hbytes : Ty.u64.byteSize? = some 8 := rfl
  have hcore : (Zjson.Core.Ty.u64).bytes = 8 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false } h 0 = none := by
    simp [Ptr.writeFault?, hlook, hcore, hbound]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hmax]
  simp only [hcore, if_true]
  have hwrite :
      Ptr.write?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h id base val 8 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]

private theorem sinkStatusStore_storePtrField_status (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false) (hbound : d.offset + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? sinkStatusStoreProgram d sinkOutcomeTy "status"
        (.scalar (.int false 64 val)) h =
      .ok (Ptr.storeLoop h d.alloc d.offset val 8 0) := by
  have hw := sinkStatusStore_writeVal_u64 h d.alloc d.offset val a hlook
    hval hbound
  simp [storePtrField?, sinkStatusStoreProgram, materializeOutcomeLayout,
    sinkOutcomeTy, LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, hconst]
  rw [hw]

private theorem sinkStatusStore_heap_write_eq
    (alloc base status reason offset : Nat) :
    Ptr.storeLoop (sinkStatusStoreHeap alloc base status reason offset)
        alloc base 0 8 0 =
      sinkStatusStoreHeap alloc base 0 reason offset := by
  have hlook0 := sinkStatusStoreHeap_lookup_self alloc base status reason offset
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    (sinkStatusStoreHeap alloc base status reason offset) alloc
    (sinkStatusStoreAlloc base status reason offset) hlook0 base 0 8 0
    (by omega)]
  apply sinkStatusStore_heap_ext
  intro id
  by_cases hid : id = alloc
  · rw [hid]
    rw [sinkStatusStore_setAlloc_lookup_same]
    rw [sinkStatusStoreHeap_lookup_self alloc base 0 reason offset]
    congr 1
    apply sinkStatusStore_alloc_ext
    · simp [sinkStatusStoreAlloc]
    · intro j
      by_cases h1 : j < base + 8 ∧ base ≤ j
      · have h1' : base ≤ j ∧ j < base + 8 := ⟨h1.2, h1.1⟩
        simp [sinkStatusStoreAlloc, h1, h1']
      · have hnot' : ¬ (base ≤ j ∧ j < base + 8) := by omega
        simp [sinkStatusStoreAlloc, h1, hnot']
    · intro j
      by_cases h1 : j < base + 8 ∧ base ≤ j
      · have hlt : base ≤ j ∧ j < base + 24 := by omega
        simp [sinkStatusStoreAlloc, h1, hlt]
      · simp [sinkStatusStoreAlloc, h1]
  · rw [sinkStatusStore_setAlloc_lookup_ne _ _ _ _ hid]
    simp [sinkStatusStoreHeap, Heap.empty, Heap.setAlloc, Heap.lookup, hid]

private theorem sinkStatusStore_runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem sinkStatusStore_runTask_stmt_seq
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem sinkStatusStore_runTask_stmt_storeField_ptr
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

private theorem sinkStatusStore_runTask_stmt_block_normal
    (p : Program) (o : ExternOracle) (F : Nat)
    (st : State) (s : Span) (body : Stmt) (st' : State)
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

private theorem sinkStatusStore_runTask_call_normal_unit
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func)
    (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .unit)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.normal st')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok (.scalar .unit)
        { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, hbody, hret, ty_beq_self, TaskRes.asExit]

/-! ## Store denotation -/

/-- The fragment stores `0` into `Outcome.status` at offset 0 while preserving
the `reason` and `offset` slot values. -/
theorem sinkStatusStore_denotation
    (alloc base status reason offset : Nat) :
    ∃ st : State,
      call sinkStatusStoreProgram ExternOracle.never 50 0
        [.singlePtr (sinkStatusStoreOutDesc alloc base) sinkOutcomeTy]
        (sinkStatusStoreStartState alloc base status reason offset) =
        .ok (.scalar .unit) st ∧
      st = { initialState with
        heap := sinkStatusStoreHeap alloc base 0 reason offset } ∧
      materializeOutcomeLayout.lookup "Outcome" =
        some ⟨24, [("status", 0), ("reason", 8), ("offset", 16)]⟩ ∧
      sinkStatusStoreProgram.globals.find? (fun g => g.name == "status_ok") =
        some ⟨"status_ok", Ty.u64, 0⟩ ∧
      (∀ k, k < 8 → st.heap.byte? alloc (base + k) = some (UInt8.ofNat 0)) ∧
      (∀ k, k < 8 → Heap.initialized st.heap alloc (base + k) = true) ∧
      (∀ j, j < base ∨ base + 8 ≤ j →
        st.heap.byte? alloc j =
          (sinkStatusStoreHeap alloc base status reason offset).byte? alloc j) := by
  let outVal : Val :=
    .singlePtr (sinkStatusStoreOutDesc alloc base) sinkOutcomeTy
  let args : List Val := [outVal]
  let heap0 : Heap := sinkStatusStoreHeap alloc base status reason offset
  let heap1 : Heap := sinkStatusStoreHeap alloc base 0 reason offset
  let st0 : State :=
    sinkStatusStoreStartState alloc base status reason offset
  let stE : State :=
    { st0 with env := Env.ofParams sinkStatusStoreFunc.params args }
  let stH : State := { stE with heap := heap1 }
  let stFinal : State := { initialState with heap := heap1 }
  have hParamEnv :
      Env.ofParams sinkStatusStoreFunc.params args =
        [⟨0, outVal, .const⟩] := by
    simp [sinkStatusStoreFunc, args, Env.ofParams]
  have hLook0 : Env.lookup stE.env 0 = some ⟨0, outVal, .const⟩ := by
    simp [stE, hParamEnv, Env.lookup]
  have hFind :
      sinkStatusStoreProgram.globals.find?
          (fun g => g.name == "status_ok") =
        some ⟨"status_ok", Ty.u64, 0⟩ := by
    simp [sinkStatusStoreProgram, sinkStatusStoreGlobals]
  have hbase :
      runTask sinkStatusStoreProgram ExternOracle.never 46
          (.expr stE (.local s100 0 (.ptr false sinkOutcomeTy))) =
        .ev (.ok outVal stE) := by
    have hlocal := runTask_expr_local sinkStatusStoreProgram
      ExternOracle.never 45 stE s100 0 (.ptr false sinkOutcomeTy)
      ⟨0, outVal, .const⟩ hLook0
    simpa [outVal] using hlocal
  have hrhs :
      runTask sinkStatusStoreProgram ExternOracle.never 46
          (.expr stE (.comptimeConst s100 Ty.u64 "status_ok")) =
        .ev (.ok (.scalar (.int false 64 0)) stE) := by
    have hval : Val.ofIntAt? Ty.u64 0 = some (.scalar (.int false 64 0)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    exact comptimeConst_eval_global sinkStatusStoreProgram ExternOracle.never
      45 stE s100 Ty.u64 "status_ok" ⟨"status_ok", Ty.u64, 0⟩
      (.scalar (.int false 64 0)) hFind rfl hval
  have hstore :
      storePtrField? sinkStatusStoreProgram
          (sinkStatusStoreOutDesc alloc base) sinkOutcomeTy "status"
          (.scalar (.int false 64 0)) stE.heap = .ok heap1 := by
    have hlook : stE.heap.lookup alloc =
        some (sinkStatusStoreAlloc base status reason offset) := by
      simpa [stE, st0, heap0, sinkStatusStoreStartState] using
        sinkStatusStoreHeap_lookup_self alloc base status reason offset
    have hbound :
        (sinkStatusStoreOutDesc alloc base).offset + 8 ≤
          (sinkStatusStoreAlloc base status reason offset).extent := by
      simp [sinkStatusStoreOutDesc, sinkStatusStoreAlloc]
    have h := sinkStatusStore_storePtrField_status stE.heap
      (sinkStatusStoreOutDesc alloc base)
      (sinkStatusStoreAlloc base status reason offset) hlook rfl hbound 0
      (by omega)
    have hste : stE.heap =
        sinkStatusStoreHeap alloc base status reason offset := by
      simp [stE, st0, sinkStatusStoreStartState]
    rw [h]
    simp only [sinkStatusStoreOutDesc]
    rw [hste, sinkStatusStore_heap_write_eq alloc base status reason offset]
  have hStoreExec :
      runTask sinkStatusStoreProgram ExternOracle.never 47
          (.stmt stE
            (.storeField s100
              (.local s100 0 (.ptr false sinkOutcomeTy)) "status"
              (.comptimeConst s100 Ty.u64 "status_ok"))) =
        .ex (.normal stH) := by
    have h := sinkStatusStore_runTask_stmt_storeField_ptr
      sinkStatusStoreProgram ExternOracle.never 46 stE s100 0
      (.ptr false sinkOutcomeTy) "status"
      (.comptimeConst s100 Ty.u64 "status_ok")
      (sinkStatusStoreOutDesc alloc base) sinkOutcomeTy
      (.scalar (.int false 64 0)) stE stE ⟨0, outVal, .const⟩ heap1
      hbase hrhs hLook0 hstore
    simpa [stH, stE] using h
  have hSkip :
      runTask sinkStatusStoreProgram ExternOracle.never 47
          (.stmt stH (.skip s100)) = .ex (.normal stH) :=
    sinkStatusStore_runTask_stmt_skip sinkStatusStoreProgram
      ExternOracle.never 46 stH s100
  have hSeq :
      runTask sinkStatusStoreProgram ExternOracle.never 48
          (.stmt stE sinkStatusStoreStmt) = .ex (.normal stH) := by
    have h := sinkStatusStore_runTask_stmt_seq sinkStatusStoreProgram
      ExternOracle.never 47 stE s100
      (.storeField s100 (.local s100 0 (.ptr false sinkOutcomeTy))
        "status" (.comptimeConst s100 Ty.u64 "status_ok"))
      (.skip s100) stH (.ex (.normal stH)) hStoreExec hSkip
    simpa [sinkStatusStoreStmt, sinkStatusStoreOutExpr] using h
  have hDefersH : stH.defers = [] := rfl
  have hBlock :
      runTask sinkStatusStoreProgram ExternOracle.never 49
          (.stmt stE
            (.block sinkStatusStoreFunc.span sinkStatusStoreFunc.body)) =
        .ex (.normal stH) := by
    have hBody : runTask sinkStatusStoreProgram ExternOracle.never 48
        (.stmt { stE with defers := [] } sinkStatusStoreFunc.body) =
        .ex (.normal stH) := by
      have hst : ({ stE with defers := [] } : State) = stE := by
        simp [stE, st0, sinkStatusStoreStartState, initialState]
      rw [hst]
      simpa [sinkStatusStoreFunc] using hSeq
    have h := sinkStatusStore_runTask_stmt_block_normal
      sinkStatusStoreProgram ExternOracle.never 47 stE
      sinkStatusStoreFunc.span sinkStatusStoreFunc.body stH hBody hDefersH
    simpa [stE] using h
  have hFunc :
      sinkStatusStoreProgram.func? 0 = some sinkStatusStoreFunc := by
    simp [sinkStatusStoreProgram, sinkStatusStoreFunc, Program.func?]
  have hLen : args.length = sinkStatusStoreFunc.params.length := by
    simp [args, sinkStatusStoreFunc]
  have hBodyCall : runTask sinkStatusStoreProgram ExternOracle.never 49
      (.stmt { st0 with env := Env.ofParams sinkStatusStoreFunc.params args, defers := [] }
        (Stmt.block sinkStatusStoreFunc.span sinkStatusStoreFunc.body)) =
      .ex (.normal stH) := by
    have hst2 : ({ st0 with env := Env.ofParams sinkStatusStoreFunc.params args, defers := [] } : State) = stE := by
      simp [stE, st0, sinkStatusStoreStartState, initialState]
    simpa [hst2] using hBlock
  have hCallRun :
      runTask sinkStatusStoreProgram ExternOracle.never 50
          (.call 0 args st0) =
        .run (.ok (.scalar .unit) stFinal) := by
    have h := sinkStatusStore_runTask_call_normal_unit
      sinkStatusStoreProgram ExternOracle.never 49 0 args st0
      sinkStatusStoreFunc stH hFunc hLen rfl hBodyCall
    have hstate :
        ({ stH with env := st0.env, defers := st0.defers } : State) =
          stFinal := by
      simp [stH, stE, st0, sinkStatusStoreStartState, stFinal, initialState]
    simpa [hstate] using h
  have hCall :
      call sinkStatusStoreProgram ExternOracle.never 50 0
          [outVal] st0 = .ok (.scalar .unit) stFinal := by
    simp only [call]
    rw [show ([outVal] : List Val) = args from rfl, hCallRun]
    rfl
  have hLayout :
      materializeOutcomeLayout.lookup "Outcome" =
        some ⟨24, [("status", 0), ("reason", 8), ("offset", 16)]⟩ := by
    simp [materializeOutcomeLayout, LayoutTable.lookup, lookupPair?]
  refine ⟨stFinal, ?_, rfl, hLayout, hFind, ?_, ?_, ?_⟩
  · simpa [args, outVal, st0, stFinal] using hCall
  · intro k hk
    have h := sinkStatusStoreHeap_byte_range alloc base 0 reason offset k hk
    simpa [stFinal] using h
  · intro k hk
    have h := sinkStatusStoreHeap_init_range alloc base 0 reason offset k hk
    simpa [stFinal] using h
  · intro j hj
    have hlook1 := sinkStatusStoreHeap_lookup_self alloc base 0 reason offset
    have hlook0 := sinkStatusStoreHeap_lookup_self alloc base status reason offset
    have hbytes := sinkStatusStoreAlloc_bytes_preserved base status reason offset j hj
    have hsame_in :
        (sinkStatusStoreAlloc base 0 reason offset).inBounds j =
          (sinkStatusStoreAlloc base status reason offset).inBounds j := by
      simp [Alloc.inBounds, sinkStatusStoreAlloc]
    simp only [stFinal, Heap.byte?]
    rw [hlook1, hlook0]
    simp only [Option.bind_some]
    rw [← hsame_in]
    by_cases hin :
        (sinkStatusStoreAlloc base 0 reason offset).inBounds j = true
    · simp [hin, hbytes]
    · have hf :
          (sinkStatusStoreAlloc base 0 reason offset).inBounds j = false := by
        cases h :
            (sinkStatusStoreAlloc base 0 reason offset).inBounds j <;> simp_all
      simp [hf]

/-- Concrete witness with sentinel `reason` and `offset` slots. -/
theorem sinkStatusStore_witness_sentinel :
    ∃ st : State,
      call sinkStatusStoreProgram ExternOracle.never 50 0
        [.singlePtr (sinkStatusStoreOutDesc 0 0) sinkOutcomeTy]
        (sinkStatusStoreStartState 0 0 7 0xA5A5A5A5A5A5A5A5 0x5A5A5A5A5A5A5A5A) =
        .ok (.scalar .unit) st ∧
      st.heap = sinkStatusStoreHeap 0 0 0 0xA5A5A5A5A5A5A5A5 0x5A5A5A5A5A5A5A5A ∧
      ∃ a, st.heap.lookup 0 = some a ∧
        a.bytes 0 = (0 : UInt8) ∧
        a.bytes 8 = UInt8.ofNat 0xA5 ∧
        a.bytes 16 = UInt8.ofNat 0x5A := by
  obtain ⟨st, hcall, hst, -⟩ :=
    sinkStatusStore_denotation 0 0 7 0xA5A5A5A5A5A5A5A5 0x5A5A5A5A5A5A5A5A
  refine ⟨st, hcall, ?_, ?_⟩
  · rw [hst]
  · rw [hst]
    refine ⟨sinkStatusStoreAlloc 0 0 0xA5A5A5A5A5A5A5A5 0x5A5A5A5A5A5A5A5A,
      ?_, ?_, ?_, ?_⟩
    · simp [sinkStatusStoreHeap, Heap.setAlloc, Heap.lookup]
    · decide
    · decide
    · decide

#print axioms sinkStatusStorePins_count
#print axioms sinkStatusStorePins_digests
#print axioms sinkStatusStore_program_wf
#print axioms sinkStatusStore_denotation
#print axioms sinkStatusStore_witness_sentinel

end Zjson.Theory.ZigSubset.SourceClosure
