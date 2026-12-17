/-
Source denotation of the shipped aligned pointer store helper
`storeWord` (`python/src/zigolean_dumps.zig:1102-1104`), the
`@as(*align(1) u64, @ptrCast(p)).* = word` store form used by the encoder's
hot writers and by `escapeBodyFrom`'s eight-byte clean-word store.

The assignment target is a dereference of a pointer cast expression rather
than a local path; the JsonSurface parser represents it as a `derefExpr`
lvalue, and the Z0 source encoder lowers it to a checked `store` through the
`@as` ascription of the `@ptrCast` result. The denotation theorem proves the
little-endian eight-byte write at the source pointer offset, preserves every
other allocation and every byte outside the written range, and initializes
the written bytes; concrete witnesses check the byte order and the frame.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def alignStoreSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Pinned source slice -/

/-- Exact text of `storeWord` (`python/src/zigolean_dumps.zig:1102-1104`),
sha256 `9cf03842…db23e`. -/
def storeWordDumpsSourceText : String :=
  "inline fn storeWord(p: [*]u8, word: u64) void {\n" ++
  "    @as(*align(1) u64, @ptrCast(p)).* = word;\n" ++
  "}\n"

def storeWordDumpsSha256 : String :=
  "9cf03842f9660187ba3499ec5004a74f581820a60328219a8c8606d2f52db23e"

/-- Exact removed wall-row anchor line
(`python/src/zigolean_dumps.zig:811`), sha256 `e016da92…ac967`. -/
def alignedStoreAnchorDumpsSourceText : String :=
  "                @as(*align(1) u64, @ptrCast(self.p)).* = word;\n"

def alignedStoreAnchorDumpsSha256 : String :=
  "e016da92c6afe89cede7ba94635f60f0cbd265dad9a5d23d56b893c74cbac967"

def stdAlignStorePins : List SourcePin :=
  [ ⟨"storeWord", "python/src/zigolean_dumps.zig", 1102, 1104,
      storeWordDumpsSourceText, storeWordDumpsSha256⟩,
    ⟨"escapeBodyFrom aligned store anchor", "python/src/zigolean_dumps.zig",
      811, 811, alignedStoreAnchorDumpsSourceText,
      alignedStoreAnchorDumpsSha256⟩ ]

theorem stdAlignStorePins_count : stdAlignStorePins.length = 2 := by
  decide

private def alignStoreDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem stdAlignStorePins_digests :
    stdAlignStorePins.all (fun p => alignStoreDigestShape p.sha256) = true := by
  decide

/-! ## Exact source encoding -/

private def storeWordCtx : EncCtx :=
  { spans := alignStoreSpans }

def storeWordPtrExpr : Expr :=
  .cast s100 .ascribe (.ptr false Ty.u64)
    (.cast s100 .ptrCast (.ptr false Ty.u64)
      (.local s100 0 (.manyPtr false Ty.u8)))

def storeWordStoreStmt : Stmt :=
  .store s100 storeWordPtrExpr
    (.intLit s100 Ty.usize 0)
    (.local s100 1 Ty.u64)

def storeWordFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .manyPtr false Ty.u8⟩, ⟨s100, 1, Ty.u64⟩]
    ret := Ty.unit
    body := .seq s100 storeWordStoreStmt (.skip s100) }

def storeWordProgram : Program :=
  { funcs := [storeWordFunc], externs := [], asserts := [], entry := 0,
    layout := [], globals := [], tables := [] }

#guard (match encodeSourceExt? storeWordCtx storeWordDumpsSourceText with
  | some p =>
      p.funcs == [storeWordFunc] &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == storeWordProgram.entry &&
        p.layout == storeWordProgram.layout &&
        p.globals == storeWordProgram.globals &&
        p.tables == storeWordProgram.tables
  | none => false)

/-! ## Operational unfolding helpers -/

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_stmt_store_singlePtr
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State) (s : Span)
    (base idx rhs : Expr) (d : PtrDesc) (elem : Ty)
    (vv : Val) (st1 st2 st3 : State) (h' : Heap)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) =
      .ev (.ok (.scalar (.int false 64 0)) st2))
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok vv st3))
    (hwrite : PtrOps.writeVal? d elem st3.heap 0 vv = .ok h') :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.normal { st3 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hrhs,
    Val.asNat?, hwrite]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_block_normal
    (p : Program) (o : ExternOracle) (F : Nat)
    (st : State) (s : Span) (body : Stmt) (st' : State)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.normal st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.normal { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers,
    runTask_defers_nil_succ]

private theorem runTask_call_normal_unit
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
  simp [hfunc, hlen, TaskRes.asExit, hbody, hret, ty_beq_self]

/-! ## Program denotation -/

theorem storeWord_program_wf : storeWordProgram.wf = true := by
  decide

theorem storeWord_program_denotation
    (alloc base val : Nat) (h : Heap) (a : Alloc)
    (hlook : h.lookup alloc = some a)
    (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    call storeWordProgram ExternOracle.never 8 0
        [.manyPtr { alloc := alloc, offset := base, elem := .u8,
                    isConst := false, many := true } Ty.u8,
         .scalar (.int false 64 val)]
        { initialState with heap := h } =
      .ok (.scalar .unit)
        { initialState with heap := parserHeapWrite h alloc base val 8 } := by
  let p : Program := storeWordProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := storeWordFunc
  let pDesc : PtrDesc :=
    { alloc := alloc, offset := base, elem := .u8, isConst := false,
      many := true }
  let ptrDesc : PtrDesc :=
    { alloc := alloc, offset := base, elem := .u64, isConst := false,
      many := false }
  let pVal : Val := .manyPtr pDesc Ty.u8
  let ptrVal : Val := .singlePtr ptrDesc Ty.u64
  let wordVal : Val := .scalar (.int false 64 val)
  let zeroVal : Val := .scalar (.int false 64 0)
  let st0 : State := { initialState with heap := h }
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [pVal, wordVal], defers := [] }
  let stStore : State :=
    { stEntry with heap := parserHeapWrite h alloc base val 8 }
  have hpenv : Env.ofParams f.params [pVal, wordVal] =
      [⟨0, pVal, .const⟩, ⟨1, wordVal, .const⟩] := by
    simp [f, storeWordFunc, Env.ofParams]
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, pVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hlook1 : Env.lookup stEntry.env 1 = some ⟨1, wordVal, .const⟩ := by
    simp [stEntry, hpenv, Env.lookup]
  have hLocalP : runTask p o 2
      (.expr stEntry (.local s100 0 (.manyPtr false Ty.u8))) =
      .ev (.ok pVal stEntry) :=
    runTask_expr_local p o 1 stEntry s100 0 (.manyPtr false Ty.u8)
      ⟨0, pVal, .const⟩ hlook0
  have hCastPtr : evalCast .ptrCast (.ptr false Ty.u64) pVal =
      .ok ptrVal := by
    simp [evalCast, pVal, ptrVal, pDesc, ptrDesc, Ty.u8, Ty.u64,
      Ty.toCoreTy?]
  have hPtrCast : runTask p o 3
      (.expr stEntry
        (.cast s100 .ptrCast (.ptr false Ty.u64)
          (.local s100 0 (.manyPtr false Ty.u8)))) =
      .ev (.ok ptrVal stEntry) :=
    runTask_expr_cast p o 2 stEntry s100 .ptrCast (.ptr false Ty.u64)
      (.local s100 0 (.manyPtr false Ty.u8)) pVal stEntry ptrVal
      hLocalP hCastPtr
  have hCastAscribe : evalCast .ascribe (.ptr false Ty.u64) ptrVal =
      .ok ptrVal := by
    simp [evalCast, ptrVal, ptrDesc, Val.hasTy, Val.ty?, ty_beq_self]
  have hBase : runTask p o 4
      (.expr stEntry storeWordPtrExpr) =
      .ev (.ok ptrVal stEntry) := by
    have h := runTask_expr_cast p o 3 stEntry s100 .ascribe
      (.ptr false Ty.u64)
      (.cast s100 .ptrCast (.ptr false Ty.u64)
        (.local s100 0 (.manyPtr false Ty.u8)))
      ptrVal stEntry ptrVal hPtrCast hCastAscribe
    simpa [storeWordPtrExpr] using h
  have hZeroVal : Val.ofIntAt? Ty.usize 0 = some zeroVal := by
    simp [zeroVal, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize]
  have hIdx : runTask p o 4
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok zeroVal stEntry) :=
    runTask_expr_intLit p o 3 stEntry s100 Ty.usize 0 zeroVal hZeroVal
  have hWord : runTask p o 4
      (.expr stEntry (.local s100 1 Ty.u64)) =
      .ev (.ok wordVal stEntry) :=
    runTask_expr_local p o 3 stEntry s100 1 Ty.u64
      ⟨1, wordVal, .const⟩ hlook1
  have hWrite : PtrOps.writeVal? ptrDesc Ty.u64 h 0 wordVal =
      .ok (parserHeapWrite h alloc base val 8) :=
    writeVal_u64_at h alloc base val a hlook hval hbound
  have hStore : runTask p o 5
      (.stmt stEntry storeWordStoreStmt) =
      .ex (.normal stStore) := by
    have h := runTask_stmt_store_singlePtr p o 4 stEntry s100
      storeWordPtrExpr (.intLit s100 Ty.usize 0) (.local s100 1 Ty.u64)
      ptrDesc Ty.u64 wordVal stEntry stEntry stEntry
      (parserHeapWrite h alloc base val 8) hBase hIdx hWord hWrite
    simpa [storeWordStoreStmt, stStore] using h
  have hSkip : runTask p o 5 (.stmt stStore (.skip s100)) =
      .ex (.normal stStore) := by
    rw [runTask.eq_def]
  have hSeq : runTask p o 6
      (.stmt stEntry (.seq s100 storeWordStoreStmt (.skip s100))) =
      .ex (.normal stStore) :=
    runTask_stmt_seq p o 5 stEntry s100 storeWordStoreStmt (.skip s100)
      stStore (.ex (.normal stStore)) hStore hSkip
  have hBlock : runTask p o 7
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.normal stStore) := by
    have hb : runTask p o 6
        (.stmt { stEntry with defers := [] }
          storeWordFunc.body) =
        .ex (.normal stStore) := by
      have hdef : { stEntry with defers := [] } = stEntry := by
        simp [stEntry]
      rw [hdef]
      simpa [f, storeWordFunc] using hSeq
    have hd : stStore.defers = [] := by simp [stStore, stEntry]
    have h := runTask_stmt_block_normal p o 5 stEntry f.span f.body stStore
      hb hd
    simpa [stEntry] using h
  have hfunc : p.func? 0 = some f := by
    simp [p, storeWordProgram, f, storeWordFunc, Program.func?]
  have hCallRun : runTask p o 8 (.call 0 [pVal, wordVal] st0) =
      .run (.ok (.scalar .unit)
        { stStore with env := st0.env, defers := st0.defers }) := by
    have hblockCall : runTask p o 7
        (.stmt { st0 with
            env := Env.ofParams f.params [pVal, wordVal], defers := [] }
          (Stmt.block f.span f.body)) =
        .ex (.normal stStore) := by
      simpa [stEntry] using hBlock
    have hret : f.ret = .unit := rfl
    exact runTask_call_normal_unit p o 7 0 [pVal, wordVal] st0 f stStore
      hfunc rfl hret hblockCall
  have hCall : call p o 8 0 [pVal, wordVal] st0 =
      .ok (.scalar .unit)
        { initialState with heap := parserHeapWrite h alloc base val 8 } := by
    have hfinal : { stStore with env := st0.env, defers := st0.defers } =
        { initialState with heap := parserHeapWrite h alloc base val 8 } := by
      simp [stStore, stEntry, st0, initialState]
    simp only [call]
    rw [hCallRun]
    simp [hfinal, TaskRes.asRun]
  simpa [p, o, pVal, wordVal, st0, pDesc] using hCall

/-! ## Ownership, lifetime, and frame obligations -/

theorem parserHeapWrite_lookup_other (h : Heap) (id id' base v n : Nat)
    (hne : id' ≠ id) :
    (parserHeapWrite h id base v n).lookup id' = h.lookup id' := by
  unfold parserHeapWrite
  cases hlook : h.lookup id with
  | none => simp [hlook]
  | some a =>
      simp [hlook, Heap.setAlloc, Heap.lookup, hne]

theorem parserHeapWrite_byte_other (h : Heap) (id id' base v n j : Nat)
    (hne : id' ≠ id) :
    (parserHeapWrite h id base v n).byte? id' j = h.byte? id' j := by
  unfold parserHeapWrite
  cases hlook : h.lookup id with
  | none => simp [hlook]
  | some a =>
      simp [hlook, Heap.setAlloc, Heap.lookup, Heap.byte?, hne]

theorem parserHeapWrite_byte_outside (h : Heap) (id base v n j : Nat)
    (hout : ¬ (base ≤ j ∧ j < base + n)) :
    (parserHeapWrite h id base v n).byte? id j = h.byte? id j := by
  unfold parserHeapWrite Heap.byte? Heap.lookup Heap.setAlloc
  cases hlook : h.allocs id with
  | none => simp [hlook]
  | some a =>
      have hout' : ¬ (j < base + n ∧ base ≤ j) := by omega
      simp [hlook, hout', Alloc.inBounds]

theorem parserHeapWrite_initialized_inside (h : Heap) (id base v n j : Nat)
    (a : Alloc) (hlook : h.lookup id = some a)
    (hbound : base + n ≤ a.extent) (hl : base ≤ j) (hr : j < base + n) :
    (parserHeapWrite h id base v n).initialized id j = true := by
  have hlook' : h.allocs id = some a := by simpa [Heap.lookup] using hlook
  have hlt : j < a.extent := Nat.lt_of_lt_of_le hr hbound
  unfold parserHeapWrite Heap.initialized Heap.lookup Heap.setAlloc
    Alloc.readable Alloc.inBounds
  simp [hlook', hl, hr, hlt]

theorem parserHeapWrite_preserves_live_other (h : Heap) (id id' base v n : Nat)
    (hne : id' ≠ id) :
    (parserHeapWrite h id base v n).live id' = h.live id' := by
  simp [Heap.live, parserHeapWrite_lookup_other h id id' base v n hne]

/-! ## Concrete non-vacuity witnesses -/

private def swAlloc : Alloc :=
  { extent := 16
    bytes := fun j => if j < 16 then 0xAA else 0
    init := fun j => decide (j < 16) }

private def swHeap : Heap := Heap.empty.setAlloc 0 swAlloc

private def swWord : Nat := 0x1122334455667788

theorem witness_storeWord_little_endian :
    ∃ st,
      call storeWordProgram ExternOracle.never 8 0
          [.manyPtr { alloc := 0, offset := 4, elem := .u8,
                      isConst := false, many := true } Ty.u8,
           .scalar (.int false 64 swWord)]
          { initialState with heap := swHeap } =
        .ok (.scalar .unit) st ∧
      st.heap.byte? 0 4 = some 0x88 ∧
      st.heap.byte? 0 5 = some 0x77 ∧
      st.heap.byte? 0 6 = some 0x66 ∧
      st.heap.byte? 0 7 = some 0x55 ∧
      st.heap.byte? 0 8 = some 0x44 ∧
      st.heap.byte? 0 9 = some 0x33 ∧
      st.heap.byte? 0 10 = some 0x22 ∧
      st.heap.byte? 0 11 = some 0x11 ∧
      st.heap.byte? 0 3 = some 0xAA ∧
      st.heap.byte? 0 12 = some 0xAA ∧
      Heap.initialized st.heap 0 4 = true ∧
      Heap.initialized st.heap 0 11 = true := by
  let st : State :=
    { initialState with heap := parserHeapWrite swHeap 0 4 swWord 8 }
  have hlook : swHeap.lookup 0 = some swAlloc := by
    simp [swHeap, swAlloc, Heap.setAlloc, Heap.lookup, Heap.empty]
  have hbound : 4 + 8 ≤ swAlloc.extent := by decide
  have hcall := storeWord_program_denotation 0 4 swWord swHeap swAlloc
    hlook (by decide) hbound
  refine ⟨st, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [st, swHeap, swWord, swAlloc] using hcall
  all_goals decide

#print axioms stdAlignStorePins_count
#print axioms stdAlignStorePins_digests
#print axioms storeWord_program_wf
#print axioms storeWord_program_denotation
#print axioms parserHeapWrite_lookup_other
#print axioms parserHeapWrite_byte_other
#print axioms parserHeapWrite_byte_outside
#print axioms parserHeapWrite_initialized_inside
#print axioms parserHeapWrite_preserves_live_other
#print axioms witness_storeWord_little_endian

end Zjson.Theory.ZigSubset.SourceClosure
