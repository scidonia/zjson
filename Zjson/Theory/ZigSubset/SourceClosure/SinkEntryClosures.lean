/-
Source-level closure of the sink entry and adapter slices
(`python/src/zigolean_sink.zig`):

* `sink.Ctx`: the shipped `fn Ctx(comptime S: type) type` container is parsed
  from its pinned slice and its returned struct fields resolve to the context
  schema used by the walker model; the field offsets are the externally
  supplied x86-64 plain-struct layout fact.
* `sink.sinkFail`: the shipped inline failure writer is source-encoded with
  `c` instantiated at the `Ctx` pointer type; the Z0 body stores the optional
  error value through `c.sink_error.*` and returns `walk_failed = 4`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.JsonSurface.Syntax
open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def sinSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## `sink.Ctx` container source refinement -/

/-- The `Fail` error set of `zigolean_dom`/`zigolean_sink`. -/
def sinkFailTy : Ty := .errorUnion [0, 1, 2] .unit

/-- Model representation fact for the optional error-set cell `?Fail`: it is
an eight-byte packed slot whose value 0 is null and whose `code + 1` value is
a present error code, alongside the externally supplied `Ctx` layout table. -/
def sinkOptFailCellBytes : Nat := 8

/-- The concrete sink type parameter used for the generic context container. -/
def sinkParamTy : Ty := .strct "Sink" false []

/-- The context container fields at `comptime S` instantiated to `sTy`. -/
def sinkCtxFields (sTy : Ty) : List (String × Ty) :=
  [("sink", .ptr false sTy),
   ("win", .manyPtr true Ty.u8),
   ("n", Ty.u64),
   ("b", .manyPtr true Ty.u8),
   ("ep", .manyPtr true Ty.u32),
   ("xp", .manyPtr true Ty.u32),
   ("nxp", Ty.u64),
   ("depth_lim", Ty.u64),
   ("k", Ty.u64),
   ("xj", Ty.u64),
   ("any_hi", .bool),
   ("refuse_reason", .ptr false Ty.u64),
   ("refuse_offset", .ptr false Ty.u64),
   ("sink_error", .ptr false (.optional sinkFailTy)),
   ("err", .ptr false loadsErrorTy)]

/-- The generic context structure at parameter `sTy`. -/
def sinkCtxTy (sTy : Ty) : Ty := .strct "Ctx" false (sinkCtxFields sTy)

/-- The externally supplied x86-64 plain-struct layout of `Ctx(S)`: each
field occupies its natural alignment slot, with `sink_error` at byte 104 and
`err` at byte 112. -/
def sinkCtxLayout : LayoutTable :=
  [("Ctx", ⟨120,
     [("sink", 0), ("win", 8), ("n", 16), ("b", 24), ("ep", 32),
      ("xp", 40), ("nxp", 48), ("depth_lim", 56), ("k", 64), ("xj", 72),
      ("any_hi", 80), ("refuse_reason", 88), ("refuse_offset", 96),
      ("sink_error", 104), ("err", 112)]⟩)]

/-- Extract the returned struct's field declarations from a parsed `Ctx`
body: a single `return struct { ... };` statement. -/
private def ctxReturnFields?
    (b : Zjson.JsonSurface.Syntax.Block) :
    Option (List (String × Zjson.JsonSurface.Syntax.Ty)) :=
  match b.stmts.toList with
  | [Zjson.JsonSurface.Syntax.Stmt.ret _
      (some (Zjson.JsonSurface.Syntax.Expr.anonStruct _ _ items))] =>
      some (items.toList.filterMap fun it =>
        match it with
        | Zjson.JsonSurface.Syntax.StructItem.field
            (Zjson.JsonSurface.Syntax.FieldDecl.mk name _ ty _ _) =>
            some (name, ty)
        | Zjson.JsonSurface.Syntax.StructItem.fnDecl _ => none)
  | _ => none

private def resolveCtxFieldList (types : List (String × Ty)) :
    List (String × Zjson.JsonSurface.Syntax.Ty) →
    Except String (List (String × Ty))
  | [] => .ok []
  | (n, st) :: rest =>
      match resolveEncTy types st, resolveCtxFieldList types rest with
      | .ok t, .ok ts => .ok ((n, t) :: ts)
      | .error msg, _ => .error msg
      | _, .error msg => .error msg

/-- Parse the pinned `Ctx` slice and resolve its struct field types at the
supplied named-type environment. -/
private def parseCtxFields (types : List (String × Ty)) :
    Option (List (String × Ty)) :=
  match Zjson.JsonSurface.Syntax.parseExt sinkCtxSourceText with
  | .error _ => none
  | .ok m =>
      match m.items.toList.findSome? (fun it =>
          match it with
          | Zjson.JsonSurface.Syntax.Item.fnItem
              (Zjson.JsonSurface.Syntax.FnDecl.mk "Ctx" _ _ (some b) _ _ _ _ _) =>
              ctxReturnFields? b
          | _ => none) with
      | none => none
      | some fields =>
          match resolveCtxFieldList types fields with
          | .ok xs => some xs
          | .error _ => none

private def sinkCtxSourceTypes : List (String × Ty) :=
  [("S", sinkParamTy), ("Fail", sinkFailTy), ("LoadsError", loadsErrorTy)]

-- The parsed slice resolves to the exact `Ctx` field schema used by the model.
#guard parseCtxFields sinkCtxSourceTypes == some (sinkCtxFields sinkParamTy)

/-- The resolved `Ctx` field schema has the shipped field order, the optional
error pointer field at the layout's offset 104, and the `LoadsError` pointer
field at offset 112. -/
theorem sinkCtx_source_refinement :
    (sinkCtxFields sinkParamTy).length = 15 ∧
    (sinkCtxFields sinkParamTy).map Prod.fst =
      ["sink", "win", "n", "b", "ep", "xp", "nxp", "depth_lim", "k", "xj",
       "any_hi", "refuse_reason", "refuse_offset", "sink_error", "err"] ∧
    ((lookupPair? (sinkCtxFields sinkParamTy) "sink_error" ==
      some (.ptr false (.optional sinkFailTy))) = true) ∧
    ((lookupPair? (sinkCtxFields sinkParamTy) "err" ==
      some (.ptr false loadsErrorTy)) = true) ∧
    ((sinkCtxLayout.lookup "Ctx").map LayoutEntry.size == some 120) = true ∧
    ((sinkCtxLayout.lookup "Ctx").bind
      (fun e => lookupPair? e.offsets "sink_error") == some 104) = true ∧
    ((sinkCtxLayout.lookup "Ctx").bind
      (fun e => lookupPair? e.offsets "err") == some 112) = true := by
  decide

/-! ## `sink.sinkFail` source denotation -/

private def sinkCtxPtrTy : Ty := .ptr false (sinkCtxTy sinkParamTy)
private def sinkOptFailTy : Ty := .optional sinkFailTy

private def ctxDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

private def cellDesc : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u64, isConst := false, many := false }

private def sinkCtxStartAlloc : Alloc :=
  { extent := 120,
    bytes := fun j =>
      if 104 ≤ j ∧ j < 112 then
        UInt8.ofNat (Nat.shiftRight (2 ^ 32) (8 * (j - 104)))
      else 0,
    init := fun j => decide (104 ≤ j ∧ j < 112) }

private def sinkCtxStartHeap : Heap :=
  (Heap.empty.setAlloc 0 sinkCtxStartAlloc).setAlloc 1 (Alloc.empty 8)

private def sinkCtxStartState : State :=
  { initialState with heap := sinkCtxStartHeap }

private def sinkFailBaseExpr : Expr :=
  .field s100 (.ptr false sinkOptFailTy)
    (.local s100 0 sinkCtxPtrTy) "sink_error"

private def sinkFailRhsExpr : Expr :=
  .cast s100 .ascribe sinkOptFailTy
    (.local s100 1 sinkFailTy)

private def sinkFailStoreStmt : Stmt :=
  .store s100 sinkFailBaseExpr (.intLit s100 Ty.usize 0) sinkFailRhsExpr

private def sinkFailRetStmt : Stmt :=
  .ret s100 (.comptimeConst s100 Ty.cInt "walk_failed")

def sinkFailFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, sinkCtxPtrTy⟩, ⟨s100, 1, sinkFailTy⟩]
    ret := Ty.cInt
    body := .seq s100 sinkFailStoreStmt sinkFailRetStmt }

def sinkFailProgram : Program :=
  { funcs := [sinkFailFunc], externs := [], asserts := [], entry := 0,
    layout := sinkCtxLayout,
    globals := [⟨"walk_failed", Ty.cInt, 4⟩],
    tables := [] }

private def sinkFailCtx : EncCtx :=
  { types := [("Fail", sinkFailTy), ("LoadsError", loadsErrorTy)],
    globals := [⟨"walk_failed", Ty.cInt, 4⟩],
    layout := sinkCtxLayout,
    anytypeParams := [("sinkFail", "c", sinkCtxPtrTy)],
    spans := sinSpans }

#guard (match encodeSourceExt? sinkFailCtx sinkFailSourceText with
  | some p =>
      p.funcs == sinkFailProgram.funcs &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == sinkFailProgram.entry &&
        p.layout == sinkFailProgram.layout &&
        p.globals == sinkFailProgram.globals &&
        p.tables == sinkFailProgram.tables
  | none => false)

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_expr_field_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (ty : Ty)
    (x : LocalId) (bty : Ty) (name : String)
    (d : PtrDesc) (elemTy : Ty) (v : Val)
    (hbase : runTask p o fuel (.expr st (.local s x bty)) =
      .ev (.ok (.singlePtr d elemTy) st1))
    (hread : readPtrField? p d elemTy name st1.heap = .ok v) :
    runTask p o (fuel + 1) (.expr st (.field s ty (.local s x bty) name)) =
      .ev (.ok v st1) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hbase, hread]

private theorem runTask_stmt_store_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 st2 st3 : State) (s : Span)
    (base idx rhs : Expr) (d : PtrDesc) (elem : Ty)
    (vi vv : Val) (h' : Heap)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) = .ev (.ok vi st2))
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok vv st3))
    (hi0 : vi.asNat? = some 0)
    (hw : PtrOps.writeVal? d elem st3.heap 0 vv = .ok h') :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.normal { st3 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hrhs, hi0, hw]

private theorem sinkCtxStartHeap_lookup0 :
    sinkCtxStartHeap.lookup 0 = some sinkCtxStartAlloc := by
  simp [sinkCtxStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem sinkCtxStartHeap_lookup1 :
    sinkCtxStartHeap.lookup 1 = some (Alloc.empty 8) := by
  simp [sinkCtxStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem sinkCtxStartAlloc_bytes (j : Nat) :
    sinkCtxStartAlloc.bytes j =
      if 104 ≤ j ∧ j < 112 then
        UInt8.ofNat (Nat.shiftRight (2 ^ 32) (8 * (j - 104)))
      else 0 := rfl

private theorem sinkCtxStartAlloc_init (j : Nat) :
    sinkCtxStartAlloc.init j = decide (104 ≤ j ∧ j < 112) := rfl

private def sinkCtxFieldDesc : PtrDesc :=
  { alloc := 0, offset := 104, elem := .ptr false .u8,
    isConst := false, many := false }

private theorem sinkCtxStartAlloc_bytesNat :
    Ptr.bytesNat sinkCtxStartAlloc 104 8 = 2 ^ 32 := by
  decide

private theorem sinkCtxFieldReadNat :
    Ptr.read?
        { alloc := 0, offset := 104, elem := .ptr false .u8,
          isConst := false, many := false }
        sinkCtxStartHeap 0 = .ok (2 ^ 32) := by
  have hfault : Ptr.readFault?
      { alloc := 0, offset := 104, elem := .ptr false .u8,
        isConst := false, many := false }
      sinkCtxStartHeap 0 = none := by
    decide
  unfold Ptr.read?
  rw [hfault]
  have hbytes : (Zjson.Core.Ty.ptr false Zjson.Core.Ty.u8).bytes = 8 := rfl
  simp [sinkCtxFieldDesc, sinkCtxStartHeap_lookup0, hbytes,
    sinkCtxStartAlloc_bytesNat]

private theorem sinkOptFail_ofIntAt :
    Val.ofIntAt? (.ptr false sinkOptFailTy) 4294967296 =
      some (.singlePtr cellDesc sinkOptFailTy) := by
  unfold Val.ofIntAt? Val.decodePackedPtr?
  simp [sinkOptFailTy, sinkFailTy, Ty.toCoreTy?, cellDesc]

private theorem sinkCtxFieldReadVal :
    PtrOps.readVal?
        { alloc := 0, offset := 104, elem := .ptr false .u8,
          isConst := false, many := false }
        (.ptr false sinkOptFailTy) sinkCtxStartHeap 0 =
      .ok (.singlePtr cellDesc sinkOptFailTy) := by
  unfold PtrOps.readVal?
  have hdesc :
      ({ alloc := 0, offset := 104, elem := .ptr false .u8,
          isConst := false, many := false } : PtrDesc).elem.bytes = 8 := rfl
  rw [hdesc]
  simp [Ty.byteSize?, sinkCtxFieldReadNat, sinkOptFail_ofIntAt]

private theorem sinkCtxFieldReadVal_unfolded :
    PtrOps.readVal?
        { alloc := 0, offset := 104, elem := .ptr false .u8,
          isConst := false, many := false }
        (.ptr false (.optional (.errorUnion [0, 1, 2] .unit)))
        sinkCtxStartHeap 0 =
      .ok (.singlePtr
        { alloc := 1, offset := 0, elem := .u64, isConst := false, many := false }
        (.optional (.errorUnion [0, 1, 2] .unit))) := by
  simpa only [sinkOptFailTy, sinkFailTy, cellDesc] using sinkCtxFieldReadVal

private theorem sinkCtxReadField :
    readPtrField? sinkFailProgram ctxDesc (sinkCtxTy sinkParamTy) "sink_error"
      sinkCtxStartHeap = .ok (.singlePtr cellDesc sinkOptFailTy) := by
  unfold readPtrField?
  simp [sinkFailProgram, sinkCtxLayout, sinkCtxTy, sinkCtxFields, sinkParamTy,
    ctxDesc, cellDesc, sinkOptFailTy, sinkFailTy, LayoutTable.lookup,
    lookupPair?, Ty.byteSize?, Ty.toCoreTy?,
    ptrFieldOK, liftAccessExcept, sinkCtxFieldDesc,
    sinkCtxFieldReadVal_unfolded]

private theorem sinkFail_optional_write (k : Nat) (hk : k < 3) :
    PtrOps.writeVal? cellDesc sinkOptFailTy sinkCtxStartHeap 0
        (.opt sinkFailTy (some (.err sinkFailTy k))) =
      .ok (heapWrite sinkCtxStartHeap 1 0 (k + 1) 8) := by
  have hpack : PtrOps.packedAt? (.optional (.errorUnion [0, 1, 2] .unit))
      (.opt (.errorUnion [0, 1, 2] .unit)
        (some (.err (.errorUnion [0, 1, 2] .unit) k))) = some (k + 1) := by
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> decide
  have hle : k + 1 ≤ 2 ^ 64 - 1 := by omega
  have hfault : Ptr.writeFault? cellDesc sinkCtxStartHeap 0 = none := by
    decide
  have hwrite : Ptr.write? cellDesc sinkCtxStartHeap 0 (k + 1) =
      .ok (Ptr.storeLoop sinkCtxStartHeap 1 0 (k + 1) 8 0) := by
    unfold Ptr.write?
    rw [hfault]
    simp [cellDesc]
  have hstore := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    sinkCtxStartHeap 1 (Alloc.empty 8) sinkCtxStartHeap_lookup1
    0 (k + 1) 8 0 (Nat.zero_le 8)
  rw [hstore] at hwrite
  have hheap :
      (sinkCtxStartHeap.setAlloc 1
        { Alloc.empty 8 with
          bytes := fun j =>
            if j < 0 + 8 ∧ 0 + 0 ≤ j then
              UInt8.ofNat (Nat.shiftRight (k + 1) (8 * (j - 0)))
            else (Alloc.empty 8).bytes j,
          init := fun j =>
            if j < 0 + 8 ∧ 0 + 0 ≤ j then true else (Alloc.empty 8).init j }) =
        heapWrite sinkCtxStartHeap 1 0 (k + 1) 8 := by
    simp [heapWrite, sinkCtxStartHeap_lookup1, Alloc.empty]
  unfold PtrOps.writeVal?
  simp only [sinkOptFailTy, sinkFailTy]
  have hb : (Ty.optional (.errorUnion [0, 1, 2] .unit)).byteSize? = some 8 := rfl
  have hc : cellDesc.elem.bytes = 8 := rfl
  simp [hb, hc, hpack, hle, hwrite]
  simpa [Alloc.empty] using hheap

theorem sinkFail_program_denotation (k : Nat) (hk : k < 3) :
    ∃ v st, call sinkFailProgram ExternOracle.never 14 0
        [.singlePtr ctxDesc (sinkCtxTy sinkParamTy), .err sinkFailTy k]
        sinkCtxStartState = .ok v st ∧
      v = .scalar (.int true 32 4) ∧
      st = { initialState with heap := heapWrite sinkCtxStartHeap 1 0 (k + 1) 8 } := by
  let p : Program := sinkFailProgram
  let o : ExternOracle := ExternOracle.never
  let cVal : Val := .singlePtr ctxDesc (sinkCtxTy sinkParamTy)
  let eVal : Val := .err sinkFailTy k
  let args : List Val := [cVal, eVal]
  let st0 : State := sinkCtxStartState
  let penv : Env := Env.ofParams sinkFailFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hpenv : penv = [⟨0, cVal, .const⟩, ⟨1, eVal, .const⟩] := by
    simp [penv, args, sinkFailFunc, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, cVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, eVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  -- base pointer field read at fuel 10.
  have hbaseLocal : runTask p o 9
      (.expr stEntry (.local s100 0 sinkCtxPtrTy)) =
      .ev (.ok cVal stEntry) :=
    runTask_expr_local p o 8 stEntry s100 0 sinkCtxPtrTy
      ⟨0, cVal, .const⟩ (by simpa [stEntry, penv] using hlook0)
  have hbase : runTask p o 10
      (.expr stEntry sinkFailBaseExpr) =
      .ev (.ok (.singlePtr cellDesc sinkOptFailTy) stEntry) := by
    have h := runTask_expr_field_ptr p o 9 stEntry stEntry s100
      (.ptr false sinkOptFailTy) 0 sinkCtxPtrTy "sink_error"
      ctxDesc (sinkCtxTy sinkParamTy) (.singlePtr cellDesc sinkOptFailTy)
      hbaseLocal (by simpa [p, stEntry, st0, sinkCtxStartState] using sinkCtxReadField)
    simpa [sinkFailBaseExpr] using h
  have hidx : runTask p o 10
      (.expr stEntry (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stEntry) := by
    apply runTask_expr_intLit p o 9 stEntry s100 Ty.usize 0
      (.scalar (.int false 64 0))
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize]
  -- rhs cast of the error value to the optional error cell at fuel 10.
  have hrhsLocal : runTask p o 9
      (.expr stEntry (.local s100 1 sinkFailTy)) =
      .ev (.ok eVal stEntry) :=
    runTask_expr_local p o 8 stEntry s100 1 sinkFailTy
      ⟨1, eVal, .const⟩ (by simpa [stEntry, penv] using hlook1)
  have hrhs : runTask p o 10
      (.expr stEntry sinkFailRhsExpr) =
      .ev (.ok (.opt sinkFailTy (some (.err sinkFailTy k))) stEntry) := by
    have hcast : evalCast .ascribe sinkOptFailTy eVal =
        .ok (.opt sinkFailTy (some (.err sinkFailTy k))) := by
      simp [eVal, evalCast, sinkOptFailTy, Val.hasTy, Val.ty?, ty_beq_self]
      decide
    have h := runTask_expr_cast p o 9 stEntry s100 .ascribe sinkOptFailTy
      (.local s100 1 sinkFailTy) eVal stEntry
      (.opt sinkFailTy (some (.err sinkFailTy k))) hrhsLocal hcast
    simpa [sinkFailRhsExpr] using h
  have hstoreWrite : PtrOps.writeVal? cellDesc sinkOptFailTy stEntry.heap 0
      (.opt sinkFailTy (some (.err sinkFailTy k))) =
      .ok (heapWrite sinkCtxStartHeap 1 0 (k + 1) 8) := by
    simpa [stEntry, st0, sinkCtxStartState] using sinkFail_optional_write k hk
  let st1 : State := { stEntry with heap := heapWrite sinkCtxStartHeap 1 0 (k + 1) 8 }
  have hStore : runTask p o 11
      (.stmt stEntry sinkFailStoreStmt) = .ex (.normal st1) := by
    have h := runTask_stmt_store_ptr p o 10 stEntry stEntry stEntry stEntry
      s100 sinkFailBaseExpr (.intLit s100 Ty.usize 0) sinkFailRhsExpr
      cellDesc sinkOptFailTy (.scalar (.int false 64 0))
      (.opt sinkFailTy (some (.err sinkFailTy k))) st1.heap
      hbase hidx hrhs rfl hstoreWrite
    simpa [sinkFailStoreStmt, st1] using h
  -- return `walk_failed` at fuel 10 and statement at 11.
  have hGlobal : sinkFailProgram.globals.find?
      (fun d => d.name == "walk_failed") = some ⟨"walk_failed", Ty.cInt, 4⟩ := by
    simp [sinkFailProgram]
  have hof : Val.ofIntAt? Ty.cInt 4 = some (.scalar (.int true 32 4)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt, Ty.int]
  have hRetExpr : runTask p o 10
      (.expr st1 (.comptimeConst s100 Ty.cInt "walk_failed")) =
      .ev (.ok (.scalar (.int true 32 4)) st1) :=
    comptimeConst_eval_global p o 9 st1 s100 Ty.cInt "walk_failed"
      ⟨"walk_failed", Ty.cInt, 4⟩ (.scalar (.int true 32 4))
      (by simpa [p] using hGlobal) rfl hof
  have hRet : runTask p o 11
      (.stmt st1 sinkFailRetStmt) =
      .ex (.returned (.scalar (.int true 32 4)) st1) := by
    simpa [sinkFailRetStmt] using
      runTask_stmt_ret p o 10 st1 s100
        (.comptimeConst s100 Ty.cInt "walk_failed")
        (.scalar (.int true 32 4)) st1 hRetExpr
  have hBodyRun : runTask p o 12
      (.stmt stEntry (.seq s100 sinkFailStoreStmt sinkFailRetStmt)) =
      .ex (.returned (.scalar (.int true 32 4)) st1) :=
    runTask_stmt_seq p o 11 stEntry s100 sinkFailStoreStmt sinkFailRetStmt
      st1 _ hStore hRet
  have hdefers : st1.defers = [] := by simp [st1, stEntry, st0, sinkCtxStartState]
  have hBlock : runTask p o 13
      (.stmt stEntry (Stmt.block sinkFailFunc.span sinkFailFunc.body)) =
      .ex (.returned (.scalar (.int true 32 4)) st1) := by
    have hb : runTask p o 12
        (.stmt { stEntry with defers := [] } sinkFailFunc.body) =
        .ex (.returned (.scalar (.int true 32 4)) st1) := by
      simpa [sinkFailFunc] using hBodyRun
    have hblk := runTask_stmt_block_returned p o 11 stEntry
      sinkFailFunc.span sinkFailFunc.body (.scalar (.int true 32 4)) st1 hb hdefers
    simpa [stEntry, st0, sinkCtxStartState] using hblk
  have hlen : args.length = sinkFailFunc.params.length := by
    simp [args, sinkFailFunc]
  have hty : ((.scalar (.int true 32 4) : Val)).hasTy sinkFailFunc.ret = true := by
    simp [sinkFailFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hCallRun : runTask p o 14 (.call 0 args st0) =
      .run (.ok (.scalar (.int true 32 4))
        { st1 with env := st0.env, defers := st0.defers }) := by
    have hblockCall : runTask p o 13
        (.stmt { st0 with env := Env.ofParams sinkFailFunc.params args, defers := [] }
          (Stmt.block sinkFailFunc.span sinkFailFunc.body)) =
        .ex (.returned (.scalar (.int true 32 4)) st1) := by
      simpa [stEntry, penv] using hBlock
    exact runTask_call_returned p o 13 0 args st0 sinkFailFunc
      (.scalar (.int true 32 4)) st1
      (by simp [p, sinkFailProgram, sinkFailFunc, Program.func?]) hlen
      hblockCall hty
  have hCall : call sinkFailProgram ExternOracle.never 14 0
      [.singlePtr ctxDesc (sinkCtxTy sinkParamTy), .err sinkFailTy k]
      sinkCtxStartState = .ok (.scalar (.int true 32 4))
        { st1 with env := st0.env, defers := st0.defers } := by
    simp only [call]
    change (runTask p o 14 (.call 0 args st0)).asRun =
      .ok (.scalar (.int true 32 4))
        { st1 with env := st0.env, defers := st0.defers }
    rw [hCallRun]
    rfl
  have hfinal : { st1 with env := st0.env, defers := st0.defers } =
      { initialState with heap := heapWrite sinkCtxStartHeap 1 0 (k + 1) 8 } := by
    simp [st1, stEntry, st0, sinkCtxStartState]
  refine ⟨.scalar (.int true 32 4), _, hCall, rfl, ?_⟩
  exact hfinal

theorem sinkFail_program_wf : sinkFailProgram.wf = true := by
  decide

/-! ## `sink.materialize` adapter source delegation -/

/-- The C-layout `Outcome` record (layout is an external ABI fact; the
wrapper writes no field). -/
def sinkOutcomeTy : Ty :=
  .strct "Outcome" true
    [("status", Ty.u64), ("reason", Ty.u64), ("offset", Ty.u64)]

/-- The opaque CPython object target of the adapter return type. -/
def sinkPyObjectTy : Ty := .strct "PyObject" true []

/-- The return type `Fail!?*PyObject` of the sink adapter. -/
def sinkMaterializeRetTy : Ty :=
  .errorUnion [0, 1, 2] (.optional (.ptr false sinkPyObjectTy))

/-- The still-walled `materializeWith` callee, represented as the explicit
extern boundary the adapter delegates to. -/
def sinkMaterializeWithDecl : ExternDecl :=
  { id := 1000,
    params := [.manyPtr true Ty.u8, Ty.u64, .ptr false sinkOutcomeTy],
    ret := sinkMaterializeRetTy,
    variadic := false,
    cCall := false }

private def sinkMaterializeExpr : Expr :=
  .callExtern s100 1000 sinkMaterializeRetTy
    [.local s100 0 (.manyPtr true Ty.u8),
     .local s100 1 Ty.u64,
     .local s100 2 (.ptr false sinkOutcomeTy)]

def sinkMaterializeFunc : Func :=
  { span := s100
    id := 0
    params := [⟨s100, 0, .manyPtr true Ty.u8⟩,
      ⟨s100, 1, Ty.u64⟩,
      ⟨s100, 2, .ptr false sinkOutcomeTy⟩]
    ret := sinkMaterializeRetTy
    body := .ret s100 sinkMaterializeExpr }

def sinkMaterializeProgram : Program :=
  { funcs := [sinkMaterializeFunc],
    externs := [sinkMaterializeWithDecl],
    asserts := [], entry := 0, layout := [], globals := [], tables := [] }

private def sinkMaterializeCtx : EncCtx :=
  { types := [("Fail", sinkFailTy), ("Outcome", sinkOutcomeTy),
      ("PyObject", sinkPyObjectTy), ("Sink", sinkParamTy)],
    externs := [sinkMaterializeWithDecl],
    externSigs := [("materializeWith", 1000,
      [.manyPtr true Ty.u8, Ty.u64, .ptr false sinkOutcomeTy],
      sinkMaterializeRetTy)],
    typeArgCalls := [("materializeWith", 1)],
    spans := sinSpans }

#guard (match encodeSourceExt? sinkMaterializeCtx sinkMaterializeSourceText with
  | some p =>
      p.funcs == sinkMaterializeProgram.funcs &&
        p.externs == sinkMaterializeProgram.externs &&
        p.asserts.isEmpty && p.entry == sinkMaterializeProgram.entry &&
        p.layout.isEmpty && p.globals.isEmpty && p.tables.isEmpty
  | none => false)

private theorem runTask_expr_callExtern_ok (p : Program) (o : ExternOracle)
    (fuel : Nat) (st st1 : State) (s : Span) (fid : Nat) (ty : Ty)
    (args : List Expr) (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st1))
    (hcall : o.call fid vs st1.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st1 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcall]

private theorem runTask_args_locals3 (p : Program) (o : ExternOracle)
    (st : State) (e0 e1 e2 : Expr) (v0 v1 v2 : Val)
    (h0 : runTask p o 3 (.expr st e0) = .ev (.ok v0 st))
    (h1 : runTask p o 2 (.expr st e1) = .ev (.ok v1 st))
    (h2 : runTask p o 1 (.expr st e2) = .ev (.ok v2 st)) :
    runTask p o 4 (.args st [e0, e1, e2]) =
      .evArgs (.ok [v0, v1, v2] st) := by
  have hnil : runTask p o 1 (.args st []) = .evArgs (.ok [] st) :=
    runTask_args_nil p o 0 st
  have hc : runTask p o 2 (.args st [e2]) =
      .evArgs (.ok [v2] st) :=
    runTask_args_cons p o 1 st e2 [] v2 st [] st h2 hnil
  have hbc : runTask p o 3 (.args st [e1, e2]) =
      .evArgs (.ok [v1, v2] st) :=
    runTask_args_cons p o 2 st e1 [e2] v1 st [v2] st h1 hc
  exact runTask_args_cons p o 3 st e0 [e1, e2] v0 st [v1, v2] st h0 hbc

/-- The shipped `sink.materialize` adapter slice delegates to the still-walled
`materializeWith` callee: with the callee represented by the extern oracle
call at id 1000, the encoded adapter returns the oracle's error-union result
and its updated heap unchanged. -/
theorem sinkMaterialize_program_delegation
    (o : ExternOracle) (docVal nVal outVal v : Val) (h' : Heap)
    (hv : v.hasTy sinkMaterializeRetTy = true)
    (hcall : o.call 1000 [docVal, nVal, outVal] initialState.heap =
      some (.ok (v, h'))) :
    call sinkMaterializeProgram o 8 0 [docVal, nVal, outVal] initialState =
      .ok v { initialState with heap := h' } := by
  let p : Program := sinkMaterializeProgram
  let args : List Val := [docVal, nVal, outVal]
  let penv : Env := Env.ofParams sinkMaterializeFunc.params args
  let stEntry : State := { initialState with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, docVal, .const⟩, ⟨1, nVal, .const⟩, ⟨2, outVal, .const⟩] := by
    simp [penv, args, sinkMaterializeFunc, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, docVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, nVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook2 : Env.lookup penv 2 = some ⟨2, outVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hstEntryHeap : stEntry.heap = initialState.heap := rfl
  have h0 : runTask p o 3
      (.expr stEntry (.local s100 0 (.manyPtr true Ty.u8))) =
      .ev (.ok docVal stEntry) :=
    runTask_expr_local p o 2 stEntry s100 0 (.manyPtr true Ty.u8)
      ⟨0, docVal, .const⟩ (by simpa [stEntry] using hlook0)
  have h1 : runTask p o 2
      (.expr stEntry (.local s100 1 Ty.u64)) =
      .ev (.ok nVal stEntry) :=
    runTask_expr_local p o 1 stEntry s100 1 Ty.u64
      ⟨1, nVal, .const⟩ (by simpa [stEntry] using hlook1)
  have h2 : runTask p o 1
      (.expr stEntry (.local s100 2 (.ptr false sinkOutcomeTy))) =
      .ev (.ok outVal stEntry) :=
    runTask_expr_local p o 0 stEntry s100 2 (.ptr false sinkOutcomeTy)
      ⟨2, outVal, .const⟩ (by simpa [stEntry] using hlook2)
  have hargs : runTask p o 4
      (.args stEntry
        [.local s100 0 (.manyPtr true Ty.u8),
         .local s100 1 Ty.u64,
         .local s100 2 (.ptr false sinkOutcomeTy)]) =
      .evArgs (.ok [docVal, nVal, outVal] stEntry) :=
    runTask_args_locals3 p o stEntry _ _ _
      docVal nVal outVal h0 h1 h2
  have horacle : o.call 1000 [docVal, nVal, outVal] stEntry.heap =
      some (.ok (v, h')) := by
    simpa [stEntry, hstEntryHeap] using hcall
  have hExpr : runTask p o 5
      (.expr stEntry sinkMaterializeExpr) =
      .ev (.ok v { stEntry with heap := h' }) := by
    have h := runTask_expr_callExtern_ok p o 4 stEntry stEntry s100 1000
      sinkMaterializeRetTy
      [.local s100 0 (.manyPtr true Ty.u8),
       .local s100 1 Ty.u64,
       .local s100 2 (.ptr false sinkOutcomeTy)]
      [docVal, nVal, outVal] v h' hargs horacle
    simpa [sinkMaterializeExpr] using h
  have hRet : runTask p o 6
      (.stmt stEntry (.ret s100 sinkMaterializeExpr)) =
      .ex (.returned v { stEntry with heap := h' }) :=
    runTask_stmt_ret p o 5 stEntry s100 sinkMaterializeExpr v
      { stEntry with heap := h' } hExpr
  have hdefers : ({ stEntry with heap := h' } : State).defers = [] := by
    simp [stEntry]
  have hBlock : runTask p o 7
      (.stmt stEntry (Stmt.block sinkMaterializeFunc.span sinkMaterializeFunc.body)) =
      .ex (.returned v { stEntry with heap := h' }) := by
    have hb : runTask p o 6
        (.stmt { stEntry with defers := [] } sinkMaterializeFunc.body) =
        .ex (.returned v { stEntry with heap := h' }) := by
      simpa [sinkMaterializeFunc, stEntry] using hRet
    have hblk := runTask_stmt_block_returned p o 5 stEntry
      sinkMaterializeFunc.span sinkMaterializeFunc.body v
      { stEntry with heap := h' } hb hdefers
    simpa [stEntry] using hblk
  have hlen : args.length = sinkMaterializeFunc.params.length := by
    simp [args, sinkMaterializeFunc]
  have hty : v.hasTy sinkMaterializeFunc.ret = true := by
    simpa [sinkMaterializeFunc, sinkMaterializeRetTy] using hv
  have hCallRun : runTask p o 8 (.call 0 args initialState) =
      .run (.ok v { { stEntry with heap := h' } with
        env := initialState.env, defers := initialState.defers }) := by
    have hblockCall : runTask p o 7
        (.stmt { initialState with env := Env.ofParams sinkMaterializeFunc.params args, defers := [] }
          (Stmt.block sinkMaterializeFunc.span sinkMaterializeFunc.body)) =
        .ex (.returned v { stEntry with heap := h' }) := by
      simpa [stEntry, penv] using hBlock
    exact runTask_call_returned p o 7 0 args initialState sinkMaterializeFunc
      v { stEntry with heap := h' }
      (by simp [p, sinkMaterializeProgram, sinkMaterializeFunc, Program.func?])
      hlen hblockCall hty
  have hfinal : { { stEntry with heap := h' } with
      env := initialState.env, defers := initialState.defers } =
      { initialState with heap := h' } := by
    simp [stEntry]
  have hCall : call sinkMaterializeProgram o 8 0 [docVal, nVal, outVal]
      initialState = .ok v { initialState with heap := h' } := by
    simp only [call]
    change (runTask p o 8 (.call 0 args initialState)).asRun =
      .ok v { initialState with heap := h' }
    rw [hCallRun]
    simp [hfinal, TaskRes.asRun]
  exact hCall

theorem sinkMaterialize_program_wf : sinkMaterializeProgram.wf = true := by
  decide

#print axioms sinkCtx_source_refinement
#print axioms sinkFail_program_wf
#print axioms sinkFail_program_denotation
#print axioms sinkMaterialize_program_delegation
#print axioms sinkMaterialize_program_wf

end Zjson.Theory.ZigSubset.SourceClosure
