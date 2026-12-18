/-
Source closure of the fused `materialize` adapter slice
(`python/src/zigolean_fused_ext.zig:1577-1588`).

The shipped `materialize` wrapper delegates to the still-walled
`materializeInner` callee, mapping its three `Fail` errors onto the sink
status constants and clearing `reason` and `offset`.  This module pins the
exact source text, source-encodes the wrapper through the extended parser and
encoder (with `materializeInner` as the explicit extern boundary), and records
the outcome layout and sink status constants used by the handler.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def materializeSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pins -/

def materializeSourceText : String :=
  "fn materialize(doc: [*]const u8, n: u64, out: *sink.Outcome) callconv(.c) ?*PyObject {\n" ++
  "    return materializeInner(doc, n, out) catch |e| {\n" ++
  "        out.status = switch (e) {\n" ++
  "            error.NoMemory => sink.fail_no_memory,\n" ++
  "            error.BadTape => sink.fail_bad_tape,\n" ++
  "            error.PyError => sink.fail_py_error,\n" ++
  "        };\n" ++
  "        out.reason = 0;\n" ++
  "        out.offset = 0;\n" ++
  "        return null;\n" ++
  "    };\n" ++
  "}\n"

def materializeSha256 : String :=
  "d5da3b1dabfcc516b650c737a7444355f997780f4d1dbca0d5563c6ceb85381c"

def materializeOutcomeSourceText : String :=
  "pub const Outcome = extern struct {\n" ++
  "    status: u64,\n" ++
  "    reason: u64,\n" ++
  "    offset: u64,\n" ++
  "};\n"

def materializeOutcomeSha256 : String :=
  "21be823183798caa52b1edbd170aed6a38757ab4f09ebbb26e1a47c0e381573c"

def materializeFailConstantsSourceText : String :=
  "pub const fail_no_memory: u64 = 100;\n" ++
  "pub const fail_bad_tape: u64 = 101;\n" ++
  "pub const fail_py_error: u64 = 102;\n"

def materializeFailConstantsSha256 : String :=
  "14017ee831bec102b9261a25c4735796316e22b9db3be65d034d8551f9482607"

def materializePins : List SourcePin :=
  [ ⟨"materialize", "python/src/zigolean_fused_ext.zig", 1577, 1588,
      materializeSourceText, materializeSha256⟩,
    ⟨"sink.Outcome", "python/src/zigolean_sink.zig", 250, 254,
      materializeOutcomeSourceText, materializeOutcomeSha256⟩,
    ⟨"sink.fail_constants", "python/src/zigolean_sink.zig", 749, 751,
      materializeFailConstantsSourceText, materializeFailConstantsSha256⟩ ]

private def materializeDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem materializePins_count : materializePins.length = 3 := by
  decide

theorem materializePins_digests :
    materializePins.all (fun p => materializeDigestShape p.sha256) = true := by
  decide

/-! ## Outcome layout and status constants -/

/-- The supplied x86-64 C layout of `sink.Outcome`: three `u64` fields at
offsets 0, 8, 16 in a 24-byte record. -/
def materializeOutcomeLayout : LayoutTable :=
  [("Outcome", ⟨24, [("status", 0), ("reason", 8), ("offset", 16)]⟩)]

/-- Extern-struct natural layout of the three `u64` fields agrees with the
supplied layout. -/
theorem materializeOutcomeLayout_derived :
    externLayoutEntry? [("status", Ty.u64), ("reason", Ty.u64),
      ("offset", Ty.u64)] =
      some ⟨24, [("status", 0), ("reason", 8), ("offset", 16)]⟩ := by
  decide

def materializeSinkGlobals : List GlobalDecl :=
  [⟨"fail_no_memory", Ty.u64, 100⟩,
   ⟨"fail_bad_tape", Ty.u64, 101⟩,
   ⟨"fail_py_error", Ty.u64, 102⟩]

/-- The three `Fail` error codes in source declaration order. -/
def materializeFailErrs : ErrorSet := [0, 1, 2]

/-- The sink status written for a `Fail` error code. -/
def materializeFailStatus : Nat → Nat
  | 0 => 102
  | 1 => 100
  | 2 => 101
  | _ => 0

def materializeRetTy : Ty := .optional (.ptr false sinkPyObjectTy)

def materializeInnerRetTy : Ty := .errorUnion materializeFailErrs materializeRetTy

def materializeInnerParams : List Ty :=
  [.manyPtr true Ty.u8, Ty.u64, .ptr false sinkOutcomeTy]

/-- The still-walled `materializeInner` callee, represented as the explicit
extern boundary the adapter delegates to. -/
def materializeInnerDecl : ExternDecl :=
  { id := 1000,
    params := materializeInnerParams,
    ret := materializeInnerRetTy,
    variadic := false,
    cCall := false }

/-! ## Recorded Z0 program and source encoding guard -/

private def materializeDocExpr : Expr :=
  .local s100 0 (.manyPtr true Ty.u8)

private def materializeNExpr : Expr := .local s100 1 Ty.u64

private def materializeOutExpr : Expr := .local s100 2 (.ptr false sinkOutcomeTy)

private def materializeInnerCall : Expr :=
  .callExtern s100 1000 materializeInnerRetTy
    [materializeDocExpr, materializeNExpr, materializeOutExpr]

private def materializeStatusArms : List (Pat × Expr) :=
  [ (Pat.errorName 1, .comptimeConst s100 Ty.u64 "fail_no_memory"),
    (Pat.errorName 2, .comptimeConst s100 Ty.u64 "fail_bad_tape"),
    (Pat.errorName 0, .comptimeConst s100 Ty.u64 "fail_py_error") ]

private def materializeStatusSwitch : Expr :=
  .switchE s100 Ty.u64 (.local s100 4 sinkFailTy) materializeStatusArms none

private def materializeHandlerBody : Stmt :=
  .seq s100
    (.storeField s100 materializeOutExpr "status" materializeStatusSwitch)
    (.seq s100
      (.storeField s100 materializeOutExpr "reason" (.intLit s100 Ty.u64 0))
      (.seq s100
        (.storeField s100 materializeOutExpr "offset" (.intLit s100 Ty.u64 0))
        (.ret s100 (.nullLit s100 materializeRetTy))))

private def materializeHandlerArm (code : Nat) : Pat × Stmt :=
  (Pat.errorName code,
   .decl s100 .const 4 sinkFailTy (.errLit s100 sinkFailTy code)
     materializeHandlerBody)

private def materializeOuterArms : List (Pat × Stmt) :=
  [materializeHandlerArm 0, materializeHandlerArm 1, materializeHandlerArm 2]

private def materializeDefaultStmt : Stmt :=
  .ret s100
    (.catchE s100 materializeRetTy materializeFailErrs
      (.local s100 3 materializeInnerRetTy) 5
      (.undefinedLit s100 materializeRetTy))

def materializeFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, .manyPtr true Ty.u8⟩,
       ⟨s100, 1, Ty.u64⟩,
       ⟨s100, 2, .ptr false sinkOutcomeTy⟩]
    ret := materializeRetTy
    body :=
      .decl s100 .const 3 materializeInnerRetTy materializeInnerCall
        (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
          materializeOuterArms
          (some materializeDefaultStmt))
    callconv := .c }

def materializeProgram : Program :=
  { funcs := [materializeFunc],
    externs := [materializeInnerDecl],
    asserts := [], entry := 0,
    layout := materializeOutcomeLayout,
    globals := materializeSinkGlobals,
    tables := [] }

def materializeCtx : EncCtx :=
  { types := [("sink.Outcome", sinkOutcomeTy), ("PyObject", sinkPyObjectTy),
      ("Fail", sinkFailTy)],
    errorNames := failDomMembers,
    globals := materializeSinkGlobals,
    layout := materializeOutcomeLayout,
    externs := [materializeInnerDecl],
    externSigs := [("materializeInner", 1000, materializeInnerParams,
      materializeInnerRetTy)],
    spans := materializeSpans }

#guard (match encodeSourceExt? materializeCtx materializeSourceText with
  | some p =>
      p.funcs == [materializeFunc] &&
        p.externs == [materializeInnerDecl] &&
        p.asserts.isEmpty &&
        p.entry == materializeProgram.entry &&
        p.layout == materializeProgram.layout &&
        p.globals == materializeProgram.globals &&
        p.tables.isEmpty
  | none => false)

/-! ## Outcome writes and denotation -/

/-- A byte-range field write on one heap allocation: the low bytes of `v` are
written little-endian at `[base, base + n)` and initialized. -/
def materializeHeapWrite (h : Heap) (id : Nat) (base v n : Nat) : Heap :=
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

/-- The heap after the handler writes `status`, `reason`, and `offset` as
little-endian `u64`s at the `Outcome` record's three 8-byte slots. -/
def materializeOutcomeHeap (h : Heap) (d : PtrDesc) (status reason offset : Nat) :
    Heap :=
  materializeHeapWrite
    (materializeHeapWrite
      (materializeHeapWrite h d.alloc d.offset status 8)
      d.alloc (d.offset + 8) reason 8)
    d.alloc (d.offset + 16) offset 8

/-! ## Proof helpers -/

private theorem env_lookup_skip (b : Binding) (bs : Env) (x : LocalId)
    (b' : Binding) (hne : b.id ≠ x) (h : Env.lookup bs x = some b') :
    Env.lookup (b :: bs) x = some b' := by
  simp [Env.lookup, hne, h]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem runTask_stmt_decl_fault (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt) (f : SemFault)
    (hinit : runTask p o fuel (.expr st init) = .ev (.fault f)) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit]

private theorem runTask_stmt_block_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (st : State) (s : Span) (body : Stmt)
    (fault : SemFault)
    (hbody : runTask p o (F - 1)
        (.stmt { st with defers := [] } body) = .ex (.faulted fault)) :
    runTask p o F (.stmt st (.block s body)) = .ex (.faulted fault) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K
      (.stmt { st with defers := [] } body) = .ex (.faulted fault) := by
    simpa using hbody
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbodyK]

private theorem runTask_call_faulted (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State)
    (fn : Func) (fault : SemFault)
    (hfunc : p.func? fid = some fn)
    (hlen : args.length = fn.params.length)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams fn.params args, defers := [] }
          (Stmt.block fn.span fn.body)) = .ex (.faulted fault)) :
    runTask p o F (.call fid args st) = .run (.fault fault) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  have hbodyK : runTask p o K
      (.stmt { st with env := Env.ofParams fn.params args, defers := [] }
        (Stmt.block fn.span fn.body)) = .ex (.faulted fault) := by
    simpa using hbody
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbodyK]

private theorem runTask_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (name : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s ty name)) =
      .ev (.ok (.err ty name) st) := by
  rw [runTask.eq_def]

private theorem runTask_expr_nullLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (elem : Ty) :
    runTask p o (fuel + 1) (.expr st (.nullLit s (.optional elem))) =
      .ev (.ok (.opt elem none) st) := by
  rw [runTask.eq_def]

private theorem runTask_expr_switchE (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (ty : Ty) (scrut : Expr)
    (arms : List (Pat × Expr)) (dflt : Option Expr)
    (v : Val) (st1 : State)
    (hs : runTask p o fuel (.expr st scrut) = .ev (.ok v st1)) :
    runTask p o (fuel + 1)
        (.expr st (.switchE s ty scrut arms dflt)) =
      match firstArm arms v with
      | some body => runTask p o fuel (.expr st1 body)
      | none =>
          match dflt with
          | some body => runTask p o fuel (.expr st1 body)
          | none => .ev (.fault .noMatch) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hs]
  rfl

private theorem runTask_stmt_switchStmt (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (scrut : Expr)
    (arms : List (Pat × Stmt)) (dflt : Option Stmt)
    (v : Val) (st1 : State)
    (hs : runTask p o fuel (.expr st scrut) = .ev (.ok v st1)) :
    runTask p o (fuel + 1) (.stmt st (.switchStmt s scrut arms dflt)) =
      match firstArm arms v with
      | some body => runTask p o fuel (.stmt st1 body)
      | none =>
          match dflt with
          | some body => runTask p o fuel (.stmt st1 body)
          | none => .ex (.faulted .noMatch) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hs]
  rfl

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

private theorem runTask_args_materialize_at (p : Program) (o : ExternOracle)
    (K : Nat) (st : State) (docVal nVal outVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, docVal, .const⟩)
    (h1 : Env.lookup st.env 1 = some ⟨1, nVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, outVal, .const⟩) :
    runTask p o (K + 4)
      (.args st [materializeDocExpr, materializeNExpr, materializeOutExpr]) =
      .evArgs (.ok [docVal, nVal, outVal] st) := by
  have he0 : runTask p o (K + 3)
      (.expr st materializeDocExpr) = .ev (.ok docVal st) :=
    runTask_expr_local p o (K + 2) st s100 0 (.manyPtr true Ty.u8)
      ⟨0, docVal, .const⟩ h0
  have he1 : runTask p o (K + 2)
      (.expr st materializeNExpr) = .ev (.ok nVal st) :=
    runTask_expr_local p o (K + 1) st s100 1 Ty.u64
      ⟨1, nVal, .const⟩ h1
  have he2 : runTask p o (K + 1)
      (.expr st materializeOutExpr) = .ev (.ok outVal st) :=
    runTask_expr_local p o K st s100 2 (.ptr false sinkOutcomeTy)
      ⟨2, outVal, .const⟩ h2
  have hnil : runTask p o (K + 1) (.args st []) =
      .evArgs (.ok [] st) :=
    runTask_args_nil p o K st
  have hrest2 : runTask p o (K + 2) (.args st [materializeOutExpr]) =
      .evArgs (.ok [outVal] st) :=
    runTask_args_cons p o (K + 1) st materializeOutExpr [] outVal
      st [] st he2 hnil
  have hrest1 : runTask p o (K + 3)
      (.args st [materializeNExpr, materializeOutExpr]) =
      .evArgs (.ok [nVal, outVal] st) :=
    runTask_args_cons p o (K + 2) st materializeNExpr
      [materializeOutExpr] nVal st [outVal] st he1 hrest2
  exact runTask_args_cons p o (K + 3) st materializeDocExpr
    [materializeNExpr, materializeOutExpr] docVal st [nVal, outVal] st
    he0 hrest1

private theorem materializeInnerCall_eval
    (o : ExternOracle) (st : State) (docVal nVal outVal : Val)
    (h0 : Env.lookup st.env 0 = some ⟨0, docVal, .const⟩)
    (h1 : Env.lookup st.env 1 = some ⟨1, nVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, outVal, .const⟩)
    (r : Except Nat (Val × Heap))
    (hcall : o.call 1000 [docVal, nVal, outVal] st.heap = some r) :
    runTask materializeProgram o 97 (.expr st materializeInnerCall) =
      match r with
      | .ok (v, h') => .ev (.ok v { st with heap := h' })
      | .error e => .ev (.err e st) := by
  have hargs : runTask materializeProgram o 96
      (.args st [materializeDocExpr, materializeNExpr, materializeOutExpr]) =
      .evArgs (.ok [docVal, nVal, outVal] st) :=
    runTask_args_materialize_at materializeProgram o 92 st docVal nVal outVal
      h0 h1 h2
  cases r with
  | ok vh =>
      obtain ⟨v, h'⟩ := vh
      have h := runTask_expr_callExtern_result materializeProgram o 96 st st s100
        1000 materializeInnerRetTy
        [materializeDocExpr, materializeNExpr, materializeOutExpr]
        [docVal, nVal, outVal] (.ok (v, h')) hargs hcall
      simpa [materializeInnerCall] using h
  | error e =>
      have h := runTask_expr_callExtern_result materializeProgram o 96 st st s100
        1000 materializeInnerRetTy
        [materializeDocExpr, materializeNExpr, materializeOutExpr]
        [docVal, nVal, outVal] (.error e) hargs hcall
      simpa [materializeInnerCall] using h

private theorem materializeOuter_firstArm_err (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    firstArm materializeOuterArms (.err materializeInnerRetTy code) =
      some (materializeHandlerArm code).2 := by
  rcases hcode with rfl | rfl | rfl <;>
    simp [materializeOuterArms, materializeHandlerArm, firstArm, Pat.matches,
      Val.asErr?]

private theorem materializeOuter_firstArm_ok (v : Val)
    (hv : v.asErr? = none) :
    firstArm materializeOuterArms v = none := by
  simp [materializeOuterArms, materializeHandlerArm, firstArm, Pat.matches, hv]

private theorem materializeHeapWrite_lookup_exact (h : Heap) (id base v n : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) :
    (materializeHeapWrite h id base v n).lookup id =
      some { a with
        bytes := fun j =>
          if j < base + n ∧ base ≤ j then
            UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
          else a.bytes j
        init := fun j =>
          if j < base + n ∧ base ≤ j then true else a.init j } := by
  simp only [Heap.lookup] at hlook
  simp [materializeHeapWrite, hlook, Heap.setAlloc, Heap.lookup]

private theorem materializeHeapWrite_lookup_some (h : Heap) (id : Nat)
    (base v n : Nat) (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (materializeHeapWrite h id base v n).lookup id = some a' ∧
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
  simp [materializeHeapWrite, hlook, a', Heap.setAlloc, Heap.lookup]

private theorem materialize_writeVal_u64 (h : Heap) (id base val : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := id, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (materializeHeapWrite h id base val 8) := by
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
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h id a hlook base val 8 0
    (by omega)]
  simp [materializeHeapWrite, hlook]

private theorem materialize_storePtrField_status (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false) (hbound : d.offset + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? materializeProgram d sinkOutcomeTy "status"
        (.scalar (.int false 64 val)) h =
      .ok (materializeHeapWrite h d.alloc d.offset val 8) := by
  have hw := materialize_writeVal_u64 h d.alloc d.offset val a hlook hval hbound
  simp [storePtrField?, materializeProgram, materializeOutcomeLayout,
    sinkOutcomeTy, LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, hconst]
  rw [hw]

private theorem materialize_storePtrField_reason (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false)
    (hbound : (d.offset + 8) + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? materializeProgram d sinkOutcomeTy "reason"
        (.scalar (.int false 64 val)) h =
      .ok (materializeHeapWrite h d.alloc (d.offset + 8) val 8) := by
  have hw := materialize_writeVal_u64 h d.alloc (d.offset + 8) val a hlook hval
    hbound
  simp [storePtrField?, materializeProgram, materializeOutcomeLayout,
    sinkOutcomeTy, LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, hconst]
  rw [hw]

private theorem materialize_storePtrField_offset (h : Heap) (d : PtrDesc)
    (a : Alloc) (hlook : h.lookup d.alloc = some a)
    (hconst : d.isConst = false)
    (hbound : (d.offset + 16) + 8 ≤ a.extent)
    (val : Nat) (hval : val < 2 ^ 64) :
    storePtrField? materializeProgram d sinkOutcomeTy "offset"
        (.scalar (.int false 64 val)) h =
      .ok (materializeHeapWrite h d.alloc (d.offset + 16) val 8) := by
  have hw := materialize_writeVal_u64 h d.alloc (d.offset + 16) val a hlook hval
    hbound
  simp [storePtrField?, materializeProgram, materializeOutcomeLayout,
    sinkOutcomeTy, LayoutTable.lookup, lookupPair?, Ty.u64, Ty.toCoreTy?,
    Ty.byteSize?, liftAccessExcept, hconst]
  rw [hw]

private theorem materializeStatusSwitch_eval_at (K : Nat) (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (o : ExternOracle) (st : State)
    (hlook : Env.lookup st.env 4 = some ⟨4, .err sinkFailTy code, .const⟩) :
    runTask materializeProgram o (K + 2) (.expr st materializeStatusSwitch) =
      .ev (.ok (.scalar (.int false 64 (materializeFailStatus code))) st) := by
  have hscrut : runTask materializeProgram o (K + 1)
      (.expr st (.local s100 4 sinkFailTy)) =
      .ev (.ok (.err sinkFailTy code) st) :=
    runTask_expr_local materializeProgram o K st s100 4 sinkFailTy
      ⟨4, .err sinkFailTy code, .const⟩ hlook
  have hsw := runTask_expr_switchE materializeProgram o (K + 1) st s100 Ty.u64
    (.local s100 4 sinkFailTy) materializeStatusArms none
    (.err sinkFailTy code) st hscrut
  rcases hcode with rfl | rfl | rfl
  · have hsel : firstArm materializeStatusArms (.err sinkFailTy 0) =
        some (.comptimeConst s100 Ty.u64 "fail_py_error") := by
      simp [materializeStatusArms, firstArm, Pat.matches, Val.asErr?]
    have hfind : materializeProgram.globals.find?
        (fun d => d.name == "fail_py_error") =
        some ⟨"fail_py_error", Ty.u64, 102⟩ := by
      simp [materializeProgram, materializeSinkGlobals]
    have hof : Val.ofIntAt? Ty.u64 102 = some (.scalar (.int false 64 102)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    have hglobal := comptimeConst_eval_global materializeProgram o K st s100
      Ty.u64 "fail_py_error" ⟨"fail_py_error", Ty.u64, 102⟩
      (.scalar (.int false 64 102)) hfind rfl hof
    rw [hsel] at hsw
    simpa [materializeStatusSwitch, hglobal, materializeFailStatus] using hsw
  · have hsel : firstArm materializeStatusArms (.err sinkFailTy 1) =
        some (.comptimeConst s100 Ty.u64 "fail_no_memory") := by
      simp [materializeStatusArms, firstArm, Pat.matches, Val.asErr?]
    have hfind : materializeProgram.globals.find?
        (fun d => d.name == "fail_no_memory") =
        some ⟨"fail_no_memory", Ty.u64, 100⟩ := by
      simp [materializeProgram, materializeSinkGlobals]
    have hof : Val.ofIntAt? Ty.u64 100 = some (.scalar (.int false 64 100)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    have hglobal := comptimeConst_eval_global materializeProgram o K st s100
      Ty.u64 "fail_no_memory" ⟨"fail_no_memory", Ty.u64, 100⟩
      (.scalar (.int false 64 100)) hfind rfl hof
    rw [hsel] at hsw
    simpa [materializeStatusSwitch, hglobal, materializeFailStatus] using hsw
  · have hsel : firstArm materializeStatusArms (.err sinkFailTy 2) =
        some (.comptimeConst s100 Ty.u64 "fail_bad_tape") := by
      simp [materializeStatusArms, firstArm, Pat.matches, Val.asErr?]
    have hfind : materializeProgram.globals.find?
        (fun d => d.name == "fail_bad_tape") =
        some ⟨"fail_bad_tape", Ty.u64, 101⟩ := by
      simp [materializeProgram, materializeSinkGlobals]
    have hof : Val.ofIntAt? Ty.u64 101 = some (.scalar (.int false 64 101)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    have hglobal := comptimeConst_eval_global materializeProgram o K st s100
      Ty.u64 "fail_bad_tape" ⟨"fail_bad_tape", Ty.u64, 101⟩
      (.scalar (.int false 64 101)) hfind rfl hof
    rw [hsel] at hsw
    simpa [materializeStatusSwitch, hglobal, materializeFailStatus] using hsw

/-! ## Program well-formedness, status switch, and delegation -/

theorem materialize_program_wf : materializeProgram.wf = true := by
  decide

theorem materializeStatusSwitch_eval (code : Nat)
    (hcode : code ∈ materializeFailErrs)
    (o : ExternOracle) (st : State)
    (hlook : Env.lookup st.env 4 = some ⟨4, .err sinkFailTy code, .const⟩) :
    runTask materializeProgram o 2 (.expr st materializeStatusSwitch) =
      .ev (.ok (.scalar (.int false 64 (materializeFailStatus code))) st) := by
  have hdisj : code = 0 ∨ code = 1 ∨ code = 2 := by
    simpa [materializeFailErrs] using hcode
  exact materializeStatusSwitch_eval_at 0 code hdisj o st hlook

theorem materializeStatusSwitch_values :
    materializeFailStatus 0 = 102 ∧ materializeFailStatus 1 = 100 ∧
    materializeFailStatus 2 = 101 := by
  decide

theorem materializeStatusSwitch_noMatch (o : ExternOracle) (st : State)
    (hlook : Env.lookup st.env 4 = some ⟨4, .err sinkFailTy 3, .const⟩) :
    runTask materializeProgram o 2 (.expr st materializeStatusSwitch) =
      .ev (.fault .noMatch) := by
  have hscrut : runTask materializeProgram o 1
      (.expr st (.local s100 4 sinkFailTy)) =
      .ev (.ok (.err sinkFailTy 3) st) :=
    runTask_expr_local materializeProgram o 0 st s100 4 sinkFailTy
      ⟨4, .err sinkFailTy 3, .const⟩ hlook
  have hsel : firstArm materializeStatusArms (.err sinkFailTy 3) = none := by
    simp [materializeStatusArms, firstArm, Pat.matches, Val.asErr?]
  have hsw := runTask_expr_switchE materializeProgram o 1 st s100 Ty.u64
    (.local s100 4 sinkFailTy) materializeStatusArms none
    (.err sinkFailTy 3) st hscrut
  rw [hsel] at hsw
  simpa [materializeStatusSwitch] using hsw

theorem materialize_program_unmodeled
    (o : ExternOracle) (docVal nVal outVal : Val) (st : State)
    (hcall : o.call 1000 [docVal, nVal, outVal] st.heap = none) :
    call materializeProgram o 100 0 [docVal, nVal, outVal] st =
      .fault (.unmodeledExtern 1000) := by
  let args : List Val := [docVal, nVal, outVal]
  let penv : Env := Env.ofParams materializeFunc.params args
  let stEntry : State := { st with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, docVal, .const⟩, ⟨1, nVal, .const⟩, ⟨2, outVal, .const⟩] := by
    simp [penv, args, materializeFunc, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, docVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, nVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook2 : Env.lookup penv 2 = some ⟨2, outVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hcallEntry : o.call 1000 [docVal, nVal, outVal] stEntry.heap = none := by
    simpa [stEntry] using hcall
  have hargs : runTask materializeProgram o 96
      (.args stEntry [materializeDocExpr, materializeNExpr, materializeOutExpr]) =
      .evArgs (.ok [docVal, nVal, outVal] stEntry) :=
    runTask_args_materialize_at materializeProgram o 92 stEntry docVal nVal outVal
      hlook0 hlook1 hlook2
  have hinner : runTask materializeProgram o 97
      (.expr stEntry materializeInnerCall) = .ev (.fault (.unmodeledExtern 1000)) := by
    rw [show materializeInnerCall =
      .callExtern s100 1000 materializeInnerRetTy
        [materializeDocExpr, materializeNExpr, materializeOutExpr] from rfl]
    rw [runTask.eq_def]
    simp [argsThen, TaskRes.asArgs, TaskRes.asEval, hargs, hcallEntry]
  have hdecl : runTask materializeProgram o 98
      (.stmt stEntry
        (.decl s100 .const 3 materializeInnerRetTy materializeInnerCall
          (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
            materializeOuterArms (some materializeDefaultStmt)))) =
      .ex (.faulted (.unmodeledExtern 1000)) :=
    runTask_stmt_decl_fault materializeProgram o 97 stEntry s100 .const 3
      materializeInnerRetTy materializeInnerCall
      (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
        materializeOuterArms (some materializeDefaultStmt))
      (.unmodeledExtern 1000) hinner
  have hblock : runTask materializeProgram o 99
      (.stmt stEntry (Stmt.block materializeFunc.span materializeFunc.body)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    have hbody : runTask materializeProgram o 98
        (.stmt { stEntry with defers := [] } materializeFunc.body) =
        .ex (.faulted (.unmodeledExtern 1000)) := by
      have hste : { stEntry with defers := [] } = stEntry := by simp [stEntry]
      simpa [hste, materializeFunc] using hdecl
    exact runTask_stmt_block_faulted materializeProgram o 99 (by decide)
      stEntry materializeFunc.span materializeFunc.body (.unmodeledExtern 1000)
      hbody
  have hlen : args.length = materializeFunc.params.length := by
    simp [args, materializeFunc]
  have hfunc : materializeProgram.func? 0 = some materializeFunc := by
    simp [materializeProgram, materializeFunc, Program.func?]
  have hbodyCall : runTask materializeProgram o 99
      (.stmt { st with env := Env.ofParams materializeFunc.params args, defers := [] }
        (Stmt.block materializeFunc.span materializeFunc.body)) =
      .ex (.faulted (.unmodeledExtern 1000)) := by
    simpa [stEntry, penv] using hblock
  have hCallRun := runTask_call_faulted materializeProgram o 100 (by decide) 0
    args st materializeFunc (.unmodeledExtern 1000) hfunc hlen hbodyCall
  simp only [call]
  have hCallRun' : runTask materializeProgram o 100
      (.call 0 [docVal, nVal, outVal] st) =
      .run (.fault (.unmodeledExtern 1000)) := by
    simpa [args] using hCallRun
  rw [hCallRun']
  rfl

theorem materialize_program_success
    (o : ExternOracle) (docVal nVal outVal payload : Val) (st : State) (h' : Heap)
    (hpayload : payload.hasTy materializeRetTy = true)
    (hcall : o.call 1000 [docVal, nVal, outVal] st.heap =
      some (.ok (.ok materializeInnerRetTy payload, h'))) :
    call materializeProgram o 100 0 [docVal, nVal, outVal] st =
      .ok payload { st with heap := h' } := by
  let args : List Val := [docVal, nVal, outVal]
  let penv : Env := Env.ofParams materializeFunc.params args
  let stEntry : State := { st with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, docVal, .const⟩, ⟨1, nVal, .const⟩, ⟨2, outVal, .const⟩] := by
    simp [penv, args, materializeFunc, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, docVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, nVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook2 : Env.lookup penv 2 = some ⟨2, outVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  let vCall : Val := .ok materializeInnerRetTy payload
  let stAfterCall : State := { stEntry with heap := h' }
  let stSw : State :=
    { stAfterCall with env := ⟨3, vCall, .const⟩ :: stAfterCall.env }
  have hcallEntry : o.call 1000 [docVal, nVal, outVal] stEntry.heap =
      some (.ok (.ok materializeInnerRetTy payload, h')) := by
    simpa [stEntry] using hcall
  have hinner : runTask materializeProgram o 97
      (.expr stEntry materializeInnerCall) =
      .ev (.ok vCall stAfterCall) := by
    simpa [vCall, stAfterCall] using
      materializeInnerCall_eval o stEntry docVal nVal outVal hlook0 hlook1 hlook2
        (.ok (.ok materializeInnerRetTy payload, h')) hcallEntry
  have hlook3 : Env.lookup stSw.env 3 = some ⟨3, vCall, .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut : runTask materializeProgram o 96
      (.expr stSw (.local s100 3 materializeInnerRetTy)) =
      .ev (.ok vCall stSw) :=
    runTask_expr_local materializeProgram o 95 stSw s100 3 materializeInnerRetTy
      ⟨3, vCall, .const⟩ hlook3
  have hfirst : firstArm materializeOuterArms vCall = none := by
    have hnone : vCall.asErr? = none := rfl
    exact materializeOuter_firstArm_ok vCall hnone
  have hdefaultLocal : runTask materializeProgram o 94
      (.expr stSw (.local s100 3 materializeInnerRetTy)) =
      .ev (.ok vCall stSw) :=
    runTask_expr_local materializeProgram o 93 stSw s100 3 materializeInnerRetTy
      ⟨3, vCall, .const⟩ hlook3
  have hcatch : runTask materializeProgram o 95
      (.expr stSw
        (.catchE s100 materializeRetTy materializeFailErrs
          (.local s100 3 materializeInnerRetTy) 5
          (.undefinedLit s100 materializeRetTy))) =
      .ev (.ok payload stSw) := by
    rw [runTask.eq_def]
    simp [evalThen, TaskRes.asEval, hdefaultLocal, vCall]
  have hdefaultRet : runTask materializeProgram o 96
      (.stmt stSw materializeDefaultStmt) =
      .ex (.returned payload stSw) := by
    have h := runTask_stmt_ret materializeProgram o 95 stSw s100
      (.catchE s100 materializeRetTy materializeFailErrs
        (.local s100 3 materializeInnerRetTy) 5
        (.undefinedLit s100 materializeRetTy)) payload stSw hcatch
    simpa [materializeDefaultStmt] using h
  have hswitch : runTask materializeProgram o 97
      (.stmt stSw
        (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
          materializeOuterArms (some materializeDefaultStmt))) =
      .ex (.returned payload stSw) := by
    have hsw := runTask_stmt_switchStmt materializeProgram o 96 stSw s100
      (.local s100 3 materializeInnerRetTy) materializeOuterArms
      (some materializeDefaultStmt) vCall stSw hscrut
    rw [hfirst] at hsw
    simpa [hdefaultRet] using hsw
  have hdecl : runTask materializeProgram o 98
      (.stmt stEntry
        (.decl s100 .const 3 materializeInnerRetTy materializeInnerCall
          (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
            materializeOuterArms (some materializeDefaultStmt)))) =
      .ex (.returned payload stSw) := by
    have hbody : runTask materializeProgram o 97
        (.stmt { stAfterCall with env := ⟨3, vCall, .const⟩ :: stAfterCall.env }
          (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
            materializeOuterArms (some materializeDefaultStmt))) =
        .ex (.returned payload stSw) := by
      simpa [stSw] using hswitch
    have h := runTask_stmt_decl materializeProgram o 97 stEntry s100 .const 3
      materializeInnerRetTy materializeInnerCall
      (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
        materializeOuterArms (some materializeDefaultStmt))
      vCall stAfterCall (.ex (.returned payload stSw)) hinner hbody
    simpa using h
  have hdefersSw : stSw.defers = [] := by
    simp [stSw, stAfterCall, stEntry]
  have hblock : runTask materializeProgram o 99
      (.stmt stEntry (Stmt.block materializeFunc.span materializeFunc.body)) =
      .ex (.returned payload stSw) := by
    have hb : runTask materializeProgram o 98
        (.stmt { stEntry with defers := [] } materializeFunc.body) =
        .ex (.returned payload stSw) := by
      have hste : { stEntry with defers := [] } = stEntry := by simp [stEntry]
      simpa [hste, materializeFunc] using hdecl
    have h := runTask_stmt_block_returned materializeProgram o 97 stEntry
      materializeFunc.span materializeFunc.body payload stSw hb hdefersSw
    have hstate : { stSw with defers := stEntry.defers } = stSw := by
      have he : stEntry.defers = [] := rfl
      rw [he, ← hdefersSw]
    simpa [hstate] using h
  have hlen : args.length = materializeFunc.params.length := by
    simp [args, materializeFunc]
  have hty : payload.hasTy materializeFunc.ret = true := by
    simpa [materializeFunc, materializeRetTy] using hpayload
  have hfunc : materializeProgram.func? 0 = some materializeFunc := by
    simp [materializeProgram, materializeFunc, Program.func?]
  have hCallRun : runTask materializeProgram o 100 (.call 0 args st) =
      .run (.ok payload { stSw with env := st.env, defers := st.defers }) := by
    have hbodyCall : runTask materializeProgram o 99
        (.stmt { st with env := Env.ofParams materializeFunc.params args, defers := [] }
          (Stmt.block materializeFunc.span materializeFunc.body)) =
        .ex (.returned payload stSw) := by
      simpa [stEntry, penv] using hblock
    exact runTask_call_returned materializeProgram o 99 0 args st
      materializeFunc payload stSw hfunc hlen hbodyCall hty
  simp only [call]
  have hCallRun' : runTask materializeProgram o 100
      (.call 0 [docVal, nVal, outVal] st) =
      .run (.ok payload { stSw with env := st.env, defers := st.defers }) := by
    simpa [args] using hCallRun
  rw [hCallRun']
  have hstate : { stSw with env := st.env, defers := st.defers } =
      { st with heap := h' } := by
    simp [stSw, stAfterCall, stEntry]
  rw [hstate]
  rfl

theorem materialize_program_error
    (o : ExternOracle) (docVal nVal outVal : Val) (code : Nat) (st : State)
    (h' : Heap) (outDesc : PtrDesc) (a : Alloc)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2)
    (hout : outVal = .singlePtr outDesc sinkOutcomeTy)
    (hconst : outDesc.isConst = false)
    (hlookH : h'.lookup outDesc.alloc = some a)
    (hbound : outDesc.offset + 24 ≤ a.extent)
    (hcall : o.call 1000 [docVal, nVal, outVal] st.heap =
      some (.ok (.err materializeInnerRetTy code, h'))) :
    call materializeProgram o 100 0 [docVal, nVal, outVal] st =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { st with heap :=
            materializeOutcomeHeap h' outDesc (materializeFailStatus code) 0 0 } := by
  let args : List Val := [docVal, nVal, outVal]
  let penv : Env := Env.ofParams materializeFunc.params args
  let stEntry : State := { st with env := penv, defers := [] }
  have hpenv : penv =
      [⟨0, docVal, .const⟩, ⟨1, nVal, .const⟩, ⟨2, outVal, .const⟩] := by
    simp [penv, args, materializeFunc, Env.ofParams]
  have hlook0 : Env.lookup penv 0 = some ⟨0, docVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook1 : Env.lookup penv 1 = some ⟨1, nVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  have hlook2 : Env.lookup penv 2 = some ⟨2, outVal, .const⟩ := by
    simp [hpenv, Env.lookup]
  let vCall : Val := .err materializeInnerRetTy code
  let stAfterCall : State := { stEntry with heap := h' }
  let stSw : State :=
    { stAfterCall with env := ⟨3, vCall, .const⟩ :: stAfterCall.env }
  let errVal : Val := .err sinkFailTy code
  let stBind4 : State :=
    { stSw with env := ⟨4, errVal, .const⟩ :: stSw.env }
  have hcallEntry : o.call 1000 [docVal, nVal, outVal] stEntry.heap =
      some (.ok (.err materializeInnerRetTy code, h')) := by
    simpa [stEntry] using hcall
  have hinner : runTask materializeProgram o 97
      (.expr stEntry materializeInnerCall) =
      .ev (.ok vCall stAfterCall) := by
    simpa [vCall, stAfterCall] using
      materializeInnerCall_eval o stEntry docVal nVal outVal hlook0 hlook1 hlook2
        (.ok (.err materializeInnerRetTy code, h')) hcallEntry
  have hlook3 : Env.lookup stSw.env 3 = some ⟨3, vCall, .const⟩ := by
    simp [stSw, Env.lookup]
  have hscrut : runTask materializeProgram o 96
      (.expr stSw (.local s100 3 materializeInnerRetTy)) =
      .ev (.ok vCall stSw) :=
    runTask_expr_local materializeProgram o 95 stSw s100 3 materializeInnerRetTy
      ⟨3, vCall, .const⟩ hlook3
  have hfirst : firstArm materializeOuterArms vCall =
      some (materializeHandlerArm code).2 := by
    simpa [vCall] using materializeOuter_firstArm_err code hcode
  have hlook4 : Env.lookup stBind4.env 4 = some ⟨4, errVal, .const⟩ := by
    simp [stBind4, Env.lookup]
  have hlook2StBind4 : Env.lookup stBind4.env 2 = some ⟨2, outVal, .const⟩ := by
    have h3 : Env.lookup stSw.env 2 = some ⟨2, outVal, .const⟩ := by
      have htail : Env.lookup (⟨3, vCall, .const⟩ :: penv) 2 =
          some ⟨2, outVal, .const⟩ :=
        env_lookup_skip ⟨3, vCall, .const⟩ penv 2 ⟨2, outVal, .const⟩
          (by simp) hlook2
      simpa [stSw, stAfterCall, stEntry] using htail
    have h4 : Env.lookup (⟨4, errVal, .const⟩ :: stSw.env) 2 =
        some ⟨2, outVal, .const⟩ :=
      env_lookup_skip ⟨4, errVal, .const⟩ stSw.env 2 ⟨2, outVal, .const⟩
        (by simp) h3
    simpa [stBind4] using h4
  have hstatusSwitch : runTask materializeProgram o 93
      (.expr stBind4 materializeStatusSwitch) =
      .ev (.ok (.scalar (.int false 64 (materializeFailStatus code))) stBind4) := by
    have hlookErr : Env.lookup stBind4.env 4 =
        some ⟨4, .err sinkFailTy code, .const⟩ := by
      simpa [errVal] using hlook4
    have h := materializeStatusSwitch_eval_at 91 code hcode o stBind4 hlookErr
    simpa using h
  let h1 : Heap := materializeHeapWrite h' outDesc.alloc outDesc.offset
    (materializeFailStatus code) 8
  let st1 : State := { stBind4 with heap := h1 }
  have hbase2_0 : runTask materializeProgram o 93
      (.expr stBind4 (.local s100 2 (.ptr false sinkOutcomeTy))) =
      .ev (.ok (.singlePtr outDesc sinkOutcomeTy) stBind4) := by
    simpa [hout] using
      runTask_expr_local materializeProgram o 92 stBind4 s100 2
        (.ptr false sinkOutcomeTy) ⟨2, outVal, .const⟩ hlook2StBind4
  have hvalStatus : materializeFailStatus code < 2 ^ 64 := by
    rcases hcode with rfl | rfl | rfl <;> decide
  have hstoreStatus : storePtrField? materializeProgram outDesc sinkOutcomeTy
      "status" (.scalar (.int false 64 (materializeFailStatus code))) h' =
      .ok h1 := by
    have h := materialize_storePtrField_status h' outDesc a hlookH hconst
      (by omega : outDesc.offset + 8 ≤ a.extent)
      (materializeFailStatus code) hvalStatus
    simpa [h1] using h
  have hstore0 : runTask materializeProgram o 94
      (.stmt stBind4
        (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "status"
          materializeStatusSwitch)) =
      .ex (.normal st1) := by
    have hstoreStatus' : storePtrField? materializeProgram outDesc sinkOutcomeTy
        "status" (.scalar (.int false 64 (materializeFailStatus code)))
        stBind4.heap = .ok h1 := by
      simpa [stBind4, stSw, stAfterCall] using hstoreStatus
    have h := runTask_stmt_storeField_ptr materializeProgram o 93 stBind4 s100 2
      (.ptr false sinkOutcomeTy) "status" materializeStatusSwitch
      outDesc sinkOutcomeTy (.scalar (.int false 64 (materializeFailStatus code)))
      stBind4 stBind4 ⟨2, outVal, .const⟩ h1
      hbase2_0 hstatusSwitch hlook2StBind4 hstoreStatus'
    simpa [st1] using h
  obtain ⟨a1, hlook1raw, hext1⟩ := materializeHeapWrite_lookup_some h'
    outDesc.alloc outDesc.offset (materializeFailStatus code) 8 a hlookH
  have hlook1 : h1.lookup outDesc.alloc = some a1 := by
    simpa [h1] using hlook1raw
  let h2 : Heap := materializeHeapWrite h1 outDesc.alloc
    (outDesc.offset + 8) 0 8
  let st2 : State := { st1 with heap := h2 }
  have hbase2_1 : runTask materializeProgram o 92
      (.expr st1 (.local s100 2 (.ptr false sinkOutcomeTy))) =
      .ev (.ok (.singlePtr outDesc sinkOutcomeTy) st1) := by
    have hlook2_st1 : Env.lookup st1.env 2 = some ⟨2, outVal, .const⟩ := by
      simpa [st1] using hlook2StBind4
    simpa [hout] using
      runTask_expr_local materializeProgram o 91 st1 s100 2
        (.ptr false sinkOutcomeTy) ⟨2, outVal, .const⟩ hlook2_st1
  have hzero1 : runTask materializeProgram o 92
      (.expr st1 (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st1) := by
    apply runTask_expr_intLit materializeProgram o 91 st1 s100 Ty.u64 0
      (.scalar (.int false 64 0))
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hval0 : (0 : Nat) < 2 ^ 64 := by decide
  have hstoreReason : storePtrField? materializeProgram outDesc sinkOutcomeTy
      "reason" (.scalar (.int false 64 0)) h1 = .ok h2 := by
    have hboundR : (outDesc.offset + 8) + 8 ≤ a1.extent := by
      rw [hext1]; omega
    have h := materialize_storePtrField_reason h1 outDesc a1 hlook1 hconst
      hboundR 0 hval0
    simpa [h2] using h
  have hstore1 : runTask materializeProgram o 93
      (.stmt st1
        (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "reason"
          (.intLit s100 Ty.u64 0))) =
      .ex (.normal st2) := by
    have hlook2_st1 : Env.lookup st1.env 2 = some ⟨2, outVal, .const⟩ := by
      simpa [st1] using hlook2StBind4
    have hstoreReason' : storePtrField? materializeProgram outDesc sinkOutcomeTy
        "reason" (.scalar (.int false 64 0)) st1.heap = .ok h2 := by
      simpa [st1] using hstoreReason
    have h := runTask_stmt_storeField_ptr materializeProgram o 92 st1 s100 2
      (.ptr false sinkOutcomeTy) "reason" (.intLit s100 Ty.u64 0)
      outDesc sinkOutcomeTy (.scalar (.int false 64 0))
      st1 st1 ⟨2, outVal, .const⟩ h2
      hbase2_1 hzero1 hlook2_st1 hstoreReason'
    simpa [st2] using h
  obtain ⟨a2, hlook2raw, hext2⟩ := materializeHeapWrite_lookup_some h1
    outDesc.alloc (outDesc.offset + 8) 0 8 a1 hlook1
  have hlook2 : h2.lookup outDesc.alloc = some a2 := by
    simpa [h2] using hlook2raw
  let h3 : Heap := materializeHeapWrite h2 outDesc.alloc
    (outDesc.offset + 16) 0 8
  let st3 : State := { st2 with heap := h3 }
  have hbase2_2 : runTask materializeProgram o 91
      (.expr st2 (.local s100 2 (.ptr false sinkOutcomeTy))) =
      .ev (.ok (.singlePtr outDesc sinkOutcomeTy) st2) := by
    have hlook2_st2 : Env.lookup st2.env 2 = some ⟨2, outVal, .const⟩ := by
      simpa [st2, st1] using hlook2StBind4
    simpa [hout] using
      runTask_expr_local materializeProgram o 90 st2 s100 2
        (.ptr false sinkOutcomeTy) ⟨2, outVal, .const⟩ hlook2_st2
  have hzero2 : runTask materializeProgram o 91
      (.expr st2 (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st2) := by
    apply runTask_expr_intLit materializeProgram o 90 st2 s100 Ty.u64 0
      (.scalar (.int false 64 0))
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hstoreOffset : storePtrField? materializeProgram outDesc sinkOutcomeTy
      "offset" (.scalar (.int false 64 0)) h2 = .ok h3 := by
    have hboundO : (outDesc.offset + 16) + 8 ≤ a2.extent := by
      rw [hext2, hext1]; omega
    have h := materialize_storePtrField_offset h2 outDesc a2 hlook2 hconst
      hboundO 0 hval0
    simpa [h3] using h
  have hstore2 : runTask materializeProgram o 92
      (.stmt st2
        (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "offset"
          (.intLit s100 Ty.u64 0))) =
      .ex (.normal st3) := by
    have hlook2_st2 : Env.lookup st2.env 2 = some ⟨2, outVal, .const⟩ := by
      simpa [st2, st1] using hlook2StBind4
    have hstoreOffset' : storePtrField? materializeProgram outDesc sinkOutcomeTy
        "offset" (.scalar (.int false 64 0)) st2.heap = .ok h3 := by
      simpa [st2] using hstoreOffset
    have h := runTask_stmt_storeField_ptr materializeProgram o 91 st2 s100 2
      (.ptr false sinkOutcomeTy) "offset" (.intLit s100 Ty.u64 0)
      outDesc sinkOutcomeTy (.scalar (.int false 64 0))
      st2 st2 ⟨2, outVal, .const⟩ h3
      hbase2_2 hzero2 hlook2_st2 hstoreOffset'
    simpa [st3] using h
  have hnullExpr : runTask materializeProgram o 91
      (.expr st3 (.nullLit s100 materializeRetTy)) =
      .ev (.ok (.opt (.ptr false sinkPyObjectTy) none) st3) := by
    have h := runTask_expr_nullLit materializeProgram o 90 st3 s100
      (.ptr false sinkPyObjectTy)
    simpa [materializeRetTy] using h
  have hret : runTask materializeProgram o 92
      (.stmt st3 (.ret s100 (.nullLit s100 materializeRetTy))) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) :=
    runTask_stmt_ret materializeProgram o 91 st3 s100
      (.nullLit s100 materializeRetTy) (.opt (.ptr false sinkPyObjectTy) none)
      st3 hnullExpr
  have hseq3 : runTask materializeProgram o 93
      (.stmt st2
        (.seq s100
          (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "offset"
            (.intLit s100 Ty.u64 0))
          (.ret s100 (.nullLit s100 materializeRetTy)))) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) :=
    runTask_stmt_seq materializeProgram o 92 st2 s100 _ _ st3 _
      hstore2 hret
  have hseq2 : runTask materializeProgram o 94
      (.stmt st1
        (.seq s100
          (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "reason"
            (.intLit s100 Ty.u64 0))
          (.seq s100
            (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "offset"
              (.intLit s100 Ty.u64 0))
            (.ret s100 (.nullLit s100 materializeRetTy))))) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) :=
    runTask_stmt_seq materializeProgram o 93 st1 s100 _ _ st2 _
      hstore1 hseq3
  have hseq1 : runTask materializeProgram o 95
      (.stmt stBind4 materializeHandlerBody) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
    have h := runTask_stmt_seq materializeProgram o 94 stBind4 s100
      (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "status"
        materializeStatusSwitch)
      (.seq s100
        (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "reason"
          (.intLit s100 Ty.u64 0))
        (.seq s100
          (.storeField s100 (.local s100 2 (.ptr false sinkOutcomeTy)) "offset"
            (.intLit s100 Ty.u64 0))
          (.ret s100 (.nullLit s100 materializeRetTy))))
      st1 _ hstore0 hseq2
    simpa [materializeHandlerBody, materializeOutExpr] using h
  have herrLit : runTask materializeProgram o 95
      (.expr stSw (.errLit s100 sinkFailTy code)) =
      .ev (.ok (.err sinkFailTy code) stSw) :=
    runTask_expr_errLit materializeProgram o 94 stSw s100 sinkFailTy code
  have harm : runTask materializeProgram o 96
      (.stmt stSw (materializeHandlerArm code).2) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
    have hdeclArm := runTask_stmt_decl materializeProgram o 95 stSw s100 .const 4
      sinkFailTy (.errLit s100 sinkFailTy code) materializeHandlerBody
      (.err sinkFailTy code) stSw
      (.ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3))
      herrLit
      (by
        have hbody : runTask materializeProgram o 95
            (.stmt
              { stSw with env := ⟨4, .err sinkFailTy code, .const⟩ :: stSw.env }
              materializeHandlerBody) =
            .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
          simpa [stBind4, errVal] using hseq1
        exact hbody)
    simpa [materializeHandlerArm] using hdeclArm
  have hswitch : runTask materializeProgram o 97
      (.stmt stSw
        (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
          materializeOuterArms (some materializeDefaultStmt))) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
    have h := runTask_stmt_switchStmt materializeProgram o 96 stSw s100
      (.local s100 3 materializeInnerRetTy) materializeOuterArms
      (some materializeDefaultStmt) vCall stSw hscrut
    rw [hfirst] at h
    simpa [harm] using h
  have hdecl : runTask materializeProgram o 98
      (.stmt stEntry
        (.decl s100 .const 3 materializeInnerRetTy materializeInnerCall
          (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
            materializeOuterArms (some materializeDefaultStmt)))) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
    have hbody : runTask materializeProgram o 97
        (.stmt { stAfterCall with env := ⟨3, vCall, .const⟩ :: stAfterCall.env }
          (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
            materializeOuterArms (some materializeDefaultStmt))) =
        .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
      simpa [stSw] using hswitch
    have h := runTask_stmt_decl materializeProgram o 97 stEntry s100 .const 3
      materializeInnerRetTy materializeInnerCall
      (.switchStmt s100 (.local s100 3 materializeInnerRetTy)
        materializeOuterArms (some materializeDefaultStmt))
      vCall stAfterCall
      (.ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3)) hinner hbody
    simpa using h
  have hdefers3 : st3.defers = [] := by
    simp [st3, st2, st1, stBind4, stSw, stAfterCall, stEntry]
  have hblock : runTask materializeProgram o 99
      (.stmt stEntry (Stmt.block materializeFunc.span materializeFunc.body)) =
      .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
    have hb : runTask materializeProgram o 98
        (.stmt { stEntry with defers := [] } materializeFunc.body) =
        .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
      have hste : { stEntry with defers := [] } = stEntry := by simp [stEntry]
      simpa [hste, materializeFunc] using hdecl
    have h := runTask_stmt_block_returned materializeProgram o 97 stEntry
      materializeFunc.span materializeFunc.body
      (.opt (.ptr false sinkPyObjectTy) none) st3 hb hdefers3
    have hstate : { st3 with defers := stEntry.defers } = st3 := by
      have he : stEntry.defers = [] := rfl
      rw [he, ← hdefers3]
    simpa [hstate] using h
  have hlen : args.length = materializeFunc.params.length := by
    simp [args, materializeFunc]
  have hty : (.opt (.ptr false sinkPyObjectTy) none : Val).hasTy
      materializeFunc.ret = true := by
    simp [materializeFunc, materializeRetTy, Val.hasTy, Val.ty?, ty_beq_self]
  have hfunc : materializeProgram.func? 0 = some materializeFunc := by
    simp [materializeProgram, materializeFunc, Program.func?]
  have hCallRun : runTask materializeProgram o 100 (.call 0 args st) =
      .run (.ok (.opt (.ptr false sinkPyObjectTy) none)
        { st3 with env := st.env, defers := st.defers }) := by
    have hbodyCall : runTask materializeProgram o 99
        (.stmt { st with env := Env.ofParams materializeFunc.params args, defers := [] }
          (Stmt.block materializeFunc.span materializeFunc.body)) =
        .ex (.returned (.opt (.ptr false sinkPyObjectTy) none) st3) := by
      simpa [stEntry, penv] using hblock
    exact runTask_call_returned materializeProgram o 99 0 args st
      materializeFunc (.opt (.ptr false sinkPyObjectTy) none) st3
      hfunc hlen hbodyCall hty
  simp only [call]
  have hCallRun' : runTask materializeProgram o 100
      (.call 0 [docVal, nVal, outVal] st) =
      .run (.ok (.opt (.ptr false sinkPyObjectTy) none)
        { st3 with env := st.env, defers := st.defers }) := by
    simpa [args] using hCallRun
  rw [hCallRun']
  have hstate : { st3 with env := st.env, defers := st.defers } =
      { st with heap :=
          materializeOutcomeHeap h' outDesc (materializeFailStatus code) 0 0 } := by
    simp [st3, st2, st1, stBind4, stSw, stAfterCall, stEntry, h1, h2, h3,
      materializeOutcomeHeap]
  rw [hstate]
  rfl

/-! ## Outcome readout and non-vacuity witnesses -/

theorem materializeOutcomeHeap_readout (h : Heap) (d : PtrDesc)
    (status reason offset : Nat) (a : Alloc)
    (hlook : h.lookup d.alloc = some a) :
    ∃ a', (materializeOutcomeHeap h d status reason offset).lookup d.alloc =
        some a' ∧
      a'.bytes d.offset = UInt8.ofNat status ∧
      a'.bytes (d.offset + 8) = UInt8.ofNat reason ∧
      a'.bytes (d.offset + 16) = UInt8.ofNat offset ∧
      a'.init d.offset = true ∧
      a'.init (d.offset + 8) = true ∧
      a'.init (d.offset + 16) = true := by
  let a1 : Alloc :=
    { a with
      bytes := fun j =>
        if j < d.offset + 8 ∧ d.offset ≤ j then
          UInt8.ofNat (Nat.shiftRight status (8 * (j - d.offset)))
        else a.bytes j
      init := fun j =>
        if j < d.offset + 8 ∧ d.offset ≤ j then true else a.init j }
  have hl1 : (materializeHeapWrite h d.alloc d.offset status 8).lookup d.alloc =
      some a1 := by
    simpa [a1] using
      materializeHeapWrite_lookup_exact h d.alloc d.offset status 8 a hlook
  let a2 : Alloc :=
    { a1 with
      bytes := fun j =>
        if j < (d.offset + 8) + 8 ∧ d.offset + 8 ≤ j then
          UInt8.ofNat (Nat.shiftRight reason (8 * (j - (d.offset + 8))))
        else a1.bytes j
      init := fun j =>
        if j < (d.offset + 8) + 8 ∧ d.offset + 8 ≤ j then true else a1.init j }
  have hl2 :
      (materializeHeapWrite (materializeHeapWrite h d.alloc d.offset status 8)
        d.alloc (d.offset + 8) reason 8).lookup d.alloc = some a2 := by
    simpa [a2] using
      materializeHeapWrite_lookup_exact
        (materializeHeapWrite h d.alloc d.offset status 8) d.alloc
        (d.offset + 8) reason 8 a1 hl1
  let a3 : Alloc :=
    { a2 with
      bytes := fun j =>
        if j < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ j then
          UInt8.ofNat (Nat.shiftRight offset (8 * (j - (d.offset + 16))))
        else a2.bytes j
      init := fun j =>
        if j < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ j then true else a2.init j }
  have hl3 :
      (materializeOutcomeHeap h d status reason offset).lookup d.alloc =
        some a3 := by
    have h3 := materializeHeapWrite_lookup_exact
      (materializeHeapWrite
        (materializeHeapWrite h d.alloc d.offset status 8)
        d.alloc (d.offset + 8) reason 8)
      d.alloc (d.offset + 16) offset 8 a2 hl2
    simpa [materializeOutcomeHeap, a3] using h3
  have h016 : ¬ (d.offset < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ d.offset) := by
    omega
  have h08 : ¬ (d.offset < (d.offset + 8) + 8 ∧ d.offset + 8 ≤ d.offset) := by
    omega
  have h00 : d.offset < d.offset + 8 ∧ d.offset ≤ d.offset := by omega
  have hR16 :
      ¬ (d.offset + 8 < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ d.offset + 8) := by
    omega
  have hR8 :
      d.offset + 8 < (d.offset + 8) + 8 ∧ d.offset + 8 ≤ d.offset + 8 := by
    omega
  have hO16 :
      d.offset + 16 < (d.offset + 16) + 8 ∧ d.offset + 16 ≤ d.offset + 16 := by
    omega
  refine ⟨a3, hl3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a3, a2, a1]
    rw [if_neg h016, if_neg h08, if_pos h00]
    simp [Nat.sub_self]
  · dsimp [a3, a2, a1]
    rw [if_neg hR16, if_pos hR8]
    simp [Nat.sub_self]
  · dsimp [a3, a2, a1]
    rw [if_pos hO16]
    simp [Nat.sub_self]
  · dsimp [a3, a2, a1]
    rw [if_neg h016, if_neg h08, if_pos h00]
  · dsimp [a3, a2, a1]
    rw [if_neg hR16, if_pos hR8]
  · dsimp [a3, a2, a1]
    rw [if_pos hO16]

def materializeOutPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := false, many := false }

def materializeOutVal : Val := .singlePtr materializeOutPtr sinkOutcomeTy

def materializeStartHeap : Heap :=
  Heap.empty.setAlloc 0 (Alloc.empty 24)

def materializeStartState : State :=
  { initialState with heap := materializeStartHeap }

private theorem materializeStartHeap_lookup :
    materializeStartHeap.lookup 0 = some (Alloc.empty 24) := by
  simp [materializeStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

def materializeSuccessPayload : Val :=
  .opt (.ptr false sinkPyObjectTy)
    (some (.singlePtr materializeOutPtr sinkPyObjectTy))

def materializeSuccessOracle : ExternOracle :=
  ⟨fun fid _ h =>
    if fid = 1000 then
      some (.ok (.ok materializeInnerRetTy materializeSuccessPayload, h))
    else none⟩

def materializeErrorOracle (code : Nat) : ExternOracle :=
  ⟨fun fid _ h =>
    if fid = 1000 then
      some (.ok (.err materializeInnerRetTy code, h))
    else none⟩

def materializeDocVal : Val := .scalar (.int false 64 1)

def materializeNVal : Val := .scalar (.int false 64 0)

theorem materialize_success_witness :
    call materializeProgram materializeSuccessOracle 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok materializeSuccessPayload materializeStartState := by
  have hpayload : materializeSuccessPayload.hasTy materializeRetTy = true := by
    simp [materializeSuccessPayload, materializeRetTy, Val.hasTy, Val.ty?,
      ty_beq_self]
  have hcall : materializeSuccessOracle.call 1000
      [materializeDocVal, materializeNVal, materializeOutVal]
      materializeStartState.heap =
      some (.ok (.ok materializeInnerRetTy materializeSuccessPayload,
        materializeStartState.heap)) := by
    simp [materializeSuccessOracle]
  have h := materialize_program_success materializeSuccessOracle
    materializeDocVal materializeNVal materializeOutVal
    materializeSuccessPayload materializeStartState
    materializeStartState.heap hpayload hcall
  simpa using h

theorem materialize_error_witness (code : Nat)
    (hcode : code = 0 ∨ code = 1 ∨ code = 2) :
    call materializeProgram (materializeErrorOracle code) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr (materializeFailStatus code) 0 0 } := by
  have hout : materializeOutVal =
      .singlePtr materializeOutPtr sinkOutcomeTy := rfl
  have hconst : materializeOutPtr.isConst = false := rfl
  have hlook : materializeStartState.heap.lookup materializeOutPtr.alloc =
      some (Alloc.empty 24) := by
    simpa [materializeStartState, materializeOutPtr] using materializeStartHeap_lookup
  have hbound : materializeOutPtr.offset + 24 ≤ (Alloc.empty 24).extent := by
    simp [materializeOutPtr, Alloc.empty]
  have hcall : (materializeErrorOracle code).call 1000
      [materializeDocVal, materializeNVal, materializeOutVal]
      materializeStartState.heap =
      some (.ok (.err materializeInnerRetTy code,
        materializeStartState.heap)) := by
    simp [materializeErrorOracle]
  exact materialize_program_error (materializeErrorOracle code)
    materializeDocVal materializeNVal materializeOutVal code
    materializeStartState materializeStartState.heap
    materializeOutPtr (Alloc.empty 24) hcode hout hconst hlook hbound hcall

theorem materialize_error_witness_code_zero :
    call materializeProgram (materializeErrorOracle 0) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 102 0 0 } := by
  simpa [materializeFailStatus] using materialize_error_witness 0 (by decide)

theorem materialize_error_witness_code_one :
    call materializeProgram (materializeErrorOracle 1) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 100 0 0 } := by
  simpa [materializeFailStatus] using materialize_error_witness 1 (by decide)

theorem materialize_error_witness_code_two :
    call materializeProgram (materializeErrorOracle 2) 100 0
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 101 0 0 } := by
  simpa [materializeFailStatus] using materialize_error_witness 2 (by decide)

theorem materializeOutcomeHeap_witness_readout (status : Nat) :
    ∃ a, (materializeOutcomeHeap materializeStartHeap materializeOutPtr
          status 0 0).lookup 0 = some a ∧
      a.bytes 0 = UInt8.ofNat status ∧
      a.bytes 8 = (0 : UInt8) ∧
      a.bytes 16 = (0 : UInt8) ∧
      a.init 0 = true ∧
      a.init 8 = true ∧
      a.init 16 = true := by
  have h := materializeOutcomeHeap_readout materializeStartHeap materializeOutPtr
    status 0 0 (Alloc.empty 24) materializeStartHeap_lookup
  simpa [materializeOutPtr] using h

#print axioms materialize_program_wf
#print axioms materializeStatusSwitch_eval
#print axioms materializeStatusSwitch_values
#print axioms materializeStatusSwitch_noMatch
#print axioms materialize_program_unmodeled
#print axioms materialize_program_success
#print axioms materialize_program_error
#print axioms materializeOutcomeHeap_readout
#print axioms materialize_success_witness
#print axioms materialize_error_witness
#print axioms materialize_error_witness_code_zero
#print axioms materialize_error_witness_code_one
#print axioms materialize_error_witness_code_two
#print axioms materializeOutcomeHeap_witness_readout

end Zjson.Theory.ZigSubset.SourceClosure
