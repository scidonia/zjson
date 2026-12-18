/-
Source closure of the shipped `Parser.literalWord` inline byte loop
(`python/src/zigolean_fused_ext.zig:1020-1023`):

    inline for (0..ln) |e| {
        if (d[@intCast(start + e)] != text[e])
            return self.fail(sink.reason_bad_literal, start + e);
    }

The JsonSurface extension parser and AST now admit `inline for (lo..hi) |x|`
over comptime integer bounds, and the Z0 source encoder lowers it to the
existing `Stmt.inlineFor`.  The exact four-line slice is embedded in a
synthetic harness with the comptime length `ln = 3`, the document pointer,
the start offset, and the text slice; `self.fail` remains an `ExternOracle`
boundary.  The recorded program is checked against the encoder and its
well-formedness and matching / mismatching denotations are proved.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (PtrDesc SliceDesc)

private abbrev s100 : Span := ⟨0, 100⟩

private def ifSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

/-! ## Exact source pin -/

def inlineForSourceText : String :=
  "                inline for (0..ln) |e| {\n" ++
  "                    if (d[@intCast(start + e)] != text[e])\n" ++
  "                        return self.fail(sink.reason_bad_literal, start + e);\n" ++
  "                }\n"

def inlineForSha256 : String :=
  "062836a07f7fee189a1412047b299940595c58761da8d24ed0afbaf19b1d118e"

def inlineForPins : List SourcePin :=
  [⟨"Parser.literalWord inline for", "python/src/zigolean_fused_ext.zig",
      1020, 1023, inlineForSourceText, inlineForSha256⟩]

private def ifDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem inlineForPins_count : inlineForPins.length = 1 := by
  decide

theorem inlineForPins_digests :
    inlineForPins.all (fun p => ifDigestShape p.sha256) = true := by
  decide

#eval do
  for p in inlineForPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"InlineFor source pin missing: {p.symbol}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"InlineFor source pin line mismatch: {p.symbol}")
  IO.println s!"InlineFor source pins: {inlineForPins.length} slices, all occur verbatim"

/-! ## Harness and recorded Z0 program -/

def inlineForHarnessText : String :=
  "const ln: usize = 3;\n" ++
  "fn __fragment(self: *Parser, d: [*]const u8, start: u64, text: []const u8) ScanError!void {\n" ++
  inlineForSourceText ++
  "    return;\n" ++
  "}\n"

def ifParserTy : Ty := .strct "Parser" false []

def ifScanErrorTy : Ty := .errorUnion [0, 1, 2, 3] .unit

def ifFailDecl : ExternDecl :=
  { id := 1000,
    params := [.ptr false ifParserTy, Ty.cInt, Ty.u64],
    ret := ifScanErrorTy, variadic := false, cCall := false }

def ifReasonGlobal : GlobalDecl := ⟨"reason_bad_literal", Ty.cInt, 3⟩

def ifLnGlobal : GlobalDecl := ⟨"ln", Ty.usize, 3⟩

def ifSelfExpr : Expr := .local s100 0 (.ptr false ifParserTy)
def ifDExpr : Expr := .local s100 1 (.manyPtr true Ty.u8)
def ifStartExpr : Expr := .local s100 2 Ty.u64
def ifTextExpr : Expr := .local s100 3 (.slice true Ty.u8)
def ifEExpr : Expr := .local s100 4 Ty.usize

def ifStartPlusE : Expr :=
  .binop s100 Ty.u64 .add ifStartExpr ifEExpr

def ifCondExpr : Expr :=
  .binop s100 .bool .ne
    (.index s100 Ty.u8 ifDExpr
      (.cast s100 .intCast Ty.usize ifStartPlusE))
    (.index s100 Ty.u8 ifTextExpr ifEExpr)

def ifFailCall : Expr :=
  .callExtern s100 1000 ifScanErrorTy
    [ifSelfExpr,
     .comptimeConst s100 Ty.cInt "reason_bad_literal",
     .binop s100 Ty.u64 .add ifStartExpr ifEExpr]

def ifThenStmt : Stmt := .ret s100 ifFailCall

def ifBodyStmt : Stmt :=
  .seq s100
    (.ite s100 ifCondExpr ifThenStmt (.skip s100))
    (.skip s100)

def ifLoopStmt : Stmt :=
  .inlineFor s100 3 4 ifBodyStmt

def ifFunc : Func :=
  { span := s100
    id := 0
    params :=
      [⟨s100, 0, .ptr false ifParserTy⟩,
       ⟨s100, 1, .manyPtr true Ty.u8⟩,
       ⟨s100, 2, Ty.u64⟩,
       ⟨s100, 3, .slice true Ty.u8⟩]
    ret := ifScanErrorTy
    body := .seq s100 ifLoopStmt (.ret s100 (.unitLit s100)) }

def ifProgram : Program :=
  { funcs := [ifFunc], externs := [ifFailDecl], asserts := [],
    entry := 0, layout := [], globals := [ifReasonGlobal, ifLnGlobal],
    tables := [] }

private def ifCtx : EncCtx :=
  { types := [("Parser", ifParserTy), ("ScanError", ifScanErrorTy)],
    errorNames := errorNameTable,
    globals := [ifReasonGlobal],
    externs := [ifFailDecl],
    externSigs := [("fail", 1000,
      [.ptr false ifParserTy, Ty.cInt, Ty.u64], ifScanErrorTy)],
    spans := ifSpans }

#guard (match encodeSourceExt? ifCtx inlineForHarnessText with
  | some p =>
      p.funcs == [ifFunc] &&
        p.externs == [ifFailDecl] &&
        p.asserts.isEmpty &&
        p.entry == ifProgram.entry &&
        p.layout == ifProgram.layout &&
        p.globals == ifProgram.globals &&
        p.tables == ifProgram.tables
  | none => false)

theorem inlineFor_program_wf : ifProgram.wf = true := by
  decide

/-! ## Heap and read lemmas -/

def ifDocDesc : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def ifTextDesc : SliceDesc :=
  ⟨1, 0, 3, Zjson.Core.AccessMode.readOnly⟩

def ifBytesAlloc (bs : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n
    bytes := fun j => if j < n then bs j else 0
    init := fun j => decide (j < n) }

def ifInitHeap (db tb : Nat → UInt8) : Heap :=
  (Heap.empty.setAlloc 0 (ifBytesAlloc db 3)).setAlloc 1 (ifBytesAlloc tb 3)

private theorem if_heap_lookup0 (db tb : Nat → UInt8) :
    (ifInitHeap db tb).lookup 0 = some (ifBytesAlloc db 3) := by
  simp [ifInitHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem if_heap_lookup1 (db tb : Nat → UInt8) :
    (ifInitHeap db tb).lookup 1 = some (ifBytesAlloc tb 3) := by
  simp [ifInitHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem if_read_doc (db tb : Nat → UInt8) (k : Nat) (hk : k < 3) :
    PtrOps.readVal? ifDocDesc Ty.u8 (ifInitHeap db tb) k =
      .ok (.scalar (.int false 8 (db k).toNat)) := by
  let a := ifBytesAlloc db 3
  have hlook : (ifInitHeap db tb).lookup 0 = some a :=
    if_heap_lookup0 db tb
  have hk1 : k + 1 ≤ 3 := by omega
  have hreadable : a.readable k = true := by
    simp [a, ifBytesAlloc, Alloc.readable, Alloc.inBounds, hk]
  have huninit : Ptr.uninit? a k 1 = none := by
    simp [Ptr.uninit?, hreadable]
  have hbytes : Ptr.bytesNat a k 1 = (db k).toNat := by
    simp [Ptr.bytesNat, a, ifBytesAlloc, hk]
  have hcore : (Ty.u8).byteSize? = some 1 := by decide
  have hle : decide (ifDocDesc.offset + k * ifDocDesc.elem.bytes +
      ifDocDesc.elem.bytes ≤ a.extent) = true := by
    have hext : a.extent = 3 := rfl
    apply decide_eq_true
    simp [ifDocDesc, ifBytesAlloc]
    omega
  have hfault : Ptr.readFault? ifDocDesc (ifInitHeap db tb) k = none := by
    unfold Ptr.readFault?
    rw [show (ifInitHeap db tb).lookup ifDocDesc.alloc = some a by
      simpa [ifDocDesc] using hlook]
    dsimp only
    rw [hle]
    simpa [ifDocDesc] using huninit
  have hread : Ptr.read? ifDocDesc (ifInitHeap db tb) k = .ok (db k).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [ifDocDesc, hlook, hbytes]
  have hlt8 : (db k).toNat < 2 ^ 8 := by
    have h0 := (db k).toNat_lt
    omega
  have hof : Val.ofIntAt? Ty.u8 (db k).toNat =
      some (.scalar (.int false 8 (db k).toNat)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hlt8]
  have hval : PtrOps.readVal? ifDocDesc Ty.u8 (ifInitHeap db tb) k =
      .ok (.scalar (.int false 8 (db k).toNat)) := by
    have helemb : (ifDocDesc.elem).bytes = 1 := rfl
    simp [PtrOps.readVal?, hcore, Ty.byteSize?, hread, hof, helemb]
  exact hval

private theorem if_slice_read (db tb : Nat → UInt8) (k : Nat) (hk : k < 3) :
    Slice.read? ifTextDesc (ifInitHeap db tb) k = .ok (tb k) := by
  let a := ifBytesAlloc tb 3
  have hlook : (ifInitHeap db tb).lookup 1 = some a :=
    if_heap_lookup1 db tb
  have hinit : a.init k = true := by
    simp [a, ifBytesAlloc, hk]
  have hfault : Slice.readFault? ifTextDesc (ifInitHeap db tb) k = none := by
    unfold Slice.readFault?
    have hb : Slice.boundsFault? ifTextDesc (ifInitHeap db tb) = none := by
      unfold Slice.boundsFault?
      simp [ifTextDesc, Slice.stop, hlook, a, ifBytesAlloc]
    rw [hb]
    simp [ifTextDesc, hlook, hinit, hk]
  have hbyte : a.bytes k = tb k := by
    simp [a, ifBytesAlloc, hk]
  unfold Slice.read?
  rw [hfault]
  simp [ifTextDesc, hlook, hbyte]

private theorem if_readNat?_one
    (s : Slice) (h : Heap) (base : Nat) (b : UInt8)
    (hbyte : SliceOps.byteAt? s h base = .ok b)
    (hbase : base + 1 ≤ s.length) :
    SliceOps.readNat? s h base 1 = .ok b.toNat := by
  unfold SliceOps.readNat?
  rw [if_pos hbase]
  have hstep0 : SliceOps.readNatAux s h base 1 0 =
      match SliceOps.byteAt? s h base with
      | .error f => .error f
      | .ok b' =>
          match SliceOps.readNatAux s h base 1 1 with
          | .ok rest => .ok (Nat.shiftLeft b'.toNat (8 * 0) ||| rest)
          | .error f => .error f := by
    rw [SliceOps.readNatAux.eq_def]
    simp only [Nat.zero_lt_one, if_true, Nat.add_zero, Nat.zero_add,
      Nat.shiftLeft_eq, Nat.mul_zero]
    cases SliceOps.byteAt? s h base with
    | error f => rfl
    | ok b' => rfl
  have hstep1 : SliceOps.readNatAux s h base 1 1 = .ok 0 := by
    rw [SliceOps.readNatAux.eq_def]
    simp
  rw [hstep0, hbyte, hstep1]
  simp [Nat.shiftLeft_eq]

private theorem if_slice_readElem (d : SliceDesc) (h : Heap) (k : Nat)
    (b : UInt8) (hread : Slice.read? d h k = .ok b) :
    SliceOps.readElem? d Ty.u8 h k =
      .ok (.scalar (.int false 8 b.toNat)) := by
  have hnotptr : ptrFieldOK Ty.u8 = false := by decide
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  have hrf_none : Slice.readFault? d h k = none := by
    have hread' := hread
    unfold Slice.read? at hread'
    cases hrf : Slice.readFault? d h k with
    | some f =>
        rw [hrf] at hread'
        cases hread'
    | none => rfl
  have hbf_none : Slice.boundsFault? d h = none := by
    have hrf2 := hrf_none
    unfold Slice.readFault? at hrf2
    cases hbf : Slice.boundsFault? d h with
    | some f =>
        rw [hbf] at hrf2
        cases hrf2
    | none => rfl
  have hlt : k < d.length := by
    by_cases hk : k < d.length
    · exact hk
    · exfalso
      have hrf2 := hrf_none
      unfold Slice.readFault? at hrf2
      rw [hbf_none] at hrf2
      simp only at hrf2
      rw [if_neg hk] at hrf2
      cases hrf2
  have hk1 : k + 1 ≤ d.length := Nat.succ_le_of_lt hlt
  have hbyte : SliceOps.byteAt? d h k = .ok b := by
    unfold SliceOps.byteAt?
    rw [hread]
  have hnat := if_readNat?_one d h k b hbyte hk1
  have hlt8 : b.toNat < 2 ^ 8 := by
    have h0 := b.toNat_lt
    omega
  have hof : Val.ofIntAt? Ty.u8 b.toNat =
      some (.scalar (.int false 8 b.toNat)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hlt8]
  simp [SliceOps.readElem?, hnotptr, hsz, hk1, hnat, hof]

/-! ## Semantic evaluation helpers -/

private theorem if_expr_local (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (x : LocalId) (ty : Ty) (b : Binding)
    (h : Env.lookup st.env x = some b) :
    runTask p o (fuel + 1) (.expr st (.local s x ty)) =
      .ev (.ok b.val st) := by
  rw [runTask.eq_def]; simp [h]

private theorem if_args_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) :
    runTask p o (fuel + 1) (.args st []) = .evArgs (.ok [] st) := by
  rw [runTask.eq_def]

private theorem if_args_cons (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (e : Expr) (rest : List Expr) (v : Val)
    (st1 : State) (vs : List Val) (st2 : State)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st1))
    (hr : runTask p o fuel (.args st1 rest) = .evArgs (.ok vs st2)) :
    runTask p o (fuel + 1) (.args st (e :: rest)) =
      .evArgs (.ok (v :: vs) st2) := by
  rw [runTask.eq_def]
  simp [evalThen, argsThen, TaskRes.asEval, TaskRes.asArgs, he, hr]

private theorem if_expr_callExtern (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (v : Val) (h' : Heap)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : o.call fid vs st'.heap = some (.ok (v, h'))) :
    runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
      .ev (.ok v { st' with heap := h' }) := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem if_stmt_skip (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem if_stmt_ret (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

private theorem if_stmt_ite_true (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (cond : Expr) (t e : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st'))
    (hbr : runTask p o fuel (.stmt st' t) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbr]

private theorem if_stmt_ite_false (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (cond : Expr) (t e : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st'))
    (hbr : runTask p o fuel (.stmt st' e) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s cond t e)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbr]

private theorem if_stmt_seq_normal (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st1 : State) (s : Span) (a b : Stmt) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem if_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (v : Val) (st' : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem if_stmt_block_returned (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (s : Span) (body : Stmt) (v : Val) (st' : State)
    (hbody : runTask p o (F + 1)
      (.stmt { st with defers := [] } body) = .ex (.returned v st'))
    (hdefers : st'.defers = []) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.returned v { st' with defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, TaskRes.asDefs, hbody, hdefers,
    runTask_defers_nil_succ]

private theorem if_stmt_inlineFor_eval
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (s : Span) (n : Nat) (x : LocalId) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.inlineFor s n x body)) =
      runTask p o fuel (.inlineFor st 0 n x body) := by
  rw [runTask.eq_def]

private theorem if_task_inlineFor_done
    (p : Program) (o : ExternOracle) (fuel k n : Nat)
    (st : State) (x : LocalId) (body : Stmt) (hk : k ≥ n) :
    runTask p o (fuel + 1) (.inlineFor st k n x body) = .ex (.normal st) := by
  rw [runTask.eq_def]
  simp [hk]

private theorem if_task_inlineFor_normal
    (p : Program) (o : ExternOracle) (fuel k n : Nat)
    (st st' : State) (x : LocalId) (body : Stmt) (r : TaskRes)
    (hk : ¬ k ≥ n)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, .scalar (.int false 64 k), .const⟩ :: st.env }
        body) = .ex (.normal st'))
    (hrest : runTask p o fuel
      (.inlineFor { st' with env := st.env } (k + 1) n x body) = r) :
    runTask p o (fuel + 1) (.inlineFor st k n x body) = r := by
  rw [runTask.eq_def]
  simp [hk, hbody, hrest, TaskRes.asExit]

private theorem if_task_inlineFor_returned
    (p : Program) (o : ExternOracle) (fuel k n : Nat)
    (st st' : State) (x : LocalId) (body : Stmt) (v : Val)
    (hk : ¬ k ≥ n)
    (hbody : runTask p o fuel
      (.stmt { st with env := ⟨x, .scalar (.int false 64 k), .const⟩ :: st.env }
        body) = .ex (.returned v st')) :
    runTask p o (fuel + 1) (.inlineFor st k n x body) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [hk, hbody, TaskRes.asExit]

private theorem if_call_returned_errorUnion_ok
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

private theorem if_call_returned (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func) (v : Val) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel
      (.stmt { st with env := Env.ofParams f.params args, defers := [] }
        (Stmt.block f.span f.body)) = .ex (.returned v st'))
    (hty : v.hasTy f.ret = true) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.ok v { st' with env := st.env, defers := st.defers }) := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody, hty]

private theorem if_evalBin_ne_u8 (a b : Nat) :
    evalBin .ne (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  have hval : (Val.scalar (.int false 8 a) != Val.scalar (.int false 8 b)) =
      decide (a ≠ b) := by
    by_cases hab : a = b
    · subst hab
      have hrefl : (Val.scalar (.int false 8 a) == Val.scalar (.int false 8 a)) = true :=
        Val.eq_refl _
      have hne : (Val.scalar (.int false 8 a) != Val.scalar (.int false 8 a)) = false := by
        simp [bne, hrefl]
      rw [hne]; simp
    · have hneVal : Val.scalar (.int false 8 a) ≠ Val.scalar (.int false 8 b) := by
        intro hq
        injection hq with hsv
        injection hsv with _ _ hxy
        exact hab hxy
      have heqfalse : (Val.scalar (.int false 8 a) == Val.scalar (.int false 8 b)) = false := by
        cases hb : (Val.scalar (.int false 8 a) == Val.scalar (.int false 8 b)) with
        | false => rfl
        | true => exact absurd (Val.eq_sound hb) hneVal
      have hnetrue : (Val.scalar (.int false 8 a) != Val.scalar (.int false 8 b)) = true := by
        simp [bne, heqfalse]
      rw [hnetrue]
      exact (decide_eq_true hab).symm
  simp [evalBin, hval]

private theorem if_evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem if_evalCast_intCast_usize (k : Nat) (hk : k < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 k)) =
      .ok (.scalar (.int false 64 k)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hk]

private theorem if_evalIndex_manyPtr (d : PtrDesc) (h : Heap) (k : Nat)
    (v : Val) (hread : PtrOps.readVal? d Ty.u8 h k = .ok v) :
    evalIndex h (.manyPtr d Ty.u8) (.scalar (.int false 64 k)) = .ok v := by
  simp [evalIndex, Val.asNat?, liftAccessExcept, hread]

private theorem if_evalIndex_slice (d : SliceDesc) (h : Heap) (k : Nat)
    (v : Val) (hread : SliceOps.readElem? d Ty.u8 h k = .ok v) :
    evalIndex h (.slice d Ty.u8) (.scalar (.int false 64 k)) = .ok v := by
  simp [evalIndex, Val.asNat?, liftAccessExcept, hread]

/-! ## Body evaluation -/

private theorem if_expr_index (p : Program) (o : ExternOracle) (fuel : Nat)
    (st stb sti : State) (s : Span) (ty : Ty) (base idx : Expr)
    (vb vi : Val) (r : Val)
    (hb : runTask p o fuel (.expr st base) = .ev (.ok vb stb))
    (hi : runTask p o fuel (.expr stb idx) = .ev (.ok vi sti))
    (hidx : evalIndex sti.heap vb vi = .ok r) :
    runTask p o (fuel + 1) (.expr st (.index s ty base idx)) =
      .ev (.ok r sti) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, hi, hidx]

private theorem if_cond_eval
    (p : Program) (o : ExternOracle) (db tb : Nat → UInt8)
    (F : Nat) (st : State) (k : Nat) (hk : k < 3)
    (hheap : st.heap = ifInitHeap db tb)
    (hd : Env.lookup st.env 1 = some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩)
    (hstart : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 0), .const⟩)
    (htext : Env.lookup st.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩)
    (he : Env.lookup st.env 4 = some ⟨4, .scalar (.int false 64 k), .const⟩) :
    runTask p o (F + 18) (.expr st ifCondExpr) =
      .ev (.ok (.scalar (.bool (decide ((db k).toNat ≠ (tb k).toNat)))) st) := by
  have hk64 : k < 2 ^ 64 := by omega
  have hst14 : runTask p o (F + 14) (.expr st ifStartExpr) =
      .ev (.ok (.scalar (.int false 64 0)) st) := by
    unfold ifStartExpr
    exact if_expr_local p o (F + 13) st s100 2 Ty.u64
      ⟨2, .scalar (.int false 64 0), .const⟩ hstart
  have he14 : runTask p o (F + 14) (.expr st ifEExpr) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
    unfold ifEExpr
    exact if_expr_local p o (F + 13) st s100 4 Ty.usize
      ⟨4, .scalar (.int false 64 k), .const⟩ he
  have hadd15 : runTask p o (F + 15) (.expr st ifStartPlusE) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
    unfold ifStartPlusE
    have hbin := runTask_expr_binop p o (F + 14) st s100 Ty.u64 .add
      ifStartExpr ifEExpr (.scalar (.int false 64 0))
      (.scalar (.int false 64 k)) (.scalar (.int false 64 k))
      hst14 he14 (by simpa using if_evalBin_add_u64 0 k (by omega))
    simpa using hbin
  have hcast16 : runTask p o (F + 16)
      (.expr st (.cast s100 .intCast Ty.usize ifStartPlusE)) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
    rw [runTask.eq_def]
    simp [evalThen, TaskRes.asEval, hadd15,
      if_evalCast_intCast_usize k hk64]
  have hd16 : runTask p o (F + 16) (.expr st ifDExpr) =
      .ev (.ok (.manyPtr ifDocDesc Ty.u8) st) := by
    unfold ifDExpr
    exact if_expr_local p o (F + 15) st s100 1 (.manyPtr true Ty.u8)
      ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩ hd
  have htext16 : runTask p o (F + 16) (.expr st ifTextExpr) =
      .ev (.ok (.slice ifTextDesc Ty.u8) st) := by
    unfold ifTextExpr
    exact if_expr_local p o (F + 15) st s100 3 (.slice true Ty.u8)
      ⟨3, .slice ifTextDesc Ty.u8, .const⟩ htext
  have he16 : runTask p o (F + 16) (.expr st ifEExpr) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
    unfold ifEExpr
    exact if_expr_local p o (F + 15) st s100 4 Ty.usize
      ⟨4, .scalar (.int false 64 k), .const⟩ he
  have hreadDoc := if_read_doc db tb k hk
  have hidxDoc : evalIndex st.heap (.manyPtr ifDocDesc Ty.u8)
      (.scalar (.int false 64 k)) =
      .ok (.scalar (.int false 8 (db k).toNat)) := by
    rw [hheap]
    exact if_evalIndex_manyPtr ifDocDesc (ifInitHeap db tb) k _
      (by rw [hreadDoc])
  have hleft17 : runTask p o (F + 17)
      (.expr st (.index s100 Ty.u8 ifDExpr
        (.cast s100 .intCast Ty.usize ifStartPlusE))) =
      .ev (.ok (.scalar (.int false 8 (db k).toNat)) st) :=
    if_expr_index p o (F + 16) st st st s100 Ty.u8 ifDExpr
      (.cast s100 .intCast Ty.usize ifStartPlusE)
      (.manyPtr ifDocDesc Ty.u8) (.scalar (.int false 64 k))
      (.scalar (.int false 8 (db k).toNat)) hd16 hcast16 hidxDoc
  have hsliceRead : Slice.read? ifTextDesc (ifInitHeap db tb) k = .ok (tb k) :=
    if_slice_read db tb k hk
  have hreadText := if_slice_readElem ifTextDesc (ifInitHeap db tb) k (tb k)
    hsliceRead
  have hidxText : evalIndex st.heap (.slice ifTextDesc Ty.u8)
      (.scalar (.int false 64 k)) =
      .ok (.scalar (.int false 8 (tb k).toNat)) := by
    rw [hheap]
    exact if_evalIndex_slice ifTextDesc (ifInitHeap db tb) k _
      (by rw [hreadText])
  have hright17 : runTask p o (F + 17)
      (.expr st (.index s100 Ty.u8 ifTextExpr ifEExpr)) =
      .ev (.ok (.scalar (.int false 8 (tb k).toNat)) st) :=
    if_expr_index p o (F + 16) st st st s100 Ty.u8 ifTextExpr ifEExpr
      (.slice ifTextDesc Ty.u8) (.scalar (.int false 64 k))
      (.scalar (.int false 8 (tb k).toNat)) htext16 he16 hidxText
  have hcond := runTask_expr_binop p o (F + 17) st s100 .bool .ne
    (.index s100 Ty.u8 ifDExpr
      (.cast s100 .intCast Ty.usize ifStartPlusE))
    (.index s100 Ty.u8 ifTextExpr ifEExpr)
    (.scalar (.int false 8 (db k).toNat))
    (.scalar (.int false 8 (tb k).toNat))
    (.scalar (.bool (decide ((db k).toNat ≠ (tb k).toNat))))
    hleft17 hright17 (if_evalBin_ne_u8 (db k).toNat (tb k).toNat)
  simpa [ifCondExpr] using hcond

private theorem if_body_normal
    (p : Program) (o : ExternOracle) (db tb : Nat → UInt8)
    (F : Nat) (st : State) (k : Nat) (hk : k < 3)
    (hheap : st.heap = ifInitHeap db tb)
    (hbyte : db k = tb k)
    (hd : Env.lookup st.env 1 = some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩)
    (hstart : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 0), .const⟩)
    (htext : Env.lookup st.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩)
    (he : Env.lookup st.env 4 = some ⟨4, .scalar (.int false 64 k), .const⟩) :
    runTask p o (F + 20) (.stmt st ifBodyStmt) =
      .ex (.normal st) := by
  have hcond := if_cond_eval p o db tb F st k hk hheap hd hstart htext he
  have hdec : decide ((db k).toNat ≠ (tb k).toNat) = false := by
    rw [hbyte]
    simp
  have hcondF : runTask p o (F + 18) (.expr st ifCondExpr) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [hdec] using hcond
  have hskip18 : runTask p o (F + 18) (.stmt st (.skip s100)) =
      .ex (.normal st) := if_stmt_skip p o (F + 17) st s100
  have hite19 : runTask p o (F + 19)
      (.stmt st (.ite s100 ifCondExpr ifThenStmt (.skip s100))) =
      .ex (.normal st) :=
    if_stmt_ite_false p o (F + 18) st st s100 ifCondExpr ifThenStmt
      (.skip s100) (.ex (.normal st)) hcondF hskip18
  have hskip19 : runTask p o (F + 19) (.stmt st (.skip s100)) =
      .ex (.normal st) := if_stmt_skip p o (F + 18) st s100
  have hseq : runTask p o (F + 20) (.stmt st ifBodyStmt) =
      .ex (.normal st) := by
    unfold ifBodyStmt
    have h := if_stmt_seq_normal p o (F + 19) st st s100
      (.ite s100 ifCondExpr ifThenStmt (.skip s100)) (.skip s100)
      (.ex (.normal st)) hite19 hskip19
    simpa using h
  exact hseq

private theorem if_body_returned
    (p : Program) (o : ExternOracle) (db tb : Nat → UInt8)
    (F : Nat) (st : State) (k : Nat) (hk : k < 3)
    (hheap : st.heap = ifInitHeap db tb)
    (hneq : db k ≠ tb k)
    (selfVal : Val)
    (hd : Env.lookup st.env 1 = some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩)
    (hstart : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 0), .const⟩)
    (htext : Env.lookup st.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩)
    (he : Env.lookup st.env 4 = some ⟨4, .scalar (.int false 64 k), .const⟩)
    (hself : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (hfind : p.globals.find? (fun d => d.name == "reason_bad_literal") =
      some ifReasonGlobal)
    (hfail : o.call 1000 [selfVal, .scalar (.int true 32 3),
      .scalar (.int false 64 k)] st.heap =
      some (.ok (.err ifScanErrorTy 3, st.heap))) :
    runTask p o (F + 20) (.stmt st ifBodyStmt) =
      .ex (.returned (.err ifScanErrorTy 3) st) := by
  have hcond := if_cond_eval p o db tb F st k hk hheap hd hstart htext he
  have hdec : decide ((db k).toNat ≠ (tb k).toNat) = true := by
    have hne : (db k).toNat ≠ (tb k).toNat := by
      intro h
      apply hneq
      exact UInt8.toNat_inj.mp h
    exact decide_eq_true hne
  have hcondT : runTask p o (F + 18) (.expr st ifCondExpr) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [hdec] using hcond
  have hk64 : k < 2 ^ 64 := by omega
  have hst12 : runTask p o (F + 12) (.expr st ifStartExpr) =
      .ev (.ok (.scalar (.int false 64 0)) st) := by
    unfold ifStartExpr
    exact if_expr_local p o (F + 11) st s100 2 Ty.u64
      ⟨2, .scalar (.int false 64 0), .const⟩ hstart
  have he12 : runTask p o (F + 12) (.expr st ifEExpr) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
    unfold ifEExpr
    exact if_expr_local p o (F + 11) st s100 4 Ty.usize
      ⟨4, .scalar (.int false 64 k), .const⟩ he
  have hadd13 : runTask p o (F + 13) (.expr st ifStartPlusE) =
      .ev (.ok (.scalar (.int false 64 k)) st) := by
    unfold ifStartPlusE
    have hbin := runTask_expr_binop p o (F + 12) st s100 Ty.u64 .add
      ifStartExpr ifEExpr (.scalar (.int false 64 0))
      (.scalar (.int false 64 k)) (.scalar (.int false 64 k))
      hst12 he12 (by simpa using if_evalBin_add_u64 0 k (by omega))
    simpa using hbin
  have hself15 : runTask p o (F + 15) (.expr st ifSelfExpr) =
      .ev (.ok selfVal st) := by
    unfold ifSelfExpr
    exact if_expr_local p o (F + 14) st s100 0 (.ptr false ifParserTy)
      ⟨0, selfVal, .const⟩ hself
  have hreason14 : runTask p o (F + 14)
      (.expr st (.comptimeConst s100 Ty.cInt "reason_bad_literal")) =
      .ev (.ok (.scalar (.int true 32 3)) st) := by
    have h := comptimeConst_eval_global p o (F + 13) st s100 Ty.cInt
      "reason_bad_literal" ifReasonGlobal (.scalar (.int true 32 3))
      hfind rfl (by simp [ifReasonGlobal, Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt])
    exact h
  have hnil13 : runTask p o (F + 13) (.args st []) =
      .evArgs (.ok [] st) := if_args_nil p o (F + 12) st
  have hargsAdd14 : runTask p o (F + 14)
      (.args st [ifStartPlusE]) =
      .evArgs (.ok [.scalar (.int false 64 k)] st) := by
    have h := if_args_cons p o (F + 13) st ifStartPlusE [] 
      (.scalar (.int false 64 k)) st [] st hadd13 hnil13
    simpa using h
  have hargsRA15 : runTask p o (F + 15)
      (.args st
        [.comptimeConst s100 Ty.cInt "reason_bad_literal", ifStartPlusE]) =
      .evArgs (.ok [.scalar (.int true 32 3),
        .scalar (.int false 64 k)] st) := by
    have h := if_args_cons p o (F + 14) st
      (.comptimeConst s100 Ty.cInt "reason_bad_literal") [ifStartPlusE]
      (.scalar (.int true 32 3)) st [.scalar (.int false 64 k)] st
      hreason14 hargsAdd14
    simpa using h
  have hargsAll16 : runTask p o (F + 16)
      (.args st
        [ifSelfExpr,
         .comptimeConst s100 Ty.cInt "reason_bad_literal",
         ifStartPlusE]) =
      .evArgs (.ok [selfVal, .scalar (.int true 32 3),
        .scalar (.int false 64 k)] st) := by
    have h := if_args_cons p o (F + 15) st ifSelfExpr
      [.comptimeConst s100 Ty.cInt "reason_bad_literal", ifStartPlusE]
      selfVal st [.scalar (.int true 32 3), .scalar (.int false 64 k)] st
      hself15 hargsRA15
    simpa using h
  have hfail17 : runTask p o (F + 17) (.expr st ifFailCall) =
      .ev (.ok (.err ifScanErrorTy 3) st) := by
    unfold ifFailCall
    have h := if_expr_callExtern p o (F + 16) st st s100 1000 ifScanErrorTy
      _ _ (.err ifScanErrorTy 3) st.heap hargsAll16 hfail
    simpa [ifStartPlusE] using h
  have hret18 : runTask p o (F + 18) (.stmt st ifThenStmt) =
      .ex (.returned (.err ifScanErrorTy 3) st) := by
    unfold ifThenStmt
    exact if_stmt_ret p o (F + 17) st s100 _ (.err ifScanErrorTy 3) st hfail17
  have hite19 : runTask p o (F + 19)
      (.stmt st (.ite s100 ifCondExpr ifThenStmt (.skip s100))) =
      .ex (.returned (.err ifScanErrorTy 3) st) :=
    if_stmt_ite_true p o (F + 18) st st s100 ifCondExpr ifThenStmt
      (.skip s100) (.ex (.returned (.err ifScanErrorTy 3) st))
      hcondT hret18
  have hseq := if_stmt_seq_returned p o (F + 19) st s100
    (.ite s100 ifCondExpr ifThenStmt (.skip s100)) (.skip s100)
    (.err ifScanErrorTy 3) st hite19
  simpa [ifBodyStmt] using hseq

/-! ## Loop and function denotations -/

def ifSelfDesc : PtrDesc :=
  { alloc := 9, offset := 0, elem := .u8, isConst := false, many := false }

def ifSelfVal : Val := .singlePtr ifSelfDesc ifParserTy

private theorem if_loop3_normal
    (p : Program) (o : ExternOracle) (db tb : Nat → UInt8)
    (st0 : State) (hheap : st0.heap = ifInitHeap db tb)
    (hd : Env.lookup st0.env 1 = some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩)
    (hstart : Env.lookup st0.env 2 = some ⟨2, .scalar (.int false 64 0), .const⟩)
    (htext : Env.lookup st0.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩)
    (h0 : db 0 = tb 0) (h1 : db 1 = tb 1) (h2 : db 2 = tb 2) :
    runTask p o 97 (.stmt st0 ifLoopStmt) = .ex (.normal st0) := by
  let stK (k : Nat) : State :=
    { st0 with env :=
      ⟨4, .scalar (.int false 64 k), .const⟩ :: st0.env }
  have hlookE (k : Nat) :
      Env.lookup (stK k).env 4 = some ⟨4, .scalar (.int false 64 k), .const⟩ := by
    simp [stK, Env.lookup]
  have hlook0 (k : Nat) :
      Env.lookup (stK k).env 0 = Env.lookup st0.env 0 := by
    simp [stK, Env.lookup]
  have hlook1 (k : Nat) :
      Env.lookup (stK k).env 1 = some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩ := by
    simp [stK, Env.lookup, hd]
  have hlook2 (k : Nat) :
      Env.lookup (stK k).env 2 = some ⟨2, .scalar (.int false 64 0), .const⟩ := by
    simp [stK, Env.lookup, hstart]
  have hlook3 (k : Nat) :
      Env.lookup (stK k).env 3 =
        some ⟨3, .slice ifTextDesc Ty.u8, .const⟩ := by
    simp [stK, Env.lookup, htext]
  have hbody0 : runTask p o 95 (.stmt (stK 0) ifBodyStmt) =
      .ex (.normal (stK 0)) :=
    if_body_normal p o db tb 75 (stK 0) 0 (by decide) hheap h0
      (hlook1 0) (hlook2 0) (hlook3 0) (hlookE 0)
  have hbody1 : runTask p o 94 (.stmt (stK 1) ifBodyStmt) =
      .ex (.normal (stK 1)) :=
    if_body_normal p o db tb 74 (stK 1) 1 (by decide) hheap h1
      (hlook1 1) (hlook2 1) (hlook3 1) (hlookE 1)
  have hbody2 : runTask p o 93 (.stmt (stK 2) ifBodyStmt) =
      .ex (.normal (stK 2)) :=
    if_body_normal p o db tb 73 (stK 2) 2 (by decide) hheap h2
      (hlook1 2) (hlook2 2) (hlook3 2) (hlookE 2)
  have hdone : runTask p o 93 (.inlineFor st0 3 3 4 ifBodyStmt) =
      .ex (.normal st0) :=
    if_task_inlineFor_done p o 92 3 3 st0 4 ifBodyStmt (by omega)
  have hstep2 : runTask p o 94 (.inlineFor st0 2 3 4 ifBodyStmt) =
      .ex (.normal st0) := by
    have hrest : runTask p o 93
        (.inlineFor { (stK 2) with env := st0.env } 3 3 4 ifBodyStmt) =
        .ex (.normal st0) := by
      simpa [stK] using hdone
    have h := if_task_inlineFor_normal p o 93 2 3 st0 (stK 2) 4 ifBodyStmt
      (.ex (.normal st0)) (by omega)
      (by simpa [stK] using hbody2) (by simpa [stK] using hrest)
    simpa [stK] using h
  have hstep1 : runTask p o 95 (.inlineFor st0 1 3 4 ifBodyStmt) =
      .ex (.normal st0) := by
    have hrest : runTask p o 94
        (.inlineFor { (stK 1) with env := st0.env } 2 3 4 ifBodyStmt) =
        .ex (.normal st0) := by
      simpa [stK] using hstep2
    have h := if_task_inlineFor_normal p o 94 1 3 st0 (stK 1) 4 ifBodyStmt
      (.ex (.normal st0)) (by omega)
      (by simpa [stK] using hbody1) (by simpa [stK] using hrest)
    simpa [stK] using h
  have hstep0 : runTask p o 96 (.inlineFor st0 0 3 4 ifBodyStmt) =
      .ex (.normal st0) := by
    have hrest : runTask p o 95
        (.inlineFor { (stK 0) with env := st0.env } 1 3 4 ifBodyStmt) =
        .ex (.normal st0) := by
      simpa [stK] using hstep1
    have h := if_task_inlineFor_normal p o 95 0 3 st0 (stK 0) 4 ifBodyStmt
      (.ex (.normal st0)) (by omega)
      (by simpa [stK] using hbody0) (by simpa [stK] using hrest)
    simpa [stK] using h
  have hstmt := if_stmt_inlineFor_eval p o 96 st0 s100 3 4 ifBodyStmt
  have hstmt' : runTask p o 97 (.stmt st0 ifLoopStmt) =
      runTask p o 96 (.inlineFor st0 0 3 4 ifBodyStmt) := by
    simpa [ifLoopStmt] using hstmt
  rw [hstmt', hstep0]

private theorem if_call_match_denotation
    (db tb : Nat → UInt8) (h0 : db 0 = tb 0) (h1 : db 1 = tb 1)
    (h2 : db 2 = tb 2) :
    let st0 : State := { initialState with heap := ifInitHeap db tb }
    call ifProgram (ExternOracle.never) 100 0
      [ifSelfVal, .manyPtr ifDocDesc Ty.u8,
       .scalar (.int false 64 0), .slice ifTextDesc Ty.u8] st0 =
    .ok (.ok ifScanErrorTy (.scalar .unit)) st0 := by
  let p := ifProgram
  let o := ExternOracle.never
  let st0 : State := { initialState with heap := ifInitHeap db tb }
  let selfVal := ifSelfVal
  let dVal : Val := .manyPtr ifDocDesc Ty.u8
  let startVal : Val := .scalar (.int false 64 0)
  let textVal : Val := .slice ifTextDesc Ty.u8
  let args := [selfVal, dVal, startVal, textVal]
  let penv := Env.ofParams ifFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  have hlook2 : Env.lookup stEntry.env 2 =
      some ⟨2, .scalar (.int false 64 0), .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  have hlook3 : Env.lookup stEntry.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  have hloop : runTask p o 97 (.stmt stEntry ifLoopStmt) =
      .ex (.normal stEntry) :=
    if_loop3_normal p o db tb stEntry (by simp [stEntry, st0]) 
      hlook1 hlook2 hlook3 h0 h1 h2
  have hunit96 : runTask p o 96
      (.expr stEntry (.unitLit s100)) =
      .ev (.ok (.scalar .unit) stEntry) := by
    rw [runTask.eq_def]
  have hret97 : runTask p o 97
      (.stmt stEntry (.ret s100 (.unitLit s100))) =
      .ex (.returned (.scalar .unit) stEntry) :=
    if_stmt_ret p o 96 stEntry s100 _ (.scalar .unit) stEntry hunit96
  have hbody98 : runTask p o 98 (.stmt stEntry ifFunc.body) =
      .ex (.returned (.scalar .unit) stEntry) := by
    unfold ifFunc
    dsimp only
    have h := if_stmt_seq_normal p o 97 stEntry stEntry s100
      ifLoopStmt (.ret s100 (.unitLit s100))
      (.ex (.returned (.scalar .unit) stEntry)) hloop hret97
    simpa using h
  have hblock99 : runTask p o 99
      (.stmt stEntry (Stmt.block ifFunc.span ifFunc.body)) =
      .ex (.returned (.scalar .unit) stEntry) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } ifFunc.body) =
        .ex (.returned (.scalar .unit) stEntry) := by
      simpa [stEntry] using hbody98
    have hdef : stEntry.defers = [] := rfl
    simpa [stEntry] using if_stmt_block_returned p o 97 stEntry
      ifFunc.span ifFunc.body (.scalar .unit) stEntry hb hdef
  have hfunc : p.func? 0 = some ifFunc := by
    simp [p, ifProgram, Program.func?, ifFunc]
  have hlen : args.length = ifFunc.params.length := rfl
  have hnotret : (.scalar .unit : Val).hasTy (.errorUnion [0, 1, 2, 3] .unit) = false := by
    simp [Val.hasTy, Val.ty?]
    decide
  have hvok : (.scalar .unit : Val).hasTy Ty.unit = true := by
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  have hrun := if_call_returned_errorUnion_ok p o 99 0 args st0 ifFunc
    [0, 1, 2, 3] Ty.unit (.scalar .unit) stEntry hfunc hlen rfl hvok hnotret
    (by simpa [stEntry, ifFunc, penv, args, selfVal, dVal, startVal, textVal]
      using hblock99)
  have hrun' : runTask p o 100 (.call 0 args st0) =
      .run (.ok (.ok ifScanErrorTy (.scalar .unit)) st0) := by
    simpa [stEntry, st0, initialState, ifFunc] using hrun
  have hcall : call p o 100 0 args st0 =
      .ok (.ok ifScanErrorTy (.scalar .unit)) st0 := by
    simp only [call]; rw [hrun']; simp [TaskRes.asRun]
  simpa [p, o, st0, args, selfVal, dVal, startVal, textVal] using hcall

private theorem if_call_mismatch_denotation
    (db tb : Nat → UInt8) (h0 : db 0 ≠ tb 0) :
    let st0 : State := { initialState with heap := ifInitHeap db tb }
  let failOracle : ExternOracle := ⟨fun callFid _args _heap =>
    if callFid = 1000 then
      some (Except.ok ((Val.err ifScanErrorTy 3), ifInitHeap db tb))
    else none⟩
  call ifProgram failOracle 100 0
      [ifSelfVal, .manyPtr ifDocDesc Ty.u8,
       .scalar (.int false 64 0), .slice ifTextDesc Ty.u8] st0 =
    .ok (.err ifScanErrorTy 3) st0 := by
  let p := ifProgram
  let st0 : State := { initialState with heap := ifInitHeap db tb }
  let o : ExternOracle := ⟨fun callFid _args _heap =>
    if callFid = 1000 then
      some (Except.ok ((Val.err ifScanErrorTy 3), ifInitHeap db tb))
    else none⟩
  let selfVal := ifSelfVal
  let dVal : Val := .manyPtr ifDocDesc Ty.u8
  let startVal : Val := .scalar (.int false 64 0)
  let textVal : Val := .slice ifTextDesc Ty.u8
  let args := [selfVal, dVal, startVal, textVal]
  let penv := Env.ofParams ifFunc.params args
  let stEntry : State := { st0 with env := penv, defers := [] }
  have hlook0 : Env.lookup stEntry.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  have hlook1 : Env.lookup stEntry.env 1 =
      some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  have hlook2 : Env.lookup stEntry.env 2 =
      some ⟨2, .scalar (.int false 64 0), .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  have hlook3 : Env.lookup stEntry.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩ := by
    simp [stEntry, penv, args, ifFunc, Env.ofParams, Env.lookup,
      selfVal, dVal, startVal, textVal]
  let stK0 : State :=
    { stEntry with env := ⟨4, .scalar (.int false 64 0), .const⟩ :: stEntry.env }
  have hlookE4 : Env.lookup stK0.env 4 =
      some ⟨4, .scalar (.int false 64 0), .const⟩ := by
    simp [stK0, Env.lookup]
  have hlook0K : Env.lookup stK0.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [stK0, Env.lookup, hlook0]
  have hlook1K : Env.lookup stK0.env 1 =
      some ⟨1, .manyPtr ifDocDesc Ty.u8, .const⟩ := by
    simp [stK0, Env.lookup, hlook1]
  have hlook2K : Env.lookup stK0.env 2 =
      some ⟨2, .scalar (.int false 64 0), .const⟩ := by
    simp [stK0, Env.lookup, hlook2]
  have hlook3K : Env.lookup stK0.env 3 =
      some ⟨3, .slice ifTextDesc Ty.u8, .const⟩ := by
    simp [stK0, Env.lookup, hlook3]
  have hfail : o.call 1000 [selfVal, .scalar (.int true 32 3),
      .scalar (.int false 64 0)] stK0.heap =
      some (Except.ok ((Val.err ifScanErrorTy 3), stK0.heap)) := by
    simp [o, stK0, stEntry, st0]
  have hfindP : p.globals.find? (fun d => d.name == "reason_bad_literal") =
      some ifReasonGlobal := by
    simp [p, ifProgram, ifReasonGlobal, ifLnGlobal]
  have hbody0 : runTask p o 95 (.stmt stK0 ifBodyStmt) =
      .ex (.returned (.err ifScanErrorTy 3) stK0) :=
    if_body_returned p o db tb 75 stK0 0 (by decide)
      (by simp [stK0, stEntry, st0])
      h0 selfVal hlook1K hlook2K hlook3K hlookE4
      (by simpa [stK0, stEntry] using hlook0K)
      hfindP
      (by simpa [stK0, stEntry, st0] using hfail)
  have hret0 : runTask p o 96 (.inlineFor stEntry 0 3 4 ifBodyStmt) =
      .ex (.returned (.err ifScanErrorTy 3) stK0) :=
    if_task_inlineFor_returned p o 95 0 3 stEntry stK0 4 ifBodyStmt
      (.err ifScanErrorTy 3) (by omega)
      (by simpa [stK0] using hbody0)
  have hstmtloop : runTask p o 97 (.stmt stEntry ifLoopStmt) =
      .ex (.returned (.err ifScanErrorTy 3) stK0) := by
    have h := if_stmt_inlineFor_eval p o 96 stEntry s100 3 4 ifBodyStmt
    simpa [ifLoopStmt, hret0] using h
  have hbody98 : runTask p o 98 (.stmt stEntry ifFunc.body) =
      .ex (.returned (.err ifScanErrorTy 3) stK0) := by
    unfold ifFunc
    dsimp only
    have h := if_stmt_seq_returned p o 97 stEntry s100
      ifLoopStmt (.ret s100 (.unitLit s100)) (.err ifScanErrorTy 3) stK0
      hstmtloop
    simpa using h
  have hblock99 : runTask p o 99
      (.stmt stEntry (Stmt.block ifFunc.span ifFunc.body)) =
      .ex (.returned (.err ifScanErrorTy 3) stK0) := by
    have hb : runTask p o 98
        (.stmt { stEntry with defers := [] } ifFunc.body) =
        .ex (.returned (.err ifScanErrorTy 3) stK0) := by
      simpa [stEntry] using hbody98
    have hdef : stK0.defers = [] := rfl
    simpa [stEntry] using if_stmt_block_returned p o 97 stEntry
      ifFunc.span ifFunc.body (.err ifScanErrorTy 3) stK0 hb hdef
  have hfunc : p.func? 0 = some ifFunc := by
    simp [p, ifProgram, Program.func?, ifFunc]
  have hlen : args.length = ifFunc.params.length := rfl
  have hty : (.err ifScanErrorTy 3 : Val).hasTy ifFunc.ret = true := by
    simp [ifFunc, ifScanErrorTy, Val.hasTy, Val.ty?, ty_beq_self]
  have hrun := if_call_returned p o 99 0 args st0 ifFunc
    (.err ifScanErrorTy 3) stK0 hfunc hlen
    (by
      have hbneeded := hblock99
      simpa [stEntry, ifFunc, penv, args, selfVal, dVal, startVal, textVal]
        using hbneeded)
    hty
  have hrun' : runTask p o 100 (.call 0 args st0) =
      .run (.ok (.err ifScanErrorTy 3) st0) := by
    simpa [stK0, stEntry, st0, initialState, ifFunc] using hrun
  have hcall : call p o 100 0 args st0 =
      .ok (.err ifScanErrorTy 3) st0 := by
    simp only [call]; rw [hrun']; simp [TaskRes.asRun]
  simpa [p, o, st0, args, selfVal, dVal, startVal, textVal] using hcall

def ifMatchDb : Nat → UInt8
  | 0 => 0x61
  | 1 => 0x62
  | _ => 0x63

def ifMatchTb : Nat → UInt8 := ifMatchDb

def ifMismatchDb : Nat → UInt8
  | 0 => 0x78
  | 1 => 0x62
  | _ => 0x63

theorem witness_inlineFor_match :
    let st0 : State := { initialState with heap := ifInitHeap ifMatchDb ifMatchTb }
    call ifProgram ExternOracle.never 100 0
      [ifSelfVal, .manyPtr ifDocDesc Ty.u8,
       .scalar (.int false 64 0), .slice ifTextDesc Ty.u8] st0 =
    .ok (.ok ifScanErrorTy (.scalar .unit)) st0 :=
  if_call_match_denotation ifMatchDb ifMatchTb rfl rfl rfl

theorem witness_inlineFor_mismatch :
    let st0 : State := { initialState with heap := ifInitHeap ifMismatchDb ifMatchTb }
    let failOracle : ExternOracle := ⟨fun callFid _args _heap =>
      if callFid = 1000 then
        some (Except.ok ((Val.err ifScanErrorTy 3),
          ifInitHeap ifMismatchDb ifMatchTb))
      else none⟩
    call ifProgram failOracle 100 0
      [ifSelfVal, .manyPtr ifDocDesc Ty.u8,
       .scalar (.int false 64 0), .slice ifTextDesc Ty.u8] st0 =
    .ok (.err ifScanErrorTy 3) st0 :=
  if_call_mismatch_denotation ifMismatchDb ifMatchTb (by decide)

#print axioms inlineForPins_count
#print axioms inlineForPins_digests
#print axioms inlineFor_program_wf
#print axioms if_call_match_denotation
#print axioms if_call_mismatch_denotation
#print axioms witness_inlineFor_match
#print axioms witness_inlineFor_mismatch

end Zjson.Theory.ZigSubset.SourceClosure
