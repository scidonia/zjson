/-
Source closure of the shipped decimal-digit copy loop
(`python/src/zigolean_dumps.zig:289-293`): the loop over `sci[i..e_pos]`
skips `.`, writes remaining bytes through the writable `digits` slice, and
counts the written digits in `nd`. The pinned source slice is embedded in a
synthetic harness that supplies the slice parameters, the mutable `nd` local,
and a return of `nd`; the build-time guard checks the source encoder produces
the recorded Z0 program.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Semantics.Model.StoreFacts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model
open Zjson.Core (SliceDesc)

private abbrev sfSp : Span := ⟨0, 100⟩

/-! ## Exact source pin -/

def sliceForSourceText : String :=
  "    for (sci[i..e_pos]) |ch| {\n" ++
  "        if (ch == '.') continue;\n" ++
  "        digits[nd] = ch;\n" ++
  "        nd += 1;\n" ++
  "    }\n"

def sliceForSha256 : String :=
  "07a8e81f41569585fe5be3fb43579264228a12ca3dce7a4cad9bf5fd92b530c5"

def sliceForPins : List SourcePin :=
  [⟨"SliceFor sci[i..e_pos]", "python/src/zigolean_dumps.zig", 289, 293,
     sliceForSourceText, sliceForSha256⟩]

private def sliceForDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem sliceForPins_count : sliceForPins.length = 1 := by
  decide

theorem sliceForPins_digests :
    sliceForPins.all (fun p => sliceForDigestShape p.sha256) = true := by
  decide

/-! ## Harness and recorded Z0 program -/

private def sfSpans : EncSpans :=
  { fnSpan := sfSp, paramSpan := sfSp, exprSpan := sfSp,
    topExprSpan := sfSp, stmtSpan := sfSp, blockSpan := sfSp }

private def sliceForCtx : EncCtx := { spans := sfSpans }

private def sliceForHarnessText : String :=
  "fn __fragment(sci: []const u8, i: usize, e_pos: usize, digits: []u8, nd_in: usize) usize {\n" ++
  "    var nd: usize = nd_in;\n" ++
  sliceForSourceText ++
  "    return nd;\n" ++
  "}\n"

def sliceForLoopStmt : Stmt :=
  .sliceFor sfSp
    (.subslice sfSp (.slice true Ty.u8)
      (.local sfSp 0 (.slice true Ty.u8))
      (.local sfSp 1 Ty.usize)
      (.local sfSp 2 Ty.usize))
    6
    (.seq sfSp
      (.ite sfSp
        (.binop sfSp .bool .eq
          (.local sfSp 6 Ty.u8)
          (.intLit sfSp Ty.u8 46))
        (.cont sfSp)
        (.skip sfSp))
      (.seq sfSp
        (.store sfSp
          (.local sfSp 3 (.slice false Ty.u8))
          (.local sfSp 5 Ty.usize)
          (.local sfSp 6 Ty.u8))
        (.seq sfSp
          (.assign sfSp 5
            (.binop sfSp Ty.usize .add
              (.local sfSp 5 Ty.usize)
              (.intLit sfSp Ty.usize 1)))
          (.skip sfSp))))

def sliceForFunc : Func :=
  { span := sfSp
    id := 0
    params :=
      [⟨sfSp, 0, .slice true Ty.u8⟩,
       ⟨sfSp, 1, Ty.usize⟩,
       ⟨sfSp, 2, Ty.usize⟩,
       ⟨sfSp, 3, .slice false Ty.u8⟩,
       ⟨sfSp, 4, Ty.usize⟩]
    ret := Ty.usize
    body :=
      .decl sfSp .var 5 Ty.usize (.local sfSp 4 Ty.usize)
        (.seq sfSp sliceForLoopStmt
          (.ret sfSp (.local sfSp 5 Ty.usize))) }

def sliceForProgram : Program :=
  { funcs := [sliceForFunc], externs := [], asserts := [],
    entry := 0, layout := [], globals := [], tables := [] }

def sliceForNonSliceFunc : Func :=
  { sliceForFunc with
    body :=
      .decl sfSp .var 5 Ty.usize (.local sfSp 4 Ty.usize)
        (.seq sfSp
          (match sliceForLoopStmt with
           | .sliceFor s _ x body =>
               .sliceFor s (.local sfSp 1 Ty.usize) x body
           | other => other)
          (.ret sfSp (.local sfSp 5 Ty.usize))) }

def sliceForNonSliceProgram : Program :=
  { sliceForProgram with funcs := [sliceForNonSliceFunc] }

#guard (match encodeSourceExt? sliceForCtx sliceForHarnessText with
  | some p =>
      p.funcs == sliceForProgram.funcs &&
        p.externs.isEmpty && p.asserts.isEmpty &&
        p.entry == sliceForProgram.entry &&
        p.layout == sliceForProgram.layout &&
        p.globals == sliceForProgram.globals &&
        p.tables == sliceForProgram.tables
  | none => false)

/-! ## Independent byte model -/

def sliceBytesAux (d : SliceDesc) (h : Heap) (idx : Nat) :
    Nat → Except MemFault (List UInt8)
  | 0 => .ok []
  | n + 1 =>
      match Slice.read? d h idx with
      | .error f => .error f
      | .ok b =>
          match sliceBytesAux d h (idx + 1) n with
          | .error f => .error f
          | .ok bs => .ok (b :: bs)

def sliceRangeBytes? (d : SliceDesc) (h : Heap) (lo hi : Nat) :
    Except MemFault (List UInt8) :=
  match Slice.subslice? d lo hi with
  | .error f => .error f
  | .ok d' => sliceBytesAux d' h 0 d'.length

def countNonDot (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => if b = UInt8.ofNat 0x2E then acc else acc + 1) 0

def sliceForBytesModel (dig : SliceDesc) :
    Heap → Nat → List UInt8 → Except SemFault (Heap × Nat)
  | h, nd, [] => .ok (h, nd)
  | h, nd, ch :: rest =>
      if ch = UInt8.ofNat 0x2E then
        sliceForBytesModel dig h nd rest
      else
        match SliceOps.writeElem? dig Ty.u8 h nd
            (.scalar (.int false 8 ch.toNat)) with
        | .ok h' => sliceForBytesModel dig h' (nd + 1) rest
        | .error f => .error (liftAccess f)

def sliceForFuelOverhead : Nat := 128

/-! ## Proof helpers -/

private def sfIter : Expr :=
  .subslice sfSp (.slice true Ty.u8)
    (.local sfSp 0 (.slice true Ty.u8))
    (.local sfSp 1 Ty.usize)
    (.local sfSp 2 Ty.usize)

private def sfCond : Expr :=
  .binop sfSp .bool .eq
    (.local sfSp 6 Ty.u8)
    (.intLit sfSp Ty.u8 46)

private def sfIteStmt : Stmt :=
  .ite sfSp sfCond (.cont sfSp) (.skip sfSp)

private def sfAddE : Expr :=
  .binop sfSp Ty.usize .add
    (.local sfSp 5 Ty.usize)
    (.intLit sfSp Ty.usize 1)

private def sfStoreStmt : Stmt :=
  .store sfSp
    (.local sfSp 3 (.slice false Ty.u8))
    (.local sfSp 5 Ty.usize)
    (.local sfSp 6 Ty.u8)

private def sfIncStmt : Stmt :=
  .assign sfSp 5 sfAddE

private def sfSkipStmt : Stmt := .skip sfSp

private def sfTailStmt : Stmt :=
  .seq sfSp sfIncStmt sfSkipStmt

private def sfStoreAssignStmt : Stmt :=
  .seq sfSp sfStoreStmt sfTailStmt

private def sfBody : Stmt := .seq sfSp sfIteStmt sfStoreAssignStmt

private def sfLoopState (st0 : State) (h : Heap) (nd : Nat) : State :=
  { st0 with env := ⟨5, .scalar (.int false 64 nd), .var⟩ :: st0.env, heap := h }

private theorem sf_runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem sf_runTask_stmt_cont (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.cont s)) = .ex (.continued st) := by
  rw [runTask.eq_def]

private theorem sf_runTask_stmt_brk (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.brk s)) = .ex (.broke st) := by
  rw [runTask.eq_def]

private theorem sf_runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem sf_runTask_stmt_seq_continued (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.continued st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.continued st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem sf_runTask_stmt_seq_faulted (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt) (f : SemFault)
    (ha : runTask p o fuel (.stmt st a) = .ex (.faulted f)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem sf_runTask_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem sf_runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem sf_runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem sf_runTask_stmt_assign (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

private theorem sf_runTask_stmt_store_slice (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (base idx rhs : Expr)
    (d : SliceDesc) (elem : Ty) (st1 st2 st3 : State)
    (vv : Val) (i : Nat) (h' : Heap)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.slice d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) =
      .ev (.ok (.scalar (.int false 64 i)) st2))
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok vv st3))
    (hwrite : SliceOps.writeElem? d elem st3.heap i vv = .ok h') :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.normal { st3 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hrhs,
    Val.asNat?, hwrite]

private theorem sf_runTask_stmt_store_slice_fault
    (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (base idx rhs : Expr)
    (d : SliceDesc) (elem : Ty) (st1 st2 st3 : State)
    (vv : Val) (i : Nat) (f : AccessFault)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.slice d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) =
      .ev (.ok (.scalar (.int false 64 i)) st2))
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok vv st3))
    (hwrite : SliceOps.writeElem? d elem st3.heap i vv = .error f) :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.faulted (liftAccess f)) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hrhs,
    Val.asNat?, hwrite]

private theorem sf_runTask_expr_errLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (t : Ty) (name : Nat) :
    runTask p o (fuel + 1) (.expr st (.errLit s t name)) =
      .ev (.ok (.err t name) st) := by
  rw [runTask.eq_def]

private theorem sf_runTask_stmt_tryStmt_err (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (e : Expr) (x : LocalId)
    (body : Stmt) (t : Ty) (name : Nat) (st1 : State)
    (he : runTask p o fuel (.expr st e) = .ev (.ok (.err t name) st1)) :
    runTask p o (fuel + 1) (.stmt st (.tryStmt s e x body)) =
      .ex (.errored name st1) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, he]

private theorem sf_runTask_expr_subslice_slice
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st stb stl sth : State) (s : Span) (resTy : Ty)
    (base lo hi : Expr) (d : SliceDesc) (elem' : Ty)
    (vl vh : Val) (l hNat : Nat) (d' : SliceDesc)
    (hb : runTask p o fuel (.expr st base) =
      .ev (.ok (.slice d elem') stb))
    (hl : runTask p o fuel (.expr stb lo) = .ev (.ok vl stl))
    (hh : runTask p o fuel (.expr stl hi) = .ev (.ok vh sth))
    (hvl : vl.asNat? = some l)
    (hvh : vh.asNat? = some hNat)
    (hsz : elem'.byteSize? = some 1)
    (hsub : Slice.subslice? d l hNat = .ok d') :
    runTask p o (fuel + 1) (.expr st (.subslice s resTy base lo hi)) =
      .ev (.ok (.slice d' elem') sth) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, hl, hh, hvl, hvh, hsz, hsub]

private theorem sf_runTask_expr_subslice_slice_fault
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st stb stl sth : State) (s : Span) (resTy : Ty)
    (base lo hi : Expr) (d : SliceDesc) (elem' : Ty)
    (vl vh : Val) (l hNat : Nat) (f : MemFault)
    (hb : runTask p o fuel (.expr st base) =
      .ev (.ok (.slice d elem') stb))
    (hl : runTask p o fuel (.expr stb lo) = .ev (.ok vl stl))
    (hh : runTask p o fuel (.expr stl hi) = .ev (.ok vh sth))
    (hvl : vl.asNat? = some l)
    (hvh : vh.asNat? = some hNat)
    (hsz : elem'.byteSize? = some 1)
    (hsub : Slice.subslice? d l hNat = .error f) :
    runTask p o (fuel + 1) (.expr st (.subslice s resTy base lo hi)) =
      .ev (.fault (.mem f)) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, hl, hh, hvl, hvh, hsz, hsub]

private theorem sf_ofIntAt_u8 (n : Nat) (hn : n < 2 ^ 8) :
    Val.ofIntAt? Ty.u8 n = some (.scalar (.int false 8 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hn]

private theorem sf_ofIntAt_u8_46 :
    Val.ofIntAt? Ty.u8 46 = some (.scalar (.int false 8 46)) :=
  sf_ofIntAt_u8 46 (by decide)

private theorem sf_ofIntAt_usize (n : Nat) (hn : n < 2 ^ 64) :
    Val.ofIntAt? Ty.usize n = some (.scalar (.int false 64 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hn]

private theorem sf_val_eq_u8_46 (b : UInt8) :
    Val.eq (.scalar (.int false 8 b.toNat))
      (.scalar (.int false 8 46)) =
      decide (b = UInt8.ofNat 0x2E) := by
  have hof : (UInt8.ofNat 0x2E).toNat = 46 := by decide
  by_cases hb : b = UInt8.ofNat 0x2E
  · have heq : (.scalar (.int false 8 b.toNat) : Val) =
        .scalar (.int false 8 46) := by
      rw [hb, hof]
    have hval : Val.eq (.scalar (.int false 8 b.toNat))
        (.scalar (.int false 8 46)) = true := (Val.eq_iff _ _).2 heq
    rw [hval]
    exact (decide_eq_true hb).symm
  · have hne : (.scalar (.int false 8 b.toNat) : Val) ≠
        .scalar (.int false 8 46) := by
      intro heq
      injection heq with hs
      injection hs with _ _ hn
      apply hb
      have hn' : b.toNat = (UInt8.ofNat 0x2E).toNat := by
        rw [hof]
        exact hn
      exact UInt8.toNat_inj.mp hn'
    have hval : Val.eq (.scalar (.int false 8 b.toNat))
        (.scalar (.int false 8 46)) = false := by
      cases h : Val.eq (.scalar (.int false 8 b.toNat))
          (.scalar (.int false 8 46)) with
      | false => rfl
      | true => exact absurd ((Val.eq_iff _ _).1 h) hne
    rw [hval]
    exact (decide_eq_false hb).symm

private theorem sf_evalBin_eq_u8 (b : UInt8) :
    evalBin .eq (.scalar (.int false 8 b.toNat))
      (.scalar (.int false 8 46)) =
      .ok (.scalar (.bool (decide (b = UInt8.ofNat 0x2E)))) := by
  have h : (Val.scalar (.int false 8 b.toNat) ==
      Val.scalar (.int false 8 46)) =
      decide (b = UInt8.ofNat 0x2E) := sf_val_eq_u8_46 b
  simp [evalBin, h]

private theorem sf_evalBin_add_usize (m : Nat) (hm : m + 1 < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 m))
      (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 64 (m + 1))) := by
  have hty : Val.ty? (.scalar (.int false 64 m)) = some (.int false 64) := rfl
  have hty2 : Val.ty? (.scalar (.int false 64 1)) = some (.int false 64) := rfl
  have has1 : Val.asNat? (.scalar (.int false 64 m)) = some m := rfl
  have has2 : Val.asNat? (.scalar (.int false 64 1)) = some 1 := rfl
  have hof : Val.ofIntAt? (.int false 64) (m + 1) =
      some (.scalar (.int false 64 (m + 1))) := by
    simpa [Ty.usize] using sf_ofIntAt_usize (m + 1) hm
  simp [evalBin, hty, hty2, has1, has2, hm, hof]

/-! ### Slice byte and frame helpers -/

private theorem sf_readNat?_one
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

private theorem sf_slice_readElem_u8_of_read
    (d : SliceDesc) (h : Heap) (k : Nat) (b : UInt8)
    (hread : Slice.read? d h k = .ok b) :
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
  have hnat := sf_readNat?_one d h k b hbyte hk1
  have hlt8 : b.toNat < 2 ^ 8 := by
    have h0 := b.toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h0
  have hof : Val.ofIntAt? Ty.u8 b.toNat =
      some (.scalar (.int false 8 b.toNat)) := sf_ofIntAt_u8 b.toNat hlt8
  simp [SliceOps.readElem?, hnotptr, hsz, hk1, hnat, hof]

private theorem sf_slice_read_eq_of_lookup_eq
    (d : SliceDesc) (h h' : Heap)
    (hl : h.lookup d.alloc = h'.lookup d.alloc) (k : Nat) :
    Slice.read? d h k = Slice.read? d h' k := by
  unfold Slice.read? Slice.readFault? Slice.boundsFault?
  rw [hl]

private theorem sf_writeNat?_one_eq
    (s : Slice) (h h' : Heap) (base n : Nat)
    (hw : SliceOps.writeNat? s h base n 1 = .ok h') :
    h' = h.setByte s.alloc (s.offset + base) (UInt8.ofNat n) := by
  have hshift : Nat.shiftRight n (8 * 0) = n := rfl
  unfold SliceOps.writeNat? at hw
  by_cases hb : base + 1 ≤ s.length
  · rw [if_pos hb] at hw
    rw [SliceOps.writeNatAux.eq_def] at hw
    simp only [Nat.zero_lt_one, if_true, Nat.add_zero, Nat.zero_add] at hw
    cases hsw : Slice.write? s h base (UInt8.ofNat (Nat.shiftRight n (8 * 0))) with
    | error f =>
        rw [hsw] at hw
        cases hw
    | ok h1 =>
        rw [hsw] at hw
        simp only at hw
        rw [SliceOps.writeNatAux.eq_def] at hw
        simp only [Nat.lt_irrefl, if_false] at hw
        cases hw
        unfold Slice.write? at hsw
        cases hwf : Slice.writeFault? s h base with
        | some f =>
            rw [hwf] at hsw
            cases hsw
        | none =>
            rw [hwf] at hsw
            cases hsw
            simp [hshift]
  · rw [if_neg hb] at hw
    cases hw

private theorem sf_writeNatAux_one_success
    (s : Slice) (h h' : Heap) (base n : Nat)
    (hwrite : Slice.write? s h base (UInt8.ofNat n) = .ok h') :
    SliceOps.writeNatAux s h base n 1 0 = .ok h' := by
  have hshift : Nat.shiftRight n (8 * 0) = n := rfl
  rw [SliceOps.writeNatAux.eq_def]
  simp only [Nat.zero_lt_one, if_true, Nat.add_zero, Nat.zero_add, hshift]
  rw [hwrite]
  simp only
  rw [SliceOps.writeNatAux.eq_def]
  simp

private theorem sf_writeElem_u8_lookup_ne
    (digDesc : SliceDesc) (h : Heap) (nd : Nat) (n : Nat) (h' : Heap)
    (id : Nat) (hid : id ≠ digDesc.alloc)
    (hw : SliceOps.writeElem? digDesc Ty.u8 h nd
        (.scalar (.int false 8 n)) = .ok h') :
    h'.lookup id = h.lookup id := by
  have hnotptr : ptrFieldOK Ty.u8 = false := by decide
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  have hmax : Ty.u8.maxValue? = some 255 := by decide
  have hasN : Val.asNat? (.scalar (.int false 8 n)) = some n := rfl
  unfold SliceOps.writeElem? at hw
  rw [hnotptr, hsz, hasN, hmax] at hw
  simp only [Bool.false_eq_true, if_false] at hw
  by_cases hwrit : Slice.writable digDesc = true
  · rw [if_pos hwrit] at hw
    by_cases hcond : (decide (n ≤ 255) &&
        decide (nd * 1 + 1 ≤ digDesc.length)) = true
    · rw [if_pos hcond] at hw
      have hv := sf_writeNat?_one_eq digDesc h h' (nd * 1) n hw
      rw [hv]
      exact Heap.setByte_lookup_of_alloc_ne h hid
        (digDesc.offset + nd * 1) (UInt8.ofNat n)
    · rw [if_neg hcond] at hw
      by_cases hgt : n > 255
      · rw [if_pos hgt] at hw
        cases hw
      · rw [if_neg hgt] at hw
        cases hw
  · rw [if_neg hwrit] at hw
    cases hw

private theorem sf_writeElem_u8_success
    (s : SliceDesc) (a : Alloc) (h : Heap)
    (hl : h.lookup s.alloc = some a)
    (hwrit : s.mode = .writable)
    (hbound : s.offset + s.length ≤ a.extent)
    (i : Nat) (hi : i < s.length)
    (n : Nat) (hn : n < 2 ^ 8) :
    SliceOps.writeElem? s Ty.u8 h i (.scalar (.int false 8 n)) =
      .ok (h.setByte s.alloc (s.offset + i) (UInt8.ofNat n)) := by
  have hnotptr : ptrFieldOK Ty.u8 = false := by decide
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  have hmax : Ty.u8.maxValue? = some 255 := by decide
  have hasN : Val.asNat? (.scalar (.int false 8 n)) = some n := rfl
  have hle255 : n ≤ 255 := by omega
  have hi1 : i + 1 ≤ s.length := Nat.succ_le_of_lt hi
  have hcondBool : (decide (n ≤ 255) &&
      decide (i * 1 + 1 ≤ s.length)) = true := by
    simp [hle255, hi1]
  have hwritable : Slice.writable s = true := by
    simp [Slice.writable, hwrit]
  have hwrite : Slice.write? s h (i * 1) (UInt8.ofNat n) =
      .ok (h.setByte s.alloc (s.offset + i) (UInt8.ofNat n)) := by
    unfold Slice.write?
    have hwf : Slice.writeFault? s h i = none := by
      unfold Slice.writeFault? Slice.boundsFault?
      rw [hl]
      simp [Slice.stop, hbound, hwritable, hi]
    simp [hwf]
  have hnat : SliceOps.writeNat? s h (i * 1) n 1 =
      .ok (h.setByte s.alloc (s.offset + i) (UInt8.ofNat n)) := by
    unfold SliceOps.writeNat?
    rw [if_pos (by simpa [Nat.mul_one] using hi1 : i * 1 + 1 ≤ s.length)]
    exact sf_writeNatAux_one_success s h
      (h.setByte s.alloc (s.offset + i) (UInt8.ofNat n)) (i * 1) n hwrite
  unfold SliceOps.writeElem?
  rw [hnotptr, hsz, hasN, hmax]
  simp only [Bool.false_eq_true, if_false]
  rw [if_pos hwritable, if_pos hcondBool]
  exact hnat

private theorem sf_foldl_dot_shift (bs : List UInt8) (a acc : Nat) :
    bs.foldl (fun acc b =>
        if b = UInt8.ofNat 0x2E then acc else acc + 1) (a + acc) =
      a + bs.foldl (fun acc b =>
        if b = UInt8.ofNat 0x2E then acc else acc + 1) acc := by
  induction bs generalizing acc with
  | nil => simp
  | cons ch rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      by_cases hd : ch = UInt8.ofNat 0x2E
      · have hL : (if ch = UInt8.ofNat 0x2E then (a + acc)
            else (a + acc) + 1) = a + acc := if_pos hd
        have hR : (if ch = UInt8.ofNat 0x2E then acc
            else acc + 1) = acc := if_pos hd
        rw [hL, hR]
        exact ih acc
      · have hL : (if ch = UInt8.ofNat 0x2E then (a + acc)
            else (a + acc) + 1) = (a + acc) + 1 := if_neg hd
        have hR : (if ch = UInt8.ofNat 0x2E then acc
            else acc + 1) = acc + 1 := if_neg hd
        rw [hL, hR]
        rw [show a + acc + 1 = a + (acc + 1) by omega]
        exact ih (acc + 1)

private theorem sf_foldl_count (bs : List UInt8) (acc : Nat) :
    bs.foldl (fun acc b =>
      if b = UInt8.ofNat 0x2E then acc else acc + 1) acc =
      acc + countNonDot bs := by
  have h := sf_foldl_dot_shift bs acc 0
  simpa [countNonDot, Nat.add_zero] using h

private theorem sf_countNonDot_cons_dot (rest : List UInt8) :
    countNonDot (UInt8.ofNat 0x2E :: rest) = countNonDot rest := by
  have hif : (if UInt8.ofNat 0x2E = UInt8.ofNat 0x2E then (0:Nat) else 0 + 1) = 0 := by
    rw [if_pos rfl]
  unfold countNonDot
  rw [List.foldl_cons, hif]

private theorem sf_countNonDot_cons_ne (ch : UInt8)
    (hch : ch ≠ UInt8.ofNat 0x2E) (rest : List UInt8) :
    countNonDot (ch :: rest) = 1 + countNonDot rest := by
  have hif : (if ch = UInt8.ofNat 0x2E then (0:Nat) else 0 + 1) = 1 := by
    rw [if_neg hch]
  have h := sf_foldl_count rest 1
  unfold countNonDot
  rw [List.foldl_cons, hif]
  exact h

private theorem sf_model_nd (digDesc : SliceDesc) :
    ∀ (h : Heap) (nd : Nat) (payload : List UInt8) (h' : Heap) (nd' : Nat),
      sliceForBytesModel digDesc h nd payload = .ok (h', nd') →
      nd' = nd + countNonDot payload := by
  intro h nd payload h' nd' hm
  induction payload generalizing h nd h' nd' with
  | nil =>
      simp [sliceForBytesModel] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [countNonDot]
  | cons ch rest ih =>
      have hsliceEq : sliceForBytesModel digDesc h nd (ch :: rest) =
          (if ch = UInt8.ofNat 0x2E then sliceForBytesModel digDesc h nd rest
           else match SliceOps.writeElem? digDesc Ty.u8 h nd
                  (.scalar (.int false 8 ch.toNat)) with
             | .ok h1 => sliceForBytesModel digDesc h1 (nd + 1) rest
             | .error f => .error (liftAccess f)) := rfl
      by_cases hdot : ch = UInt8.ofNat 0x2E
      · have hm' : sliceForBytesModel digDesc h nd rest = .ok (h', nd') := by
          have h0 := hm
          rw [hsliceEq, if_pos hdot] at h0
          exact h0
        have hrec := ih h nd h' nd' hm'
        have hc := sf_countNonDot_cons_dot rest
        rw [← hdot] at hc
        rw [hrec, hc]
      · have hm1 : sliceForBytesModel digDesc h nd (ch :: rest) =
            match SliceOps.writeElem? digDesc Ty.u8 h nd
                (.scalar (.int false 8 ch.toNat)) with
            | .ok h1 => sliceForBytesModel digDesc h1 (nd + 1) rest
            | .error f => .error (liftAccess f) := by
          rw [hsliceEq, if_neg hdot]
        cases hw : SliceOps.writeElem? digDesc Ty.u8 h nd
            (.scalar (.int false 8 ch.toNat)) with
        | error f =>
            rw [hm1, hw] at hm
            cases hm
        | ok h1 =>
            rw [hm1, hw] at hm
            simp only at hm
            have hrec := ih h1 (nd + 1) h' nd' hm
            rw [hrec, sf_countNonDot_cons_ne ch hdot rest]
            omega

private theorem sf_elemCount_u8 (d : SliceDesc) :
    SliceOps.elemCount? d Ty.u8 = some d.length := by
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  simp [SliceOps.elemCount?, hsz]

private theorem sf_subslice?_u8_ok (sciDesc : SliceDesc) (i e_pos : Nat)
    (hvalid : i ≤ e_pos ∧ e_pos ≤ sciDesc.length) :
    Slice.subslice? sciDesc (i * 1) (e_pos * 1) =
      .ok ⟨sciDesc.alloc, sciDesc.offset + i, e_pos - i, sciDesc.mode⟩ := by
  have hb : Slice.subBounds sciDesc i e_pos = true := by
    unfold Slice.subBounds
    exact decide_eq_true hvalid
  simp [Slice.subslice?, Nat.mul_one, hb]

private theorem sf_subslice?_u8_fault (sciDesc : SliceDesc) (i e_pos : Nat)
    (hbad : ¬ (i ≤ e_pos ∧ e_pos ≤ sciDesc.length)) :
    Slice.subslice? sciDesc (i * 1) (e_pos * 1) = .error .outOfBounds := by
  have hb : Slice.subBounds sciDesc i e_pos = false := by
    unfold Slice.subBounds
    exact decide_eq_false hbad
  simp [Slice.subslice?, Nat.mul_one, hb]

private theorem sf_expr_cond (p : Program) (o : ExternOracle)
    (G : Nat) (st : State) (b : UInt8)
    (hlook6 : Env.lookup st.env 6 =
      some ⟨6, .scalar (.int false 8 b.toNat), .const⟩) :
    runTask p o (G + 2) (.expr st sfCond) =
      .ev (.ok (.scalar (.bool (decide (b = UInt8.ofNat 0x2E)))) st) := by
  have hloc : runTask p o (G + 1) (.expr st (.local sfSp 6 Ty.u8)) =
      .ev (.ok (.scalar (.int false 8 b.toNat)) st) :=
    runTask_expr_local p o G st sfSp 6 Ty.u8
      ⟨6, .scalar (.int false 8 b.toNat), .const⟩ hlook6
  have hint : runTask p o (G + 1) (.expr st (.intLit sfSp Ty.u8 46)) =
      .ev (.ok (.scalar (.int false 8 46)) st) :=
    runTask_expr_intLit p o G st sfSp Ty.u8 46
      (.scalar (.int false 8 46)) sf_ofIntAt_u8_46
  have hbin := runTask_expr_binop p o (G + 1) st sfSp .bool .eq
    (.local sfSp 6 Ty.u8) (.intLit sfSp Ty.u8 46)
    (.scalar (.int false 8 b.toNat)) (.scalar (.int false 8 46))
    (.scalar (.bool (decide (b = UInt8.ofNat 0x2E)))) hloc hint
    (sf_evalBin_eq_u8 b)
  simpa [sfCond] using hbin

private theorem sf_runTask_stmt_ite_sf (p : Program) (o : ExternOracle)
    (G : Nat) (st : State) (b : UInt8)
    (hlook6 : Env.lookup st.env 6 =
      some ⟨6, .scalar (.int false 8 b.toNat), .const⟩) :
    runTask p o (G + 3) (.stmt st sfIteStmt) =
      if b = UInt8.ofNat 0x2E then .ex (.continued st)
      else .ex (.normal st) := by
  have hEq : UInt8.ofNat 0x2E = (46 : UInt8) := by decide
  by_cases hdot : b = (46 : UInt8)
  · have hdotOf : b = UInt8.ofNat 0x2E := hdot.trans hEq.symm
    rw [if_pos hdotOf]
    have hcond : runTask p o (G + 2) (.expr st sfCond) =
        .ev (.ok (.scalar (.bool true)) st) := by
      have h := sf_expr_cond p o G st b hlook6
      have hdec : decide (b = (46 : UInt8)) = true := decide_eq_true hdot
      simpa [hdec] using h
    have hcont : runTask p o (G + 2) (.stmt st (.cont sfSp)) =
        .ex (.continued st) := by
      rw [show G + 2 = (G + 1) + 1 by omega]
      exact sf_runTask_stmt_cont p o (G + 1) st sfSp
    rw [show G + 3 = (G + 2) + 1 by omega]
    simpa [sfIteStmt] using
      sf_runTask_stmt_ite_true p o (G + 2) st sfSp sfCond
        (.cont sfSp) (.skip sfSp) (.ex (.continued st)) hcond hcont
  · have hdotOf : ¬ b = UInt8.ofNat 0x2E := by
      intro h; exact hdot (h.trans hEq)
    rw [if_neg hdotOf]
    have hcond : runTask p o (G + 2) (.expr st sfCond) =
        .ev (.ok (.scalar (.bool false)) st) := by
      have h := sf_expr_cond p o G st b hlook6
      have hdec : decide (b = (46 : UInt8)) = false := decide_eq_false hdot
      simpa [hdec] using h
    have hskip : runTask p o (G + 2) (.stmt st sfSkipStmt) =
        .ex (.normal st) := by
      rw [show G + 2 = (G + 1) + 1 by omega]
      exact sf_runTask_stmt_skip p o (G + 1) st sfSp
    rw [show G + 3 = (G + 2) + 1 by omega]
    simpa [sfIteStmt] using
      sf_runTask_stmt_ite_false p o (G + 2) st sfSp sfCond
        (.cont sfSp) (.skip sfSp) (.ex (.normal st)) hcond hskip

private theorem sf_runTask_stmt_inc_sf (p : Program) (o : ExternOracle)
    (G : Nat) (st : State) (nd : Nat) (env' : Env)
    (hlook5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 64 nd), .var⟩)
    (hnd1 : nd + 1 < 2 ^ 64)
    (hassign : Env.assign? st.env 5
      (.scalar (.int false 64 (nd + 1))) = .ok env') :
    runTask p o (G + 4) (.stmt st sfIncStmt) =
      .ex (.normal { st with env := env' }) := by
  have hloc5 : runTask p o (G + 2) (.expr st (.local sfSp 5 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 nd)) st) := by
    rw [show G + 2 = (G + 1) + 1 by omega]
    exact runTask_expr_local p o (G + 1) st sfSp 5 Ty.usize
      ⟨5, .scalar (.int false 64 nd), .var⟩ hlook5
  have hint1 : runTask p o (G + 2) (.expr st (.intLit sfSp Ty.usize 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) := by
    rw [show G + 2 = (G + 1) + 1 by omega]
    exact runTask_expr_intLit p o (G + 1) st sfSp Ty.usize 1
      (.scalar (.int false 64 1)) (sf_ofIntAt_usize 1 (by decide))
  have hrhs : runTask p o (G + 3) (.expr st sfAddE) =
      .ev (.ok (.scalar (.int false 64 (nd + 1))) st) := by
    rw [show G + 3 = (G + 2) + 1 by omega]
    have hbin := runTask_expr_binop p o (G + 2) st sfSp Ty.usize .add
      (.local sfSp 5 Ty.usize) (.intLit sfSp Ty.usize 1)
      (.scalar (.int false 64 nd)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (nd + 1))) hloc5 hint1
      (sf_evalBin_add_usize nd hnd1)
    simpa [sfAddE] using hbin
  rw [show G + 4 = (G + 3) + 1 by omega]
  simpa [sfIncStmt] using
    sf_runTask_stmt_assign p o (G + 3) st sfSp 5 sfAddE
      (.scalar (.int false 64 (nd + 1))) st env' hrhs hassign

private theorem sf_runTask_stmt_store_sf
    (p : Program) (o : ExternOracle)
    (G : Nat) (st : State) (digDesc : SliceDesc) (b : UInt8) (nd : Nat)
    (hlook3 : Env.lookup st.env 3 =
      some ⟨3, .slice digDesc Ty.u8, .const⟩)
    (hlook5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 64 nd), .var⟩)
    (hlook6 : Env.lookup st.env 6 =
      some ⟨6, .scalar (.int false 8 b.toNat), .const⟩) :
    runTask p o (G + 3) (.stmt st sfStoreStmt) =
      match SliceOps.writeElem? digDesc Ty.u8 st.heap nd
          (.scalar (.int false 8 b.toNat)) with
      | .ok h' => .ex (.normal { st with heap := h' })
      | .error f => .ex (.faulted (liftAccess f)) := by
  have hbase : runTask p o (G + 2)
      (.expr st (.local sfSp 3 (.slice false Ty.u8))) =
      .ev (.ok (.slice digDesc Ty.u8) st) := by
    rw [show G + 2 = (G + 1) + 1 by omega]
    exact runTask_expr_local p o (G + 1) st sfSp 3
      (.slice false Ty.u8) ⟨3, .slice digDesc Ty.u8, .const⟩ hlook3
  have hidx : runTask p o (G + 2) (.expr st (.local sfSp 5 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 nd)) st) := by
    rw [show G + 2 = (G + 1) + 1 by omega]
    exact runTask_expr_local p o (G + 1) st sfSp 5 Ty.usize
      ⟨5, .scalar (.int false 64 nd), .var⟩ hlook5
  have hrhs : runTask p o (G + 2) (.expr st (.local sfSp 6 Ty.u8)) =
      .ev (.ok (.scalar (.int false 8 b.toNat)) st) := by
    rw [show G + 2 = (G + 1) + 1 by omega]
    exact runTask_expr_local p o (G + 1) st sfSp 6 Ty.u8
      ⟨6, .scalar (.int false 8 b.toNat), .const⟩ hlook6
  rw [show G + 3 = (G + 2) + 1 by omega]
  cases hw : SliceOps.writeElem? digDesc Ty.u8 st.heap nd
      (.scalar (.int false 8 b.toNat)) with
  | ok h' =>
      have h := sf_runTask_stmt_store_slice p o (G + 2) st sfSp
        (.local sfSp 3 (.slice false Ty.u8))
        (.local sfSp 5 Ty.usize)
        (.local sfSp 6 Ty.u8)
        digDesc Ty.u8 st st st
        (.scalar (.int false 8 b.toNat)) nd h' hbase hidx hrhs hw
      simpa [sfStoreStmt, hw] using h
  | error f =>
      have h := sf_runTask_stmt_store_slice_fault p o (G + 2) st sfSp
        (.local sfSp 3 (.slice false Ty.u8))
        (.local sfSp 5 Ty.usize)
        (.local sfSp 6 Ty.u8)
        digDesc Ty.u8 st st st
        (.scalar (.int false 8 b.toNat)) nd f hbase hidx hrhs hw
      simpa [sfStoreStmt, hw] using h

private theorem sf_runTask_stmt_tail_sf (p : Program) (o : ExternOracle)
    (G : Nat) (st : State) (nd : Nat) (env' : Env)
    (hlook5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 64 nd), .var⟩)
    (hnd1 : nd + 1 < 2 ^ 64)
    (hassign : Env.assign? st.env 5
      (.scalar (.int false 64 (nd + 1))) = .ok env') :
    runTask p o (G + 5) (.stmt st sfTailStmt) =
      .ex (.normal { st with env := env' }) := by
  have hinc := sf_runTask_stmt_inc_sf p o G st nd env'
    hlook5 hnd1 hassign
  have hskip : runTask p o (G + 4) (.stmt { st with env := env' }
      sfSkipStmt) = .ex (.normal { st with env := env' }) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact sf_runTask_stmt_skip p o (G + 3) { st with env := env' } sfSp
  rw [show G + 5 = (G + 4) + 1 by omega]
  have hseq := sf_runTask_stmt_seq p o (G + 4) st sfSp
    sfIncStmt sfSkipStmt { st with env := env' }
    (.ex (.normal { st with env := env' })) hinc hskip
  simpa [sfTailStmt] using hseq

private theorem sf_loop_body_step
    (p : Program) (o : ExternOracle)
    (st : State) (digDesc : SliceDesc) (h : Heap) (nd : Nat) (b : UInt8)
    (G : Nat) (env' : Env)
    (hheap : st.heap = h)
    (hlook3 : Env.lookup st.env 3 =
      some ⟨3, .slice digDesc Ty.u8, .const⟩)
    (hlook5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 64 nd), .var⟩)
    (hlook6 : Env.lookup st.env 6 =
      some ⟨6, .scalar (.int false 8 b.toNat), .const⟩)
    (hnd1 : nd + 1 < 2 ^ 64)
    (hassign : Env.assign? st.env 5
      (.scalar (.int false 64 (nd + 1))) = .ok env') :
    runTask p o (G + 7) (.stmt st sfBody) =
      if b = UInt8.ofNat 0x2E then .ex (.continued st)
      else
        match SliceOps.writeElem? digDesc Ty.u8 h nd
            (.scalar (.int false 8 b.toNat)) with
        | .ok h' => .ex (.normal { st with heap := h', env := env' })
        | .error f => .ex (.faulted (liftAccess f)) := by
  have hEq : UInt8.ofNat 0x2E = (46 : UInt8) := by decide
  by_cases hdot : b = (46 : UInt8)
  · have hdotOf : b = UInt8.ofNat 0x2E := hdot.trans hEq.symm
    rw [if_pos hdotOf]
    have hite : runTask p o (G + 6) (.stmt st sfIteStmt) =
        .ex (.continued st) := by
      rw [show G + 6 = (G + 3) + 3 by omega]
      have h0 := sf_runTask_stmt_ite_sf p o (G + 3) st b hlook6
      rw [if_pos hdotOf] at h0
      exact h0
    rw [show G + 7 = (G + 6) + 1 by omega]
    have hseq := sf_runTask_stmt_seq_continued p o (G + 6) st sfSp
      sfIteStmt sfStoreAssignStmt st hite
    simpa [sfBody] using hseq
  · have hdotOf : ¬ b = UInt8.ofNat 0x2E := by
      intro h; exact hdot (h.trans hEq)
    rw [if_neg hdotOf]
    have hite : runTask p o (G + 6) (.stmt st sfIteStmt) =
        .ex (.normal st) := by
      rw [show G + 6 = (G + 3) + 3 by omega]
      have h0 := sf_runTask_stmt_ite_sf p o (G + 3) st b hlook6
      rw [if_neg hdotOf] at h0
      exact h0
    -- store at G+5, tail at G+5, storeAssign at G+6, body at G+7
    have hstore0 := sf_runTask_stmt_store_sf p o (G + 2) st digDesc b nd
      hlook3 hlook5 hlook6
    -- hstore0 at (G+2)+3 = G+5
    have htail := sf_runTask_stmt_tail_sf p o G st nd env'
      hlook5 hnd1 hassign
    -- htail at G+5
    have hstore0' : runTask p o (G + 5) (.stmt st sfStoreStmt) =
        match SliceOps.writeElem? digDesc Ty.u8 st.heap nd
            (.scalar (.int false 8 b.toNat)) with
        | .ok h' => .ex (.normal { st with heap := h' })
        | .error f => .ex (.faulted (liftAccess f)) := by
      rw [show G + 5 = (G + 2) + 3 by omega]
      exact hstore0
    rw [← hheap]
    cases hw : SliceOps.writeElem? digDesc Ty.u8 st.heap nd
        (.scalar (.int false 8 b.toNat)) with
    | ok h' =>
        have hstore : runTask p o (G + 5) (.stmt st sfStoreStmt) =
            .ex (.normal { st with heap := h' }) := by
          have h := hstore0'
          rw [hw] at h
          exact h
        have htail' : runTask p o (G + 5)
            (.stmt { st with heap := h' } sfTailStmt) =
            .ex (.normal { st with heap := h', env := env' }) := by
          have h0 := sf_runTask_stmt_tail_sf p o G
            { st with heap := h' } nd env'
            hlook5 hnd1 hassign
          exact h0
        have hstoreAssign : runTask p o (G + 6)
            (.stmt st sfStoreAssignStmt) =
            .ex (.normal { st with heap := h', env := env' }) := by
          rw [show G + 6 = (G + 5) + 1 by omega]
          have hseq := sf_runTask_stmt_seq p o (G + 5) st sfSp
            sfStoreStmt sfTailStmt { st with heap := h' }
            (.ex (.normal { st with heap := h', env := env' }))
            hstore htail'
          simpa [sfStoreAssignStmt] using hseq
        rw [show G + 7 = (G + 6) + 1 by omega]
        have hseq := sf_runTask_stmt_seq p o (G + 6) st sfSp
          sfIteStmt sfStoreAssignStmt st
          (.ex (.normal { st with heap := h', env := env' }))
          hite hstoreAssign
        simpa [sfBody] using hseq
    | error f =>
        have hstore : runTask p o (G + 5) (.stmt st sfStoreStmt) =
            .ex (.faulted (liftAccess f)) := by
          have h := hstore0'
          rw [hw] at h
          exact h
        have hstoreAssign : runTask p o (G + 6)
            (.stmt st sfStoreAssignStmt) =
            .ex (.faulted (liftAccess f)) := by
          rw [show G + 6 = (G + 5) + 1 by omega]
          have hseq := sf_runTask_stmt_seq_faulted p o (G + 5) st sfSp
            sfStoreStmt sfTailStmt (liftAccess f) hstore
          simpa [sfStoreAssignStmt] using hseq
        rw [show G + 7 = (G + 6) + 1 by omega]
        have hseq := sf_runTask_stmt_seq p o (G + 6) st sfSp
          sfIteStmt sfStoreAssignStmt st
          (.ex (.faulted (liftAccess f))) hite hstoreAssign
        simpa [sfBody] using hseq

private theorem sf_sliceFor_loop_aux
    (p : Program) (o : ExternOracle)
    (d' digDesc : SliceDesc) (h0 : Heap) (st0 : State)
    (hlook3 : Env.lookup st0.env 3 =
      some ⟨3, .slice digDesc Ty.u8, .const⟩)
    (halloc : d'.alloc ≠ digDesc.alloc) :
    ∀ (rem k nd fuel : Nat) (h : Heap) (payload : List UInt8),
      d'.length - k = rem →
      k ≤ d'.length →
      sliceBytesAux d' h0 k rem = .ok payload →
      h.lookup d'.alloc = h0.lookup d'.alloc →
      nd + rem < 2 ^ 64 →
      rem + 7 ≤ fuel →
      runTask p o fuel
        (.sliceFor (sfLoopState st0 h nd) d' Ty.u8 k d'.length 6 sfBody) =
      match sliceForBytesModel digDesc h nd payload with
      | .ok (h', nd') => .ex (.normal (sfLoopState st0 h' nd'))
      | .error f => .ex (.faulted f) := by
  intro rem
  induction rem with
  | zero =>
      intro k nd fuel h payload hrem hk hpay hsci hnd hfuel
      have hkeq : k = d'.length := by omega
      have hp : payload = [] := by
        have h : ([] : List UInt8) = payload := by
          simpa [sliceBytesAux] using hpay
        exact h.symm
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      rw [runTask.eq_def]
      dsimp only
      have hge : k ≥ d'.length := by omega
      simp only [hge, if_true, hp, sliceForBytesModel]
  | succ m ih =>
      intro k nd fuel h payload hrem hk hpay hsci hnd hfuel
      have hklt : k < d'.length := by omega
      have hrem_step : d'.length - (k + 1) = m := by omega
      have hpay_step :
          ((match Slice.read? d' h0 k with
            | Except.error f => Except.error f
            | Except.ok b =>
                match sliceBytesAux d' h0 (k + 1) m with
                | Except.error f => Except.error f
                | Except.ok bs => Except.ok (b :: bs)) :
              Except MemFault (List UInt8)) = Except.ok payload := by
        simpa [sliceBytesAux] using hpay
      cases hread : Slice.read? d' h0 k with
      | error f =>
          rw [hread] at hpay_step
          cases hpay_step
      | ok b =>
          rw [hread] at hpay_step
          cases hrest : sliceBytesAux d' h0 (k + 1) m with
          | error f =>
              rw [hrest] at hpay_step
              cases hpay_step
          | ok rest =>
              rw [hrest] at hpay_step
              simp only [Except.ok.injEq] at hpay_step
              subst payload
              have hread_h : Slice.read? d' h k = .ok b := by
                rw [sf_slice_read_eq_of_lookup_eq d' h h0 hsci k]
                exact hread
              have hreadElem : SliceOps.readElem? d' Ty.u8 h k =
                  .ok (.scalar (.int false 8 b.toNat)) :=
                sf_slice_readElem_u8_of_read d' h k b hread_h
              have hknot : ¬ k ≥ d'.length := by omega
              obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
              obtain ⟨G, rfl⟩ : ∃ G, F = G + 7 := ⟨F - 7, by omega⟩
              let stLoop : State := sfLoopState st0 h nd
              let stBody : State :=
                { stLoop with env :=
                    ⟨6, .scalar (.int false 8 b.toNat), .const⟩ ::
                      stLoop.env }
              let env' : Env :=
                ⟨6, .scalar (.int false 8 b.toNat), .const⟩ ::
                  ⟨5, .scalar (.int false 64 (nd + 1)), .var⟩ :: st0.env
              have hlook3b : Env.lookup stBody.env 3 =
                  some ⟨3, .slice digDesc Ty.u8, .const⟩ := by
                simp [stBody, stLoop, sfLoopState, Env.lookup, hlook3]
              have hlook5b : Env.lookup stBody.env 5 =
                  some ⟨5, .scalar (.int false 64 nd), .var⟩ := by
                simp [stBody, stLoop, sfLoopState, Env.lookup]
              have hlook6b : Env.lookup stBody.env 6 =
                  some ⟨6, .scalar (.int false 8 b.toNat), .const⟩ := by
                simp [stBody, stLoop, sfLoopState, Env.lookup]
              have hassign : Env.assign? stBody.env 5
                  (.scalar (.int false 64 (nd + 1))) = .ok env' := by
                simp [stBody, stLoop, sfLoopState, env', Env.assign?]
              have hnd1 : nd + 1 < 2 ^ 64 := by omega
              have hheap : stBody.heap = h := by
                simp [stBody, stLoop, sfLoopState]
              have hbodyStep := sf_loop_body_step p o stBody digDesc h nd b
                G env' hheap hlook3b hlook5b hlook6b hnd1 hassign
              rw [runTask.eq_def]
              dsimp only
              rw [if_neg hknot]
              dsimp only [sfLoopState]
              rw [hreadElem]
              dsimp only
              have hInline :
                  ({ env := ⟨6, .scalar (.int false 8 b.toNat), .const⟩ ::
                      ⟨5, .scalar (.int false 64 nd), .var⟩ :: st0.env
                     heap := h
                     defers := st0.defers
                     nextAlloc := st0.nextAlloc } : State) = stBody := rfl
              rw [hInline]
              have hsliceEq : sliceForBytesModel digDesc h nd (b :: rest) =
                  (if b = UInt8.ofNat 0x2E then
                     sliceForBytesModel digDesc h nd rest
                   else match SliceOps.writeElem? digDesc Ty.u8 h nd
                          (.scalar (.int false 8 b.toNat)) with
                     | .ok h1 => sliceForBytesModel digDesc h1 (nd + 1) rest
                     | .error f => .error (liftAccess f)) := rfl
              by_cases hdot : b = UInt8.ofNat 0x2E
              · have hbody := hbodyStep
                rw [if_pos hdot] at hbody
                rw [hbody]
                simp only [TaskRes.asExit]
                have hdrop : ({ stBody with env := Env.drop stBody.env 6 } : State) =
                    sfLoopState st0 h nd := by
                  simp [stBody, stLoop, sfLoopState, Env.drop]
                rw [hdrop]
                have hfuel' : m + 7 ≤ G + 7 := by omega
                have hrec := ih (k + 1) nd (G + 7) h rest hrem_step
                  (by omega) hrest hsci (by omega) hfuel'
                rw [hsliceEq, if_pos hdot]
                exact hrec
              · have hbody0 := hbodyStep
                rw [if_neg hdot] at hbody0
                cases hw : SliceOps.writeElem? digDesc Ty.u8 h nd
                    (.scalar (.int false 8 b.toNat)) with
                | ok h' =>
                    have hbody := hbody0
                    rw [hw] at hbody
                    simp only at hbody
                    rw [hbody]
                    simp only [TaskRes.asExit]
                    have hdrop : ({ { stBody with heap := h', env := env' } with
                        env := Env.drop
                          ({ stBody with heap := h', env := env' }.env) 6 } : State) =
                        sfLoopState st0 h' (nd + 1) := by
                      simp [stBody, stLoop, sfLoopState, env', Env.drop]
                    rw [hdrop]
                    have hsci' : h'.lookup d'.alloc = h0.lookup d'.alloc := by
                      have hp := sf_writeElem_u8_lookup_ne digDesc h nd
                        b.toNat h' d'.alloc halloc hw
                      exact hp.trans hsci
                    have hfuel' : m + 7 ≤ G + 7 := by omega
                    have hrec := ih (k + 1) (nd + 1) (G + 7) h' rest
                      hrem_step (by omega) hrest hsci' (by omega) hfuel'
                    rw [hsliceEq, if_neg hdot, hw]
                    exact hrec
                | error f =>
                    have hbody := hbody0
                    rw [hw] at hbody
                    simp only at hbody
                    rw [hbody]
                    simp only [TaskRes.asExit]
                    rw [hsliceEq, if_neg hdot, hw]

private theorem sf_runTask_expr_sfIter_ok
    (p : Program) (o : ExternOracle) (G : Nat) (st : State)
    (sciDesc d' : SliceDesc) (i e_pos : Nat)
    (hlook0 : Env.lookup st.env 0 =
      some ⟨0, .slice sciDesc Ty.u8, .const⟩)
    (hlook1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 i), .const⟩)
    (hlook2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 e_pos), .const⟩)
    (hsub : Slice.subslice? sciDesc i e_pos = .ok d') :
    runTask p o (G + 5) (.expr st sfIter) =
      .ev (.ok (.slice d' Ty.u8) st) := by
  have hb : runTask p o (G + 4)
      (.expr st (.local sfSp 0 (.slice true Ty.u8))) =
      .ev (.ok (.slice sciDesc Ty.u8) st) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact runTask_expr_local p o (G + 3) st sfSp 0 (.slice true Ty.u8)
      ⟨0, .slice sciDesc Ty.u8, .const⟩ hlook0
  have hl : runTask p o (G + 4)
      (.expr st (.local sfSp 1 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 i)) st) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact runTask_expr_local p o (G + 3) st sfSp 1 Ty.usize
      ⟨1, .scalar (.int false 64 i), .const⟩ hlook1
  have hh : runTask p o (G + 4)
      (.expr st (.local sfSp 2 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 e_pos)) st) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact runTask_expr_local p o (G + 3) st sfSp 2 Ty.usize
      ⟨2, .scalar (.int false 64 e_pos), .const⟩ hlook2
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  rw [show G + 5 = (G + 4) + 1 by omega]
  have h := sf_runTask_expr_subslice_slice p o (G + 4) st st st st sfSp
    (.slice true Ty.u8)
    (.local sfSp 0 (.slice true Ty.u8))
    (.local sfSp 1 Ty.usize)
    (.local sfSp 2 Ty.usize)
    sciDesc Ty.u8
    (.scalar (.int false 64 i)) (.scalar (.int false 64 e_pos))
    i e_pos d' hb hl hh rfl rfl hsz hsub
  simpa [sfIter] using h

private theorem sf_runTask_expr_sfIter_fault
    (p : Program) (o : ExternOracle) (G : Nat) (st : State)
    (sciDesc : SliceDesc) (i e_pos : Nat) (f : MemFault)
    (hlook0 : Env.lookup st.env 0 =
      some ⟨0, .slice sciDesc Ty.u8, .const⟩)
    (hlook1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 i), .const⟩)
    (hlook2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 e_pos), .const⟩)
    (hsub : Slice.subslice? sciDesc i e_pos = .error f) :
    runTask p o (G + 5) (.expr st sfIter) =
      .ev (.fault (.mem f)) := by
  have hb : runTask p o (G + 4)
      (.expr st (.local sfSp 0 (.slice true Ty.u8))) =
      .ev (.ok (.slice sciDesc Ty.u8) st) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact runTask_expr_local p o (G + 3) st sfSp 0 (.slice true Ty.u8)
      ⟨0, .slice sciDesc Ty.u8, .const⟩ hlook0
  have hl : runTask p o (G + 4)
      (.expr st (.local sfSp 1 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 i)) st) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact runTask_expr_local p o (G + 3) st sfSp 1 Ty.usize
      ⟨1, .scalar (.int false 64 i), .const⟩ hlook1
  have hh : runTask p o (G + 4)
      (.expr st (.local sfSp 2 Ty.usize)) =
      .ev (.ok (.scalar (.int false 64 e_pos)) st) := by
    rw [show G + 4 = (G + 3) + 1 by omega]
    exact runTask_expr_local p o (G + 3) st sfSp 2 Ty.usize
      ⟨2, .scalar (.int false 64 e_pos), .const⟩ hlook2
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  rw [show G + 5 = (G + 4) + 1 by omega]
  have h := sf_runTask_expr_subslice_slice_fault p o (G + 4) st st st st sfSp
    (.slice true Ty.u8)
    (.local sfSp 0 (.slice true Ty.u8))
    (.local sfSp 1 Ty.usize)
    (.local sfSp 2 Ty.usize)
    sciDesc Ty.u8
    (.scalar (.int false 64 i)) (.scalar (.int false 64 e_pos))
    i e_pos f hb hl hh rfl rfl hsz hsub
  simpa [sfIter] using h

private theorem sf_runTask_stmt_block_faulted
    (p : Program) (o : ExternOracle) (F : Nat)
    (st : State) (s : Span) (body : Stmt) (f : SemFault)
    (hbody : runTask p o (F + 1)
        (.stmt { st with defers := [] } body) = .ex (.faulted f)) :
    runTask p o (F + 2) (.stmt st (.block s body)) =
      .ex (.faulted f) := by
  rw [runTask.eq_def]
  simp [TaskRes.asExit, hbody]

private theorem sf_runTask_call_faulted
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (fid : Nat) (args : List Val) (st : State) (f : Func) (f' : SemFault)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hbody : runTask p o fuel
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.faulted f')) :
    runTask p o (fuel + 1) (.call fid args st) =
      .run (.fault f') := by
  rw [runTask.eq_def]
  simp [hfunc, hlen, TaskRes.asExit, hbody]

private theorem sf_paramEnv_eq (sciDesc digDesc : SliceDesc)
    (i e_pos nd_in : Nat) :
    Env.ofParams sliceForFunc.params
      [.slice sciDesc Ty.u8,
       .scalar (.int false 64 i),
       .scalar (.int false 64 e_pos),
       .slice digDesc Ty.u8,
       .scalar (.int false 64 nd_in)] =
    [⟨0, .slice sciDesc Ty.u8, .const⟩,
     ⟨1, .scalar (.int false 64 i), .const⟩,
     ⟨2, .scalar (.int false 64 e_pos), .const⟩,
     ⟨3, .slice digDesc Ty.u8, .const⟩,
     ⟨4, .scalar (.int false 64 nd_in), .const⟩] := by
  simp [sliceForFunc, Env.ofParams]

/-! ## Statement semantics and well-formedness -/

theorem runTask_stmt_sliceFor_eval
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st st' : State) (s : Span) (iter : Expr) (x : LocalId) (body : Stmt)
    (v : Val)
    (hiter : runTask p o fuel (.expr st iter) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.sliceFor s iter x body)) =
      match v with
      | .slice d elem =>
          match SliceOps.elemCount? d elem with
          | some n => runTask p o fuel (.sliceFor st' d elem 0 n x body)
          | none => .ex (.faulted .unsupportedLayout)
      | _ => .ex (.faulted .typeMismatch) := by
  rw [runTask.eq_def]
  simp only [evalThenExitVal, TaskRes.asEval, hiter]
  cases v <;> rfl

theorem runTask_sliceFor_succ
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (d : SliceDesc) (elem : Ty) (k n : Nat)
    (x : LocalId) (body : Stmt) :
    runTask p o (fuel + 1) (.sliceFor st d elem k n x body) =
      if k ≥ n then .ex (.normal st)
      else
        match SliceOps.readElem? d elem st.heap k with
        | .error f => .ex (.faulted (liftAccess f))
        | .ok v =>
            let stBody : State :=
              { st with env := ⟨x, v, .const⟩ :: st.env }
            match (runTask p o fuel (.stmt stBody body)).asExit with
            | .normal st'' =>
                runTask p o fuel
                  (.sliceFor { st'' with env := Env.drop st''.env x }
                    d elem (k + 1) n x body)
            | .continued st'' =>
                runTask p o fuel
                  (.sliceFor { st'' with env := Env.drop st''.env x }
                    d elem (k + 1) n x body)
            | .broke st'' =>
                .ex (.normal { st'' with env := Env.drop st''.env x })
            | .returned v st'' =>
                .ex (.returned v { st'' with env := Env.drop st''.env x })
            | .errored e st'' =>
                .ex (.errored e { st'' with env := Env.drop st''.env x })
            | .faulted f => .ex (.faulted f)
            | .exhausted => .exhausted := by
  rw [runTask.eq_def]
  rfl

private theorem sf_call_general
    (sciDesc digDesc : SliceDesc) (i e_pos nd_in : Nat)
    (h0 : Heap) (payload : List UInt8) (nc : Nat)
    (hvalid : i ≤ e_pos ∧ e_pos ≤ sciDesc.length)
    (hread : sliceRangeBytes? sciDesc h0 i e_pos = .ok payload)
    (halloc : sciDesc.alloc ≠ digDesc.alloc)
    (hnd : nd_in + (e_pos - i) < 2 ^ 64)
    (fuel : Nat) (hfuel : (e_pos - i) + 128 ≤ fuel) :
    let st0 : State := { initialState with heap := h0, nextAlloc := nc }
    let args : List Val :=
      [.slice sciDesc Ty.u8,
       .scalar (.int false 64 i),
       .scalar (.int false 64 e_pos),
       .slice digDesc Ty.u8,
       .scalar (.int false 64 nd_in)]
    match sliceForBytesModel digDesc h0 nd_in payload with
    | .ok (h', nd') =>
        call sliceForProgram ExternOracle.never fuel 0 args st0 =
          .ok (.scalar (.int false 64 nd')) { st0 with heap := h' } ∧
        nd' = nd_in + countNonDot payload
    | .error f =>
        call sliceForProgram ExternOracle.never fuel 0 args st0 =
          .fault f := by
  let st0 : State := { initialState with heap := h0, nextAlloc := nc }
  let args : List Val :=
    [.slice sciDesc Ty.u8,
     .scalar (.int false 64 i),
     .scalar (.int false 64 e_pos),
     .slice digDesc Ty.u8,
     .scalar (.int false 64 nd_in)]
  change (match sliceForBytesModel digDesc h0 nd_in payload with
    | .ok (h', nd') =>
        call sliceForProgram ExternOracle.never fuel 0 args st0 =
          .ok (.scalar (.int false 64 nd')) { st0 with heap := h' } ∧
        nd' = nd_in + countNonDot payload
    | .error f =>
        call sliceForProgram ExternOracle.never fuel 0 args st0 =
          .fault f)
  let d' : SliceDesc :=
    ⟨sciDesc.alloc, sciDesc.offset + i, e_pos - i, sciDesc.mode⟩
  have hsub : Slice.subslice? sciDesc i e_pos = .ok d' := by
    have h := sf_subslice?_u8_ok sciDesc i e_pos hvalid
    simpa [d', Nat.mul_one] using h
  have hpay : sliceBytesAux d' h0 0 d'.length = .ok payload := by
    have h := hread
    simp only [sliceRangeBytes?, hsub] at h
    exact h
  have halloc' : d'.alloc ≠ digDesc.alloc := by
    simpa [d'] using halloc
  have hparam : Env.ofParams sliceForFunc.params args =
      [⟨0, .slice sciDesc Ty.u8, .const⟩,
       ⟨1, .scalar (.int false 64 i), .const⟩,
       ⟨2, .scalar (.int false 64 e_pos), .const⟩,
       ⟨3, .slice digDesc Ty.u8, .const⟩,
       ⟨4, .scalar (.int false 64 nd_in), .const⟩] :=
    sf_paramEnv_eq sciDesc digDesc i e_pos nd_in
  let stEntry : State :=
    { st0 with env := Env.ofParams sliceForFunc.params args, defers := [] }
  have hlook4Entry : Env.lookup stEntry.env 4 =
      some ⟨4, .scalar (.int false 64 nd_in), .const⟩ := by
    simp [stEntry, hparam, Env.lookup]
  have hlook3Entry : Env.lookup stEntry.env 3 =
      some ⟨3, .slice digDesc Ty.u8, .const⟩ := by
    simp [stEntry, hparam, Env.lookup]
  let ndVal : Val := .scalar (.int false 64 nd_in)
  let stDecl : State :=
    { stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env }
  have hstDecl : stDecl = sfLoopState stEntry h0 nd_in := by
    simp [stDecl, ndVal, stEntry, sfLoopState, st0]
  have hlook0 : Env.lookup stDecl.env 0 =
      some ⟨0, .slice sciDesc Ty.u8, .const⟩ := by
    simp [stDecl, stEntry, hparam, Env.lookup]
  have hlook1 : Env.lookup stDecl.env 1 =
      some ⟨1, .scalar (.int false 64 i), .const⟩ := by
    simp [stDecl, stEntry, hparam, Env.lookup]
  have hlook2 : Env.lookup stDecl.env 2 =
      some ⟨2, .scalar (.int false 64 e_pos), .const⟩ := by
    simp [stDecl, stEntry, hparam, Env.lookup]
  have hinit : runTask sliceForProgram ExternOracle.never (fuel - 3)
      (.expr stEntry (.local sfSp 4 Ty.usize)) =
      .ev (.ok ndVal stEntry) := by
    rw [show fuel - 3 = (fuel - 4) + 1 by omega]
    exact runTask_expr_local sliceForProgram ExternOracle.never (fuel - 4)
      stEntry sfSp 4 Ty.usize ⟨4, ndVal, .const⟩ hlook4Entry
  have hiter : runTask sliceForProgram ExternOracle.never (fuel - 5)
      (.expr stDecl sfIter) = .ev (.ok (.slice d' Ty.u8) stDecl) := by
    rw [show fuel - 5 = (fuel - 10) + 5 by omega]
    exact sf_runTask_expr_sfIter_ok sliceForProgram ExternOracle.never
      (fuel - 10) stDecl sciDesc d' i e_pos hlook0 hlook1 hlook2 hsub
  have hstmtLoop : runTask sliceForProgram ExternOracle.never (fuel - 4)
      (.stmt stDecl sliceForLoopStmt) =
      match sliceForBytesModel digDesc h0 nd_in payload with
      | .ok (h', nd') => .ex (.normal (sfLoopState stEntry h' nd'))
      | .error f => .ex (.faulted f) := by
    have h := runTask_stmt_sliceFor_eval sliceForProgram ExternOracle.never
      (fuel - 5) stDecl stDecl sfSp sfIter 6 sfBody (.slice d' Ty.u8) hiter
    have helem := sf_elemCount_u8 d'
    simp only [helem] at h
    have hloop := sf_sliceFor_loop_aux sliceForProgram ExternOracle.never
      d' digDesc h0 stEntry hlook3Entry halloc'
      d'.length 0 nd_in (fuel - 5) h0 payload
      (by omega) (by omega) hpay rfl
      (by simpa [d'] using hnd)
      (by have hdl : d'.length = e_pos - i := rfl
          omega)
    have hloop' := hloop
    rw [← hstDecl] at hloop'
    rw [hloop'] at h
    have h' := h
    rw [show (fuel - 5) + 1 = fuel - 4 by omega] at h'
    simpa [sliceForLoopStmt, sfIter, sfBody, sfIteStmt,
      sfStoreAssignStmt, sfStoreStmt, sfTailStmt, sfIncStmt,
      sfSkipStmt, sfCond, sfAddE] using h'
  have hfunc : sliceForProgram.func? 0 = some sliceForFunc := by
    simp [sliceForProgram, Program.func?, sliceForFunc]
  have hlen : args.length = sliceForFunc.params.length := by
    simp [args, sliceForFunc]
  cases hmodel : sliceForBytesModel digDesc h0 nd_in payload with
  | ok p =>
      rcases p with ⟨h', nd'⟩
      let stL : State := sfLoopState stEntry h' nd'
      have hloopN : runTask sliceForProgram ExternOracle.never (fuel - 4)
          (.stmt stDecl sliceForLoopStmt) = .ex (.normal stL) := by
        have h := hstmtLoop
        rw [hmodel] at h
        simp only at h
        simpa [stL] using h
      have hl5 : Env.lookup stL.env 5 =
          some ⟨5, .scalar (.int false 64 nd'), .var⟩ := by
        simp [stL, sfLoopState, Env.lookup]
      have htl : runTask sliceForProgram ExternOracle.never (fuel - 4)
          (.stmt stL (.ret sfSp (.local sfSp 5 Ty.usize))) =
          .ex (.returned (.scalar (.int false 64 nd')) stL) := by
        rw [show fuel - 4 = (fuel - 5) + 1 by omega]
        refine runTask_stmt_ret sliceForProgram ExternOracle.never (fuel - 5)
          stL sfSp (.local sfSp 5 Ty.usize) (.scalar (.int false 64 nd')) stL ?_
        rw [show fuel - 5 = (fuel - 6) + 1 by omega]
        exact runTask_expr_local sliceForProgram ExternOracle.never (fuel - 6)
          stL sfSp 5 Ty.usize ⟨5, .scalar (.int false 64 nd'), .var⟩ hl5
      have hseqBody : runTask sliceForProgram ExternOracle.never (fuel - 3)
          (.stmt stDecl (.seq sfSp sliceForLoopStmt
            (.ret sfSp (.local sfSp 5 Ty.usize)))) =
          .ex (.returned (.scalar (.int false 64 nd')) stL) := by
        rw [show fuel - 3 = (fuel - 4) + 1 by omega]
        have h := sf_runTask_stmt_seq sliceForProgram ExternOracle.never
          (fuel - 4) stDecl sfSp sliceForLoopStmt
          (.ret sfSp (.local sfSp 5 Ty.usize)) stL
          (.ex (.returned (.scalar (.int false 64 nd')) stL)) hloopN htl
        exact h
      have hdeclRes : runTask sliceForProgram ExternOracle.never (fuel - 2)
          (.stmt stEntry sliceForFunc.body) =
          .ex (.returned (.scalar (.int false 64 nd')) stL) := by
        rw [show fuel - 2 = (fuel - 3) + 1 by omega]
        have hbodySeq : runTask sliceForProgram ExternOracle.never (fuel - 3)
            (.stmt { stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env }
              (.seq sfSp sliceForLoopStmt
                (.ret sfSp (.local sfSp 5 Ty.usize)))) =
            .ex (.returned (.scalar (.int false 64 nd')) stL) := by
          have hstDeclEq :
              ({ stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env } : State) =
                stDecl := rfl
          rw [hstDeclEq]
          exact hseqBody
        exact sf_runTask_stmt_decl sliceForProgram ExternOracle.never (fuel - 3)
          stEntry sfSp .var 5 Ty.usize (.local sfSp 4 Ty.usize)
          (.seq sfSp sliceForLoopStmt (.ret sfSp (.local sfSp 5 Ty.usize)))
          ndVal stEntry (.ex (.returned (.scalar (.int false 64 nd')) stL))
          hinit hbodySeq
      have hstLdefers : stL.defers = [] := by
        simp [stL, sfLoopState, stEntry, st0, initialState]
      have hdeclRes' : runTask sliceForProgram ExternOracle.never ((fuel - 3) + 1)
          (.stmt { stEntry with defers := [] } sliceForFunc.body) =
          .ex (.returned (.scalar (.int false 64 nd')) stL) := by
        rw [show (fuel - 3) + 1 = fuel - 2 by omega]
        simpa [stEntry] using hdeclRes
      have hblock0 := runTask_stmt_block_returned sliceForProgram ExternOracle.never
        (fuel - 3) stEntry sliceForFunc.span sliceForFunc.body
        (.scalar (.int false 64 nd')) stL hdeclRes' hstLdefers
      have hblock : runTask sliceForProgram ExternOracle.never (fuel - 1)
          (.stmt stEntry (Stmt.block sliceForFunc.span sliceForFunc.body)) =
          .ex (.returned (.scalar (.int false 64 nd')) stL) := by
        rw [show fuel - 1 = (fuel - 3) + 2 by omega]
        have hfin : { stL with defers := stEntry.defers } = stL := by
          simp [stL, sfLoopState, stEntry, st0, initialState]
        simpa [hfin] using hblock0
      have hty :
          (Val.scalar (SVal.int false 64 nd')).hasTy sliceForFunc.ret = true := by
        simp only [Val.hasTy, Val.ty?, sliceForFunc, Ty.usize]
        exact ty_beq_self _
      have hbodyCall : runTask sliceForProgram ExternOracle.never (fuel - 1)
          (.stmt { st0 with env := Env.ofParams sliceForFunc.params args, defers := [] }
            (Stmt.block sliceForFunc.span sliceForFunc.body)) =
          .ex (.returned (.scalar (.int false 64 nd')) stL) := by
        have hstEntryEq :
            ({ st0 with env := Env.ofParams sliceForFunc.params args, defers := [] } : State) =
              stEntry := rfl
        rw [hstEntryEq]
        exact hblock
      have hcallrun : runTask sliceForProgram ExternOracle.never fuel
          (.call 0 args st0) =
          .run (.ok (.scalar (.int false 64 nd'))
            { stL with env := st0.env, defers := st0.defers }) := by
        rw [show fuel = (fuel - 1) + 1 by omega]
        exact runTask_call_returned sliceForProgram ExternOracle.never (fuel - 1)
          0 args st0 sliceForFunc (.scalar (.int false 64 nd')) stL
          hfunc hlen hbodyCall hty
      have hrestore :
          ({ stL with env := st0.env, defers := st0.defers } : State) =
            { st0 with heap := h' } := by
        simp [stL, sfLoopState, stEntry, st0, initialState]
      have hcallEq : call sliceForProgram ExternOracle.never fuel 0 args st0 =
          .ok (.scalar (.int false 64 nd')) { st0 with heap := h' } := by
        simp only [call]
        rw [hcallrun]
        simp only [TaskRes.asRun]
        rw [hrestore]
      have hcount : nd' = nd_in + countNonDot payload :=
        sf_model_nd digDesc h0 nd_in payload h' nd' hmodel
      exact ⟨hcallEq, hcount⟩
  | error f =>
      have hloopF : runTask sliceForProgram ExternOracle.never (fuel - 4)
          (.stmt stDecl sliceForLoopStmt) = .ex (.faulted f) := by
        have h := hstmtLoop
        rw [hmodel] at h
        simpa using h
      have hseqBodyF : runTask sliceForProgram ExternOracle.never (fuel - 3)
          (.stmt stDecl (.seq sfSp sliceForLoopStmt
            (.ret sfSp (.local sfSp 5 Ty.usize)))) =
          .ex (.faulted f) := by
        rw [show fuel - 3 = (fuel - 4) + 1 by omega]
        exact sf_runTask_stmt_seq_faulted sliceForProgram ExternOracle.never
          (fuel - 4) stDecl sfSp sliceForLoopStmt
          (.ret sfSp (.local sfSp 5 Ty.usize)) f hloopF
      have hdeclF : runTask sliceForProgram ExternOracle.never (fuel - 2)
          (.stmt stEntry sliceForFunc.body) = .ex (.faulted f) := by
        rw [show fuel - 2 = (fuel - 3) + 1 by omega]
        have hbodySeqF : runTask sliceForProgram ExternOracle.never (fuel - 3)
            (.stmt { stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env }
              (.seq sfSp sliceForLoopStmt
                (.ret sfSp (.local sfSp 5 Ty.usize)))) =
            .ex (.faulted f) := by
          have hstDeclEq :
              ({ stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env } : State) =
                stDecl := rfl
          rw [hstDeclEq]
          exact hseqBodyF
        exact sf_runTask_stmt_decl sliceForProgram ExternOracle.never (fuel - 3)
          stEntry sfSp .var 5 Ty.usize (.local sfSp 4 Ty.usize)
          (.seq sfSp sliceForLoopStmt (.ret sfSp (.local sfSp 5 Ty.usize)))
          ndVal stEntry (.ex (.faulted f)) hinit hbodySeqF
      have hblockF : runTask sliceForProgram ExternOracle.never (fuel - 1)
          (.stmt stEntry (Stmt.block sliceForFunc.span sliceForFunc.body)) =
          .ex (.faulted f) := by
        have hdeclF' : runTask sliceForProgram ExternOracle.never ((fuel - 3) + 1)
            (.stmt { stEntry with defers := [] } sliceForFunc.body) =
            .ex (.faulted f) := by
          rw [show (fuel - 3) + 1 = fuel - 2 by omega]
          simpa [stEntry] using hdeclF
        have h := sf_runTask_stmt_block_faulted sliceForProgram ExternOracle.never
          (fuel - 3) stEntry sliceForFunc.span sliceForFunc.body f hdeclF'
        rw [show fuel - 1 = (fuel - 3) + 2 by omega]
        exact h
      have hbodyCallF : runTask sliceForProgram ExternOracle.never (fuel - 1)
          (.stmt { st0 with env := Env.ofParams sliceForFunc.params args, defers := [] }
            (Stmt.block sliceForFunc.span sliceForFunc.body)) =
          .ex (.faulted f) := by
        have hstEntryEq :
            ({ st0 with env := Env.ofParams sliceForFunc.params args, defers := [] } : State) =
              stEntry := rfl
        rw [hstEntryEq]
        exact hblockF
      have hcallrunF : runTask sliceForProgram ExternOracle.never fuel
          (.call 0 args st0) = .run (.fault f) := by
        rw [show fuel = (fuel - 1) + 1 by omega]
        exact sf_runTask_call_faulted sliceForProgram ExternOracle.never
          (fuel - 1) 0 args st0 sliceForFunc f hfunc hlen hbodyCallF
      have hcallEqF : call sliceForProgram ExternOracle.never fuel 0 args st0 =
          .fault f := by
        simp only [call]
        rw [hcallrunF]
        simp only [TaskRes.asRun]
      exact hcallEqF

theorem sliceFor_program_wf : sliceForProgram.wf = true := by
  decide

theorem witness_sliceFor_nonSlice_wf_false :
    sliceForNonSliceProgram.wf = false := by
  decide

/-! ## General denotation model -/

theorem sliceFor_program_denotation_general
    (sciDesc digDesc : SliceDesc) (i e_pos nd_in : Nat)
    (h0 : Heap) (payload : List UInt8)
    (hvalid : i ≤ e_pos ∧ e_pos ≤ sciDesc.length)
    (hsciWf : sciDesc.wf = true)
    (hread : sliceRangeBytes? sciDesc h0 i e_pos = .ok payload)
    (halloc : sciDesc.alloc ≠ digDesc.alloc)
    (hnd : nd_in + (e_pos - i) < 2 ^ 64) :
    let st0 : State := { initialState with heap := h0 }
    let args : List Val :=
      [.slice sciDesc Ty.u8,
       .scalar (.int false 64 i),
       .scalar (.int false 64 e_pos),
       .slice digDesc Ty.u8,
       .scalar (.int false 64 nd_in)]
    match sliceForBytesModel digDesc h0 nd_in payload with
    | .ok (h', nd') =>
        call sliceForProgram ExternOracle.never
          ((e_pos - i) + sliceForFuelOverhead) 0 args st0 =
          .ok (.scalar (.int false 64 nd')) { st0 with heap := h' } ∧
        nd' = nd_in + countNonDot payload
    | .error f =>
        call sliceForProgram ExternOracle.never
          ((e_pos - i) + sliceForFuelOverhead) 0 args st0 =
          .fault f := by
  have h := sf_call_general sciDesc digDesc i e_pos nd_in h0 payload 0
    hvalid hread halloc hnd ((e_pos - i) + sliceForFuelOverhead)
    (by simp [sliceForFuelOverhead])
  simpa [sliceForFuelOverhead, initialState] using h

theorem sliceFor_program_bounds_fault
    (sciDesc digDesc : SliceDesc) (i e_pos nd_in : Nat) (h0 : Heap)
    (hbad : ¬ (i ≤ e_pos ∧ e_pos ≤ sciDesc.length)) :
    call sliceForProgram ExternOracle.never sliceForFuelOverhead 0
      [.slice sciDesc Ty.u8,
       .scalar (.int false 64 i),
       .scalar (.int false 64 e_pos),
       .slice digDesc Ty.u8,
       .scalar (.int false 64 nd_in)]
      { initialState with heap := h0 } =
      .fault (.mem .outOfBounds) := by
  let args : List Val :=
    [.slice sciDesc Ty.u8,
     .scalar (.int false 64 i),
     .scalar (.int false 64 e_pos),
     .slice digDesc Ty.u8,
     .scalar (.int false 64 nd_in)]
  let st0 : State := { initialState with heap := h0 }
  change call sliceForProgram ExternOracle.never sliceForFuelOverhead 0 args st0 =
    .fault (.mem .outOfBounds)
  have hsub : Slice.subslice? sciDesc i e_pos = .error .outOfBounds := by
    have h := sf_subslice?_u8_fault sciDesc i e_pos hbad
    simpa [Nat.mul_one] using h
  have hparam : Env.ofParams sliceForFunc.params args =
      [⟨0, .slice sciDesc Ty.u8, .const⟩,
       ⟨1, .scalar (.int false 64 i), .const⟩,
       ⟨2, .scalar (.int false 64 e_pos), .const⟩,
       ⟨3, .slice digDesc Ty.u8, .const⟩,
       ⟨4, .scalar (.int false 64 nd_in), .const⟩] :=
    sf_paramEnv_eq sciDesc digDesc i e_pos nd_in
  let stEntry : State :=
    { st0 with env := Env.ofParams sliceForFunc.params args, defers := [] }
  have hlook4Entry : Env.lookup stEntry.env 4 =
      some ⟨4, .scalar (.int false 64 nd_in), .const⟩ := by
    simp [stEntry, hparam, Env.lookup]
  let ndVal : Val := .scalar (.int false 64 nd_in)
  let stDecl : State :=
    { stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env }
  have hlook0 : Env.lookup stDecl.env 0 =
      some ⟨0, .slice sciDesc Ty.u8, .const⟩ := by
    simp [stDecl, stEntry, hparam, Env.lookup]
  have hlook1 : Env.lookup stDecl.env 1 =
      some ⟨1, .scalar (.int false 64 i), .const⟩ := by
    simp [stDecl, stEntry, hparam, Env.lookup]
  have hlook2 : Env.lookup stDecl.env 2 =
      some ⟨2, .scalar (.int false 64 e_pos), .const⟩ := by
    simp [stDecl, stEntry, hparam, Env.lookup]
  have hinit : runTask sliceForProgram ExternOracle.never 125
      (.expr stEntry (.local sfSp 4 Ty.usize)) =
      .ev (.ok ndVal stEntry) := by
    rw [show (125 : Nat) = 124 + 1 by omega]
    exact runTask_expr_local sliceForProgram ExternOracle.never 124
      stEntry sfSp 4 Ty.usize ⟨4, ndVal, .const⟩ hlook4Entry
  have hiter : runTask sliceForProgram ExternOracle.never 123
      (.expr stDecl sfIter) = .ev (.fault (.mem .outOfBounds)) := by
    rw [show (123 : Nat) = 118 + 5 by omega]
    exact sf_runTask_expr_sfIter_fault sliceForProgram ExternOracle.never 118
      stDecl sciDesc i e_pos .outOfBounds hlook0 hlook1 hlook2 hsub
  have hstmtFault : runTask sliceForProgram ExternOracle.never 124
      (.stmt stDecl sliceForLoopStmt) = .ex (.faulted (.mem .outOfBounds)) := by
    have hiterLit : runTask sliceForProgram ExternOracle.never 123
        (.expr stDecl
          (.subslice sfSp (.slice true Ty.u8)
            (.local sfSp 0 (.slice true Ty.u8))
            (.local sfSp 1 Ty.usize)
            (.local sfSp 2 Ty.usize))) =
        .ev (.fault (.mem .outOfBounds)) := by
      simpa [sfIter] using hiter
    rw [show (124 : Nat) = 123 + 1 by omega]
    rw [runTask.eq_def]
    dsimp only
    simp [sliceForLoopStmt, evalThenExitVal, TaskRes.asEval, hiterLit]
  have hseqFault : runTask sliceForProgram ExternOracle.never 125
      (.stmt stDecl (.seq sfSp sliceForLoopStmt
        (.ret sfSp (.local sfSp 5 Ty.usize)))) =
      .ex (.faulted (.mem .outOfBounds)) := by
    rw [show (125 : Nat) = 124 + 1 by omega]
    exact sf_runTask_stmt_seq_faulted sliceForProgram ExternOracle.never 124
      stDecl sfSp sliceForLoopStmt (.ret sfSp (.local sfSp 5 Ty.usize))
      (.mem .outOfBounds) hstmtFault
  have hdeclF : runTask sliceForProgram ExternOracle.never 126
      (.stmt stEntry sliceForFunc.body) = .ex (.faulted (.mem .outOfBounds)) := by
    rw [show (126 : Nat) = 125 + 1 by omega]
    have hbodySeqF : runTask sliceForProgram ExternOracle.never 125
        (.stmt { stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env }
          (.seq sfSp sliceForLoopStmt (.ret sfSp (.local sfSp 5 Ty.usize)))) =
        .ex (.faulted (.mem .outOfBounds)) := by
      have hstDeclEq :
          ({ stEntry with env := ⟨5, ndVal, .var⟩ :: stEntry.env } : State) =
            stDecl := rfl
      rw [hstDeclEq]
      exact hseqFault
    exact sf_runTask_stmt_decl sliceForProgram ExternOracle.never 125
      stEntry sfSp .var 5 Ty.usize (.local sfSp 4 Ty.usize)
      (.seq sfSp sliceForLoopStmt (.ret sfSp (.local sfSp 5 Ty.usize)))
      ndVal stEntry (.ex (.faulted (.mem .outOfBounds))) hinit hbodySeqF
  have hblockF : runTask sliceForProgram ExternOracle.never 127
      (.stmt stEntry (Stmt.block sliceForFunc.span sliceForFunc.body)) =
      .ex (.faulted (.mem .outOfBounds)) := by
    have hdeclF' : runTask sliceForProgram ExternOracle.never (125 + 1)
        (.stmt { stEntry with defers := [] } sliceForFunc.body) =
        .ex (.faulted (.mem .outOfBounds)) := by
      rw [show (125 + 1 : Nat) = 126 by omega]
      simpa [stEntry] using hdeclF
    rw [show (127 : Nat) = 125 + 2 by omega]
    exact sf_runTask_stmt_block_faulted sliceForProgram ExternOracle.never 125
      stEntry sliceForFunc.span sliceForFunc.body (.mem .outOfBounds) hdeclF'
  have hfunc : sliceForProgram.func? 0 = some sliceForFunc := by
    simp [sliceForProgram, Program.func?, sliceForFunc]
  have hlen : args.length = sliceForFunc.params.length := by
    simp [args, sliceForFunc]
  have hbodyCallF : runTask sliceForProgram ExternOracle.never 127
      (.stmt { st0 with env := Env.ofParams sliceForFunc.params args, defers := [] }
        (Stmt.block sliceForFunc.span sliceForFunc.body)) =
      .ex (.faulted (.mem .outOfBounds)) := by
    have hstEntryEq :
        ({ st0 with env := Env.ofParams sliceForFunc.params args, defers := [] } : State) =
          stEntry := rfl
    rw [hstEntryEq]
    exact hblockF
  have hcallrunF : runTask sliceForProgram ExternOracle.never sliceForFuelOverhead
      (.call 0 args st0) = .run (.fault (.mem .outOfBounds)) := by
    rw [show sliceForFuelOverhead = 127 + 1 by decide]
    exact sf_runTask_call_faulted sliceForProgram ExternOracle.never 127
      0 args st0 sliceForFunc (.mem .outOfBounds) hfunc hlen hbodyCallF
  simp only [call]
  rw [hcallrunF]
  simp only [TaskRes.asRun]

/-! ## Concrete witnesses -/

def sliceForSciAlloc : Alloc :=
  { extent := 4
    bytes := fun j =>
      if j = 0 then UInt8.ofNat 0x31
      else if j = 1 then UInt8.ofNat 0x2E
      else if j = 2 then UInt8.ofNat 0x32
      else if j = 3 then UInt8.ofNat 0x35
      else 0
    init := fun j => decide (j < 4) }

def sliceForDigitsAlloc : Alloc :=
  { extent := 24
    bytes := fun _ => UInt8.ofNat 0xAA
    init := fun _ => true }

def sliceForSuccessDigitsAlloc : Alloc :=
  { extent := 24
    bytes := fun j =>
      if j = 0 then UInt8.ofNat 0x31
      else if j = 1 then UInt8.ofNat 0x32
      else if j = 2 then UInt8.ofNat 0x35
      else UInt8.ofNat 0xAA
    init := fun _ => true }

def sliceForShortDigitsAlloc : Alloc :=
  { extent := 1
    bytes := fun _ => UInt8.ofNat 0xAA
    init := fun _ => true }

def sliceForSciVal : Val := .slice ⟨0, 0, 4, .readOnly⟩ Ty.u8

def sliceForDigitsVal : Val := .slice ⟨1, 0, 24, .writable⟩ Ty.u8

def sliceForShortDigitsVal : Val := .slice ⟨1, 0, 1, .writable⟩ Ty.u8

def sliceForInitialHeap : Heap :=
  (Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1 sliceForDigitsAlloc

def sliceForSuccessInitial : State :=
  { initialState with heap := sliceForInitialHeap, nextAlloc := 2 }

def sliceForSuccessFinal : State :=
  { initialState with
      heap := (Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1
        sliceForSuccessDigitsAlloc,
      nextAlloc := 2 }

def sliceForFaultInitial : State :=
  { initialState with
      heap := (Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1
        sliceForShortDigitsAlloc,
      nextAlloc := 2 }

private theorem sf_alloc_ext (a b : Alloc) (he : a.extent = b.extent)
    (hb : a.bytes = b.bytes) (hi : a.init = b.init) : a = b := by
  cases a
  cases b
  simp_all

private theorem sf_heap_setByte_setAlloc (h : Heap) (id : Nat) (a : Alloc)
    (hl : h.lookup id = some a) (off : Nat) (v : UInt8) :
    h.setByte id off v = h.setAlloc id (a.setByte off v) := by
  simp [Heap.setByte, hl]

private theorem sf_setAlloc_setAlloc_same (h : Heap) (id : Nat)
    (a b : Alloc) :
    (h.setAlloc id a).setAlloc id b = h.setAlloc id b := by
  unfold Heap.setAlloc
  congr 1
  funext id'
  by_cases hh : id' = id <;> simp [hh]

private theorem sf_setByte_stack (b : Heap) (a : Alloc)
    (off : Nat) (v : UInt8) :
    (b.setAlloc 1 a).setByte 1 off v = b.setAlloc 1 (a.setByte off v) := by
  have hl : (b.setAlloc 1 a).lookup 1 = some a := by
    simp [Heap.lookup, Heap.setAlloc]
  rw [sf_heap_setByte_setAlloc _ 1 a hl off v]
  exact sf_setAlloc_setAlloc_same b 1 a (a.setByte off v)

private theorem sf_digits_alloc_eq :
    (((sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31)).setByte 1
        (UInt8.ofNat 0x32)).setByte 2 (UInt8.ofNat 0x35)) =
      sliceForSuccessDigitsAlloc := by
  apply sf_alloc_ext
  · rfl
  · funext j
    by_cases h0 : j = 0
    · subst j
      simp [Alloc.setByte, sliceForDigitsAlloc, sliceForSuccessDigitsAlloc]
    · by_cases h1 : j = 1
      · subst j
        simp [Alloc.setByte, sliceForDigitsAlloc, sliceForSuccessDigitsAlloc]
      · by_cases h2 : j = 2
        · subst j
          simp [Alloc.setByte, sliceForDigitsAlloc, sliceForSuccessDigitsAlloc]
        · simp [Alloc.setByte, sliceForDigitsAlloc, sliceForSuccessDigitsAlloc,
            h0, h1, h2]
  · funext j
    simp [Alloc.setByte, sliceForDigitsAlloc, sliceForSuccessDigitsAlloc]

private theorem sf_h3_eq :
    ((sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31)).setByte 1 1
        (UInt8.ofNat 0x32)).setByte 1 2 (UInt8.ofNat 0x35) =
      (Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1
        sliceForSuccessDigitsAlloc := by
  let base : Heap := Heap.empty.setAlloc 0 sliceForSciAlloc
  have hstep1 : sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31) =
      base.setAlloc 1 (sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31)) := by
    simpa [base, sliceForInitialHeap] using
      sf_setByte_stack base sliceForDigitsAlloc 0 (UInt8.ofNat 0x31)
  have hstep2 :
      (base.setAlloc 1 (sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31))).setByte
          1 1 (UInt8.ofNat 0x32) =
        base.setAlloc 1 ((sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31)).setByte
          1 (UInt8.ofNat 0x32)) :=
    sf_setByte_stack base (sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31))
      1 (UInt8.ofNat 0x32)
  have hstep3 :
      (base.setAlloc 1 ((sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31)).setByte
          1 (UInt8.ofNat 0x32))).setByte 1 2 (UInt8.ofNat 0x35) =
        base.setAlloc 1 (((sliceForDigitsAlloc.setByte 0 (UInt8.ofNat 0x31)).setByte
          1 (UInt8.ofNat 0x32)).setByte 2 (UInt8.ofNat 0x35)) :=
    sf_setByte_stack base _ 2 (UInt8.ofNat 0x35)
  rw [hstep1, hstep2, hstep3, sf_digits_alloc_eq]

private theorem sf_initial_sliceBytes :
    sliceBytesAux ⟨0, 0, 4, .readOnly⟩ sliceForInitialHeap 0 4 =
      .ok [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
           UInt8.ofNat 0x32, UInt8.ofNat 0x35] := by
  have hr0 : Slice.read? ⟨0, 0, 4, .readOnly⟩ sliceForInitialHeap 0 =
      .ok (UInt8.ofNat 0x31) := by
    simp [Slice.read?, Slice.readFault?, Slice.boundsFault?, Slice.stop,
      sliceForInitialHeap, Heap.lookup, Heap.setAlloc, Heap.empty,
      sliceForSciAlloc]
  have hr1 : Slice.read? ⟨0, 0, 4, .readOnly⟩ sliceForInitialHeap 1 =
      .ok (UInt8.ofNat 0x2E) := by
    simp [Slice.read?, Slice.readFault?, Slice.boundsFault?, Slice.stop,
      sliceForInitialHeap, Heap.lookup, Heap.setAlloc, Heap.empty,
      sliceForSciAlloc]
  have hr2 : Slice.read? ⟨0, 0, 4, .readOnly⟩ sliceForInitialHeap 2 =
      .ok (UInt8.ofNat 0x32) := by
    simp [Slice.read?, Slice.readFault?, Slice.boundsFault?, Slice.stop,
      sliceForInitialHeap, Heap.lookup, Heap.setAlloc, Heap.empty,
      sliceForSciAlloc]
  have hr3 : Slice.read? ⟨0, 0, 4, .readOnly⟩ sliceForInitialHeap 3 =
      .ok (UInt8.ofNat 0x35) := by
    simp [Slice.read?, Slice.readFault?, Slice.boundsFault?, Slice.stop,
      sliceForInitialHeap, Heap.lookup, Heap.setAlloc, Heap.empty,
      sliceForSciAlloc]
  simp [sliceBytesAux, hr0, hr1, hr2, hr3]

private theorem sf_initial_payload :
    sliceRangeBytes? ⟨0, 0, 4, .readOnly⟩ sliceForInitialHeap 0 4 =
      .ok [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
           UInt8.ofNat 0x32, UInt8.ofNat 0x35] := by
  have hsub0 : Slice.subslice? ⟨0, 0, 4, .readOnly⟩ 0 4 =
      .ok ⟨0, 0, 4, .readOnly⟩ := by
    simp [Slice.subslice?, Slice.subBounds]
  unfold sliceRangeBytes?
  rw [hsub0]
  simp only
  exact sf_initial_sliceBytes

private theorem sf_writeElem_digits (a : Alloc) (h : Heap)
    (hl : h.lookup 1 = some a) (hbound : 24 ≤ a.extent)
    (i : Nat) (hi : i < 24) (n : Nat) (hn : n < 2 ^ 8) :
    SliceOps.writeElem? ⟨1, 0, 24, .writable⟩ Ty.u8 h i
        (.scalar (.int false 8 n)) =
      .ok (h.setByte 1 i (UInt8.ofNat n)) := by
  have h := sf_writeElem_u8_success ⟨1, 0, 24, .writable⟩ a h hl rfl
    (by simpa using hbound) i hi n hn
  simpa using h

private theorem sf_model_cons_dot (d : SliceDesc) (h : Heap) (nd : Nat)
    (ch : UInt8) (rest : List UInt8)
    (hd : ch = UInt8.ofNat 0x2E) :
    sliceForBytesModel d h nd (ch :: rest) =
      sliceForBytesModel d h nd rest := by
  have heq : sliceForBytesModel d h nd (ch :: rest) =
      (if ch = UInt8.ofNat 0x2E then sliceForBytesModel d h nd rest
       else match SliceOps.writeElem? d Ty.u8 h nd
              (.scalar (.int false 8 ch.toNat)) with
         | .ok h1 => sliceForBytesModel d h1 (nd + 1) rest
         | .error f => .error (liftAccess f)) := rfl
  rw [heq, if_pos hd]

private theorem sf_model_cons_ne (d : SliceDesc) (h h' : Heap) (nd : Nat)
    (ch : UInt8) (rest : List UInt8)
    (hne : ¬ ch = UInt8.ofNat 0x2E)
    (hw : SliceOps.writeElem? d Ty.u8 h nd
      (.scalar (.int false 8 ch.toNat)) = .ok h') :
    sliceForBytesModel d h nd (ch :: rest) =
      sliceForBytesModel d h' (nd + 1) rest := by
  have heq : sliceForBytesModel d h nd (ch :: rest) =
      (if ch = UInt8.ofNat 0x2E then sliceForBytesModel d h nd rest
       else match SliceOps.writeElem? d Ty.u8 h nd
              (.scalar (.int false 8 ch.toNat)) with
         | .ok h1 => sliceForBytesModel d h1 (nd + 1) rest
         | .error f => .error (liftAccess f)) := rfl
  rw [heq, if_neg hne, hw]

private theorem sf_model_cons_err (d : SliceDesc) (h : Heap) (nd : Nat)
    (ch : UInt8) (rest : List UInt8)
    (hne : ¬ ch = UInt8.ofNat 0x2E) (f : AccessFault)
    (hw : SliceOps.writeElem? d Ty.u8 h nd
      (.scalar (.int false 8 ch.toNat)) = .error f) :
    sliceForBytesModel d h nd (ch :: rest) = .error (liftAccess f) := by
  have heq : sliceForBytesModel d h nd (ch :: rest) =
      (if ch = UInt8.ofNat 0x2E then sliceForBytesModel d h nd rest
       else match SliceOps.writeElem? d Ty.u8 h nd
              (.scalar (.int false 8 ch.toNat)) with
         | .ok h1 => sliceForBytesModel d h1 (nd + 1) rest
         | .error f => .error (liftAccess f)) := rfl
  rw [heq, if_neg hne, hw]

private theorem sf_model_success :
    sliceForBytesModel ⟨1, 0, 24, .writable⟩ sliceForInitialHeap 0
      [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
       UInt8.ofNat 0x32, UInt8.ofNat 0x35] =
    .ok (((sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31)).setByte 1 1
        (UInt8.ofNat 0x32)).setByte 1 2 (UInt8.ofNat 0x35), 3) := by
  let b0 : UInt8 := UInt8.ofNat 0x31
  let bdot : UInt8 := UInt8.ofNat 0x2E
  let b2 : UInt8 := UInt8.ofNat 0x32
  let b5 : UInt8 := UInt8.ofNat 0x35
  let h0 : Heap := sliceForInitialHeap
  let h1 : Heap := h0.setByte 1 0 b0
  let h2 : Heap := h1.setByte 1 1 b2
  let h3 : Heap := h2.setByte 1 2 b5
  change sliceForBytesModel ⟨1, 0, 24, .writable⟩ h0 0 [b0, bdot, b2, b5] =
    .ok (h3, 3)
  have hlook1_0 : h0.lookup 1 = some sliceForDigitsAlloc := by
    simp [h0, sliceForInitialHeap, Heap.lookup, Heap.setAlloc, Heap.empty]
  have hlook1_1 : h1.lookup 1 =
      some (sliceForDigitsAlloc.setByte 0 b0) := by
    simp only [h1]
    rw [Heap.setByte_lookup_self, hlook1_0]
    simp
  have hlook1_2 : h2.lookup 1 =
      some ((sliceForDigitsAlloc.setByte 0 b0).setByte 1 b2) := by
    simp only [h2]
    rw [Heap.setByte_lookup_self, hlook1_1]
    simp
  have hn0 : b0.toNat < 2 ^ 8 := by
    have h := b0.toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h
  have hn2 : b2.toNat < 2 ^ 8 := by
    have h := b2.toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h
  have hn5 : b5.toNat < 2 ^ 8 := by
    have h := b5.toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h
  have hwrite1 : SliceOps.writeElem? ⟨1, 0, 24, .writable⟩ Ty.u8 h0 0
      (.scalar (.int false 8 b0.toNat)) = .ok h1 := by
    have hb := sf_writeElem_digits sliceForDigitsAlloc h0 hlook1_0
      (by simp [sliceForDigitsAlloc]) 0 (by decide) b0.toNat hn0
    simpa [h1, b0, UInt8.ofNat_toNat] using hb
  have hwrite2 : SliceOps.writeElem? ⟨1, 0, 24, .writable⟩ Ty.u8 h1 1
      (.scalar (.int false 8 b2.toNat)) = .ok h2 := by
    have hb := sf_writeElem_digits (sliceForDigitsAlloc.setByte 0 b0) h1
      hlook1_1 (by simp [sliceForDigitsAlloc, Alloc.setByte]) 1 (by decide)
      b2.toNat hn2
    simpa [h2, b2, UInt8.ofNat_toNat] using hb
  have hwrite3 : SliceOps.writeElem? ⟨1, 0, 24, .writable⟩ Ty.u8 h2 2
      (.scalar (.int false 8 b5.toNat)) = .ok h3 := by
    have hb := sf_writeElem_digits
      ((sliceForDigitsAlloc.setByte 0 b0).setByte 1 b2) h2
      hlook1_2 (by simp [sliceForDigitsAlloc, Alloc.setByte]) 2 (by decide)
      b5.toNat hn5
    simpa [h3, b5, UInt8.ofNat_toNat] using hb
  have hne0 : ¬ (b0 = UInt8.ofNat 0x2E) := by decide
  have hne2 : ¬ (b2 = UInt8.ofNat 0x2E) := by decide
  have hne5 : ¬ (b5 = UInt8.ofNat 0x2E) := by decide
  have hstep1 := sf_model_cons_ne ⟨1, 0, 24, .writable⟩ h0 h1 0 b0
    [bdot, b2, b5] hne0 hwrite1
  have hstep2 := sf_model_cons_dot ⟨1, 0, 24, .writable⟩ h1 1 bdot
    [b2, b5] (by simp [bdot])
  have hstep3 := sf_model_cons_ne ⟨1, 0, 24, .writable⟩ h1 h2 1 b2
    [b5] hne2 hwrite2
  have hstep4 := sf_model_cons_ne ⟨1, 0, 24, .writable⟩ h2 h3 2 b5
    [] hne5 hwrite3
  rw [hstep1, hstep2, hstep3, hstep4]
  rfl

theorem sliceFor_program_denotation_success :
    call sliceForProgram ExternOracle.never 256 0
      [sliceForSciVal, .scalar (.int false 64 0),
       .scalar (.int false 64 4), sliceForDigitsVal,
       .scalar (.int false 64 0)]
      sliceForSuccessInitial =
    .ok (.scalar (.int false 64 3)) sliceForSuccessFinal := by
  have h := sf_call_general ⟨0, 0, 4, .readOnly⟩ ⟨1, 0, 24, .writable⟩
    0 4 0 sliceForInitialHeap
    [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
     UInt8.ofNat 0x32, UInt8.ofNat 0x35] 2
    (by decide) sf_initial_payload (by decide) (by decide)
    256 (by decide)
  rw [sf_model_success] at h
  rcases h with ⟨hcall, _⟩
  have hinitState :
      sliceForSuccessInitial =
        ({ env := initialState.env
           heap := sliceForInitialHeap
           defers := initialState.defers
           nextAlloc := 2 } : State) := rfl
  have hfinal :
      ({ env := initialState.env
         heap := ((sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31)).setByte 1 1
           (UInt8.ofNat 0x32)).setByte 1 2 (UInt8.ofNat 0x35)
         defers := initialState.defers
         nextAlloc := 2 } : State) =
      sliceForSuccessFinal := by
    rw [sf_h3_eq]
    simp [sliceForSuccessFinal, sliceForInitialHeap, initialState]
  rw [hinitState, ← hfinal]
  simpa [sliceForSciVal, sliceForDigitsVal] using hcall

private theorem sf_writeElem_short_fault (h : Heap) (nd : Nat) (n : Nat)
    (hnd : 1 ≤ nd) (hn : n ≤ 255) :
    SliceOps.writeElem? ⟨1, 0, 1, .writable⟩ Ty.u8 h nd
        (.scalar (.int false 8 n)) =
      .error (.mem .outOfBounds) := by
  have hnotptr : ptrFieldOK Ty.u8 = false := by decide
  have hsz : Ty.u8.byteSize? = some 1 := by decide
  have hmax : Ty.u8.maxValue? = some 255 := by decide
  have hasN : Val.asNat? (.scalar (.int false 8 n)) = some n := rfl
  have hwritable : Slice.writable ⟨1, 0, 1, .writable⟩ = true := by
    simp [Slice.writable]
  have hcondFalse : (decide (n ≤ 255) &&
      decide (nd * 1 + 1 ≤ 1)) = false := by
    have hndgt : ¬ (nd * 1 + 1 ≤ 1) := by
      have hm := Nat.mul_one nd
      omega
    rw [decide_eq_true hn, decide_eq_false hndgt]
    rfl
  have hnotcond : ¬ ((decide (n ≤ 255) &&
      decide (nd * 1 + 1 ≤ 1)) = true) := by
    rw [hcondFalse]
    decide
  have hgt : ¬ n > 255 := by omega
  unfold SliceOps.writeElem?
  rw [hnotptr, hsz, hasN, hmax]
  simp only [Bool.false_eq_true, if_false]
  rw [if_pos hwritable, if_neg hnotcond, if_neg hgt]

private theorem sf_model_fault :
    sliceForBytesModel ⟨1, 0, 1, .writable⟩
      ((Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1
        sliceForShortDigitsAlloc) 0
      [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
       UInt8.ofNat 0x32, UInt8.ofNat 0x35] =
    .error (.mem .outOfBounds) := by
  let b0 : UInt8 := UInt8.ofNat 0x31
  let bdot : UInt8 := UInt8.ofNat 0x2E
  let b2 : UInt8 := UInt8.ofNat 0x32
  let b5 : UInt8 := UInt8.ofNat 0x35
  let hF0 : Heap :=
    (Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1
      sliceForShortDigitsAlloc
  let hF1 : Heap := hF0.setByte 1 0 b0
  change sliceForBytesModel ⟨1, 0, 1, .writable⟩ hF0 0 [b0, bdot, b2, b5] =
    .error (.mem .outOfBounds)
  have hlookF_1 : hF0.lookup 1 = some sliceForShortDigitsAlloc := by
    simp [hF0, Heap.lookup, Heap.setAlloc, Heap.empty]
  have hn0 : b0.toNat < 2 ^ 8 := by
    have h := b0.toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide]
    exact h
  have hne0 : ¬ (b0 = UInt8.ofNat 0x2E) := by decide
  have hne2 : ¬ (b2 = UInt8.ofNat 0x2E) := by decide
  have hwrite1 : SliceOps.writeElem? ⟨1, 0, 1, .writable⟩ Ty.u8 hF0 0
      (.scalar (.int false 8 b0.toNat)) = .ok hF1 := by
    have hb := sf_writeElem_u8_success ⟨1, 0, 1, .writable⟩
      sliceForShortDigitsAlloc hF0 hlookF_1 rfl
      (by simp [sliceForShortDigitsAlloc]) 0 (by decide) b0.toNat hn0
    simpa [hF1, b0, UInt8.ofNat_toNat] using hb
  have hwriteFault : SliceOps.writeElem? ⟨1, 0, 1, .writable⟩ Ty.u8 hF1 1
      (.scalar (.int false 8 b2.toNat)) = .error (.mem .outOfBounds) := by
    apply sf_writeElem_short_fault hF1 1 b2.toNat (by decide)
    have hlt := b2.toNat_lt
    rw [show (2 : Nat) ^ 8 = 256 by decide] at hlt
    omega
  have hstep1 := sf_model_cons_ne ⟨1, 0, 1, .writable⟩ hF0 hF1 0 b0
    [bdot, b2, b5] hne0 hwrite1
  have hstep2 := sf_model_cons_dot ⟨1, 0, 1, .writable⟩ hF1 1 bdot
    [b2, b5] (by simp [bdot])
  have hstep3 := sf_model_cons_err ⟨1, 0, 1, .writable⟩ hF1 1 b2
    [b5] hne2 (.mem .outOfBounds) hwriteFault
  rw [hstep1, hstep2, hstep3]
  simp [liftAccess]

theorem sliceFor_program_denotation_fault :
    call sliceForProgram ExternOracle.never 256 0
      [sliceForSciVal, .scalar (.int false 64 0),
       .scalar (.int false 64 4), sliceForShortDigitsVal,
       .scalar (.int false 64 0)]
      sliceForFaultInitial =
    .fault (.mem .outOfBounds) := by
  let hF0 : Heap :=
    (Heap.empty.setAlloc 0 sliceForSciAlloc).setAlloc 1
      sliceForShortDigitsAlloc
  have h := sf_call_general ⟨0, 0, 4, .readOnly⟩ ⟨1, 0, 1, .writable⟩
    0 4 0 hF0
    [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
     UInt8.ofNat 0x32, UInt8.ofNat 0x35] 2
    (by decide) sf_initial_payload (by decide) (by decide)
    256 (by decide)
  rw [sf_model_fault] at h
  have hinitState : sliceForFaultInitial =
      ({ initialState with
          heap := hF0
          nextAlloc := 2 } : State) := rfl
  rw [hinitState]
  simpa [sliceForSciVal, sliceForShortDigitsVal] using h

/-! ## Direct scope and branch witnesses -/

def sliceForEmptySlice : Slice := ⟨0, 0, 0, .readOnly⟩

def sliceForWitnessEnv : Env :=
  [⟨5, .scalar (.int false 64 0), .var⟩,
   ⟨0, sliceForSciVal, .const⟩,
   ⟨1, .scalar (.int false 64 0), .const⟩,
   ⟨2, .scalar (.int false 64 4), .const⟩,
   ⟨3, sliceForDigitsVal, .const⟩,
   ⟨4, .scalar (.int false 64 0), .const⟩]

def sliceForWitnessState : State :=
  { initialState with
      env := sliceForWitnessEnv,
      heap := sliceForInitialHeap,
      nextAlloc := 2 }

def sliceForBranchEntry : State :=
  { initialState with
      env := sliceForWitnessEnv,
      heap := sliceForInitialHeap,
      nextAlloc := 2 }

def sliceForRangeExpr : Expr :=
  .subslice sfSp (.slice true Ty.u8)
    (.local sfSp 0 (.slice true Ty.u8))
    (.local sfSp 1 Ty.usize)
    (.local sfSp 2 Ty.usize)

private def sfBranchBodyState : State :=
  { sliceForBranchEntry with
      env := ⟨6, .scalar (.int false 8 (UInt8.ofNat 0x31).toNat), .const⟩ ::
        sliceForBranchEntry.env }

private theorem sf_branch_stmt_to_body (body : Stmt) :
    runTask sliceForProgram ExternOracle.never 256
      (.stmt sliceForBranchEntry (.sliceFor sfSp sliceForRangeExpr 6 body)) =
    match (runTask sliceForProgram ExternOracle.never 254
        (.stmt sfBranchBodyState body)).asExit with
    | .normal st'' =>
        runTask sliceForProgram ExternOracle.never 254
          (.sliceFor { st'' with env := Env.drop st''.env 6 }
            ⟨0, 0, 4, .readOnly⟩ Ty.u8 1 4 6 body)
    | .continued st'' =>
        runTask sliceForProgram ExternOracle.never 254
          (.sliceFor { st'' with env := Env.drop st''.env 6 }
            ⟨0, 0, 4, .readOnly⟩ Ty.u8 1 4 6 body)
    | .broke st'' =>
        .ex (.normal { st'' with env := Env.drop st''.env 6 })
    | .returned v st'' =>
        .ex (.returned v { st'' with env := Env.drop st''.env 6 })
    | .errored e st'' =>
        .ex (.errored e { st'' with env := Env.drop st''.env 6 })
    | .faulted f => .ex (.faulted f)
    | .exhausted => .exhausted := by
  let sciDesc : SliceDesc := ⟨0, 0, 4, .readOnly⟩
  have hsub : Slice.subslice? sciDesc 0 4 = .ok sciDesc := by
    have h := sf_subslice?_u8_ok sciDesc 0 4 (by decide)
    simpa [sciDesc, Nat.mul_one] using h
  have hlook0 : Env.lookup sliceForBranchEntry.env 0 =
      some ⟨0, .slice sciDesc Ty.u8, .const⟩ := by
    simp [sliceForBranchEntry, sliceForWitnessEnv, sliceForSciVal,
      sciDesc, Env.lookup]
  have hlook1 : Env.lookup sliceForBranchEntry.env 1 =
      some ⟨1, .scalar (.int false 64 0), .const⟩ := by
    simp [sliceForBranchEntry, sliceForWitnessEnv, Env.lookup]
  have hlook2 : Env.lookup sliceForBranchEntry.env 2 =
      some ⟨2, .scalar (.int false 64 4), .const⟩ := by
    simp [sliceForBranchEntry, sliceForWitnessEnv, Env.lookup]
  have hiter : runTask sliceForProgram ExternOracle.never 255
      (.expr sliceForBranchEntry sfIter) =
      .ev (.ok (.slice sciDesc Ty.u8) sliceForBranchEntry) := by
    rw [show (255 : Nat) = 250 + 5 by omega]
    exact sf_runTask_expr_sfIter_ok sliceForProgram ExternOracle.never 250
      sliceForBranchEntry sciDesc sciDesc 0 4 hlook0 hlook1 hlook2 hsub
  have hread0 : Slice.read? sciDesc sliceForBranchEntry.heap 0 =
      .ok (UInt8.ofNat 0x31) := by
    simp [Slice.read?, Slice.readFault?, Slice.boundsFault?, Slice.stop,
      sciDesc, sliceForBranchEntry, sliceForInitialHeap, Heap.lookup,
      Heap.setAlloc, Heap.empty, sliceForSciAlloc]
  have hreadElem : SliceOps.readElem? sciDesc Ty.u8
      sliceForBranchEntry.heap 0 =
      .ok (.scalar (.int false 8 (UInt8.ofNat 0x31).toNat)) :=
    sf_slice_readElem_u8_of_read sciDesc sliceForBranchEntry.heap 0
      (UInt8.ofNat 0x31) hread0
  have htaskEq := runTask_sliceFor_succ sliceForProgram ExternOracle.never
    254 sliceForBranchEntry sciDesc Ty.u8 0 sciDesc.length 6 body
  have hnot : ¬ (0 : Nat) ≥ sciDesc.length := by
    have hl : sciDesc.length = 4 := rfl
    omega
  have hstateBodyEq :
      ({ sliceForBranchEntry with
          env := ⟨6, .scalar (.int false 8 (UInt8.ofNat 0x31).toNat), .const⟩ ::
            sliceForBranchEntry.env } : State) = sfBranchBodyState := rfl
  rw [show (254 + 1 : Nat) = 255 by omega, if_neg hnot, hreadElem] at htaskEq
  dsimp only at htaskEq
  rw [hstateBodyEq] at htaskEq
  have hstmt : runTask sliceForProgram ExternOracle.never 256
      (.stmt sliceForBranchEntry (.sliceFor sfSp sfIter 6 body)) =
      runTask sliceForProgram ExternOracle.never 255
        (.sliceFor sliceForBranchEntry sciDesc Ty.u8 0 sciDesc.length 6 body) := by
    rw [show (256 : Nat) = 255 + 1 by omega]
    rw [runTask.eq_def]
    dsimp only
    simp only [evalThenExitVal, TaskRes.asEval, hiter, sf_elemCount_u8 sciDesc]
  rw [htaskEq] at hstmt
  simpa [sliceForRangeExpr, sfIter, sciDesc] using hstmt

theorem witness_sliceFor_empty :
    runTask sliceForProgram ExternOracle.never 16
      (.sliceFor sliceForWitnessState sliceForEmptySlice Ty.u8 0 0 6
        (.skip sfSp)) =
      .ex (.normal sliceForWitnessState) := by
  rw [runTask.eq_def]
  simp

theorem witness_sliceFor_scope_drop_and_mutation :
    ∃ st',
      runTask sliceForProgram ExternOracle.never 256
        (.stmt sliceForWitnessState sliceForLoopStmt) =
          .ex (.normal st') ∧
      Env.lookup st'.env 6 = none ∧
      Env.lookup st'.env 5 =
        some ⟨5, .scalar (.int false 64 3), .var⟩ ∧
      (st'.heap.lookup 1).map
          (fun a => (a.bytes 0, a.bytes 1, a.bytes 2, a.bytes 3)) =
        some (UInt8.ofNat 0x31, UInt8.ofNat 0x32,
              UInt8.ofNat 0x35, UInt8.ofNat 0xAA) := by
  let sciDesc : SliceDesc := ⟨0, 0, 4, .readOnly⟩
  let digDesc : SliceDesc := ⟨1, 0, 24, .writable⟩
  let tail : Env :=
    [⟨0, .slice sciDesc Ty.u8, .const⟩,
     ⟨1, .scalar (.int false 64 0), .const⟩,
     ⟨2, .scalar (.int false 64 4), .const⟩,
     ⟨3, .slice digDesc Ty.u8, .const⟩,
     ⟨4, .scalar (.int false 64 0), .const⟩]
  let stEntry : State := { sliceForWitnessState with env := tail }
  let hSuccess : Heap :=
    ((sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31)).setByte 1 1
      (UInt8.ofNat 0x32)).setByte 1 2 (UInt8.ofNat 0x35)
  have hstate : sfLoopState stEntry sliceForInitialHeap 0 =
      sliceForWitnessState := by
    simp [sfLoopState, stEntry, tail, sliceForWitnessState,
      sliceForWitnessEnv, sliceForSciVal, sliceForDigitsVal, sciDesc,
      digDesc, initialState]
  have hsub : Slice.subslice? sciDesc 0 4 = .ok sciDesc := by
    have h := sf_subslice?_u8_ok sciDesc 0 4 (by decide)
    simpa [sciDesc, Nat.mul_one] using h
  have hlook0 : Env.lookup sliceForWitnessState.env 0 =
      some ⟨0, .slice sciDesc Ty.u8, .const⟩ := by
    simp [sliceForWitnessState, sliceForWitnessEnv, sliceForSciVal,
      sciDesc, Env.lookup]
  have hlook1 : Env.lookup sliceForWitnessState.env 1 =
      some ⟨1, .scalar (.int false 64 0), .const⟩ := by
    simp [sliceForWitnessState, sliceForWitnessEnv, Env.lookup]
  have hlook2 : Env.lookup sliceForWitnessState.env 2 =
      some ⟨2, .scalar (.int false 64 4), .const⟩ := by
    simp [sliceForWitnessState, sliceForWitnessEnv, Env.lookup]
  have hiter : runTask sliceForProgram ExternOracle.never 255
      (.expr sliceForWitnessState sfIter) =
      .ev (.ok (.slice sciDesc Ty.u8) sliceForWitnessState) := by
    rw [show (255 : Nat) = 250 + 5 by omega]
    exact sf_runTask_expr_sfIter_ok sliceForProgram ExternOracle.never 250
      sliceForWitnessState sciDesc sciDesc 0 4 hlook0 hlook1 hlook2 hsub
  have hlook3 : Env.lookup stEntry.env 3 =
      some ⟨3, .slice digDesc Ty.u8, .const⟩ := by
    simp [stEntry, tail, Env.lookup, digDesc]
  have hloop := sf_sliceFor_loop_aux sliceForProgram ExternOracle.never
    sciDesc digDesc sliceForInitialHeap stEntry hlook3 (by decide)
    sciDesc.length 0 0 255 sliceForInitialHeap
    [UInt8.ofNat 0x31, UInt8.ofNat 0x2E,
     UInt8.ofNat 0x32, UInt8.ofNat 0x35]
    (by omega) (by omega) sf_initial_sliceBytes rfl
    (by have hl : sciDesc.length = 4 := rfl; omega)
    (by have hl : sciDesc.length = 4 := rfl; omega)
  have hloopW := hloop
  rw [hstate] at hloopW
  rw [sf_model_success] at hloopW
  simp only at hloopW
  have hstep := runTask_stmt_sliceFor_eval sliceForProgram ExternOracle.never
    255 sliceForWitnessState sliceForWitnessState sfSp sfIter 6 sfBody
    (.slice sciDesc Ty.u8) hiter
  simp only [sf_elemCount_u8 sciDesc] at hstep
  rw [hloopW] at hstep
  have hstateEq :
      sfLoopState stEntry
          (((sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31)).setByte 1 1
            (UInt8.ofNat 0x32)).setByte 1 2 (UInt8.ofNat 0x35)) 3 =
        sfLoopState stEntry hSuccess 3 := rfl
  rw [hstateEq] at hstep
  refine ⟨sfLoopState stEntry hSuccess 3, ?_, ?_, ?_, ?_⟩
  · simpa [sliceForLoopStmt, sfIter, sfBody, sfIteStmt,
      sfStoreAssignStmt, sfStoreStmt, sfTailStmt, sfIncStmt,
      sfSkipStmt, sfCond, sfAddE] using hstep
  · simp [sfLoopState, stEntry, tail, Env.lookup]
  · simp [sfLoopState, Env.lookup]
  · change ((sfLoopState stEntry hSuccess 3).heap.lookup 1).map
        (fun a => (a.bytes 0, a.bytes 1, a.bytes 2, a.bytes 3)) =
      some (UInt8.ofNat 0x31, UInt8.ofNat 0x32,
            UInt8.ofNat 0x35, UInt8.ofNat 0xAA)
    rw [show (sfLoopState stEntry hSuccess 3).heap = hSuccess from rfl]
    rw [show hSuccess =
        ((sliceForInitialHeap.setByte 1 0 (UInt8.ofNat 0x31)).setByte 1 1
          (UInt8.ofNat 0x32)).setByte 1 2 (UInt8.ofNat 0x35) from rfl]
    rw [sf_h3_eq]
    simp [Heap.lookup, Heap.setAlloc, Heap.empty, sliceForSuccessDigitsAlloc]

theorem witness_sliceFor_break_normal :
    ∃ st',
      runTask sliceForProgram ExternOracle.never 256
        (.stmt sliceForBranchEntry
          (.sliceFor sfSp sliceForRangeExpr 6
            (.seq sfSp
              (.assign sfSp 5 (.intLit sfSp Ty.usize 7))
              (.brk sfSp)))) =
        .ex (.normal st') ∧
      Env.lookup st'.env 6 = none ∧
      Env.lookup st'.env 5 =
        some ⟨5, .scalar (.int false 64 7), .var⟩ := by
  let tail : Env :=
    [⟨0, sliceForSciVal, .const⟩,
     ⟨1, .scalar (.int false 64 0), .const⟩,
     ⟨2, .scalar (.int false 64 4), .const⟩,
     ⟨3, sliceForDigitsVal, .const⟩,
     ⟨4, .scalar (.int false 64 0), .const⟩]
  let vVal : Val := .scalar (.int false 8 (UInt8.ofNat 0x31).toNat)
  let val7 : Val := .scalar (.int false 64 7)
  let envAfter : Env :=
    ⟨6, vVal, .const⟩ :: ⟨5, val7, .var⟩ :: tail
  let stAssigned : State :=
    { sfBranchBodyState with env := envAfter }
  let stFinal : State :=
    { sliceForBranchEntry with
        env := ⟨5, val7, .var⟩ :: tail }
  have hval7 : Val.ofIntAt? Ty.usize 7 = some val7 :=
    sf_ofIntAt_usize 7 (by decide)
  have hrhs7 : runTask sliceForProgram ExternOracle.never 252
      (.expr sfBranchBodyState (.intLit sfSp Ty.usize 7)) =
      .ev (.ok val7 sfBranchBodyState) := by
    rw [show (252 : Nat) = 251 + 1 by omega]
    exact runTask_expr_intLit sliceForProgram ExternOracle.never 251
      sfBranchBodyState sfSp Ty.usize 7 val7 hval7
  have hassign7 : Env.assign? sfBranchBodyState.env 5 val7 =
      .ok envAfter := by
    simp [sfBranchBodyState, sliceForBranchEntry, sliceForWitnessEnv,
      envAfter, tail, vVal, val7, Env.assign?]
  have hassignStmt : runTask sliceForProgram ExternOracle.never 253
      (.stmt sfBranchBodyState
        (.assign sfSp 5 (.intLit sfSp Ty.usize 7))) =
      .ex (.normal stAssigned) := by
    rw [show (253 : Nat) = 252 + 1 by omega]
    exact sf_runTask_stmt_assign sliceForProgram ExternOracle.never 252
      sfBranchBodyState sfSp 5 (.intLit sfSp Ty.usize 7) val7
      sfBranchBodyState envAfter hrhs7 hassign7
  have hbrk : runTask sliceForProgram ExternOracle.never 253
      (.stmt stAssigned (.brk sfSp)) = .ex (.broke stAssigned) := by
    rw [show (253 : Nat) = 252 + 1 by omega]
    exact sf_runTask_stmt_brk sliceForProgram ExternOracle.never 252
      stAssigned sfSp
  have hbody : runTask sliceForProgram ExternOracle.never 254
      (.stmt sfBranchBodyState
        (.seq sfSp (.assign sfSp 5 (.intLit sfSp Ty.usize 7))
          (.brk sfSp))) =
      .ex (.broke stAssigned) := by
    rw [show (254 : Nat) = 253 + 1 by omega]
    exact sf_runTask_stmt_seq sliceForProgram ExternOracle.never 253
      sfBranchBodyState sfSp
      (.assign sfSp 5 (.intLit sfSp Ty.usize 7)) (.brk sfSp)
      stAssigned (.ex (.broke stAssigned)) hassignStmt hbrk
  have hstep := sf_branch_stmt_to_body
    (.seq sfSp (.assign sfSp 5 (.intLit sfSp Ty.usize 7)) (.brk sfSp))
  rw [hbody] at hstep
  simp only [TaskRes.asExit] at hstep
  have hdrop : ({ stAssigned with env := Env.drop stAssigned.env 6 } : State) =
      stFinal := by
    simp [stAssigned, sfBranchBodyState, envAfter, sliceForBranchEntry,
      sliceForWitnessEnv, tail, vVal, val7, stFinal, Env.drop]
  have hstepFinal := hstep
  rw [hdrop] at hstepFinal
  refine ⟨stFinal, hstepFinal, ?_, ?_⟩
  · simp [stFinal, tail, Env.lookup]
  · simp [stFinal, tail, Env.lookup, val7]

theorem witness_sliceFor_return_propagates :
    ∃ st',
      runTask sliceForProgram ExternOracle.never 256
        (.stmt sliceForBranchEntry
          (.sliceFor sfSp sliceForRangeExpr 6
            (.seq sfSp
              (.assign sfSp 5 (.intLit sfSp Ty.usize 9))
              (.ret sfSp (.local sfSp 5 Ty.usize))))) =
        .ex (.returned (.scalar (.int false 64 9)) st') ∧
      Env.lookup st'.env 6 = none := by
  let tail : Env :=
    [⟨0, sliceForSciVal, .const⟩,
     ⟨1, .scalar (.int false 64 0), .const⟩,
     ⟨2, .scalar (.int false 64 4), .const⟩,
     ⟨3, sliceForDigitsVal, .const⟩,
     ⟨4, .scalar (.int false 64 0), .const⟩]
  let vVal : Val := .scalar (.int false 8 (UInt8.ofNat 0x31).toNat)
  let val9 : Val := .scalar (.int false 64 9)
  let envAfter : Env :=
    ⟨6, vVal, .const⟩ :: ⟨5, val9, .var⟩ :: tail
  let stAssigned : State :=
    { sfBranchBodyState with env := envAfter }
  let stFinal : State :=
    { sliceForBranchEntry with
        env := ⟨5, val9, .var⟩ :: tail }
  have hval9 : Val.ofIntAt? Ty.usize 9 = some val9 :=
    sf_ofIntAt_usize 9 (by decide)
  have hrhs9 : runTask sliceForProgram ExternOracle.never 252
      (.expr sfBranchBodyState (.intLit sfSp Ty.usize 9)) =
      .ev (.ok val9 sfBranchBodyState) := by
    rw [show (252 : Nat) = 251 + 1 by omega]
    exact runTask_expr_intLit sliceForProgram ExternOracle.never 251
      sfBranchBodyState sfSp Ty.usize 9 val9 hval9
  have hassign9 : Env.assign? sfBranchBodyState.env 5 val9 =
      .ok envAfter := by
    simp [sfBranchBodyState, sliceForBranchEntry, sliceForWitnessEnv,
      envAfter, tail, vVal, val9, Env.assign?]
  have hassignStmt : runTask sliceForProgram ExternOracle.never 253
      (.stmt sfBranchBodyState
        (.assign sfSp 5 (.intLit sfSp Ty.usize 9))) =
      .ex (.normal stAssigned) := by
    rw [show (253 : Nat) = 252 + 1 by omega]
    exact sf_runTask_stmt_assign sliceForProgram ExternOracle.never 252
      sfBranchBodyState sfSp 5 (.intLit sfSp Ty.usize 9) val9
      sfBranchBodyState envAfter hrhs9 hassign9
  have hlook5 : Env.lookup stAssigned.env 5 =
      some ⟨5, val9, .var⟩ := by
    simp [stAssigned, envAfter, vVal, val9, Env.lookup]
  have hlocal5 : runTask sliceForProgram ExternOracle.never 252
      (.expr stAssigned (.local sfSp 5 Ty.usize)) =
      .ev (.ok val9 stAssigned) := by
    rw [show (252 : Nat) = 251 + 1 by omega]
    exact runTask_expr_local sliceForProgram ExternOracle.never 251
      stAssigned sfSp 5 Ty.usize ⟨5, val9, .var⟩ hlook5
  have hret : runTask sliceForProgram ExternOracle.never 253
      (.stmt stAssigned (.ret sfSp (.local sfSp 5 Ty.usize))) =
      .ex (.returned val9 stAssigned) :=
    runTask_stmt_ret sliceForProgram ExternOracle.never 252 stAssigned sfSp
      (.local sfSp 5 Ty.usize) val9 stAssigned hlocal5
  have hbody : runTask sliceForProgram ExternOracle.never 254
      (.stmt sfBranchBodyState
        (.seq sfSp (.assign sfSp 5 (.intLit sfSp Ty.usize 9))
          (.ret sfSp (.local sfSp 5 Ty.usize)))) =
      .ex (.returned val9 stAssigned) := by
    rw [show (254 : Nat) = 253 + 1 by omega]
    exact sf_runTask_stmt_seq sliceForProgram ExternOracle.never 253
      sfBranchBodyState sfSp
      (.assign sfSp 5 (.intLit sfSp Ty.usize 9))
      (.ret sfSp (.local sfSp 5 Ty.usize))
      stAssigned (.ex (.returned val9 stAssigned)) hassignStmt hret
  have hstep := sf_branch_stmt_to_body
    (.seq sfSp (.assign sfSp 5 (.intLit sfSp Ty.usize 9))
      (.ret sfSp (.local sfSp 5 Ty.usize)))
  rw [hbody] at hstep
  simp only [TaskRes.asExit] at hstep
  have hdrop : ({ stAssigned with env := Env.drop stAssigned.env 6 } : State) =
      stFinal := by
    simp [stAssigned, sfBranchBodyState, envAfter, sliceForBranchEntry,
      sliceForWitnessEnv, tail, vVal, val9, stFinal, Env.drop]
  have hstepFinal := hstep
  rw [hdrop] at hstepFinal
  refine ⟨stFinal, hstepFinal, ?_⟩
  simp [stFinal, tail, Env.lookup]

theorem witness_sliceFor_error_propagates :
    ∃ st',
      runTask sliceForProgram ExternOracle.never 256
        (.stmt sliceForBranchEntry
          (.sliceFor sfSp sliceForRangeExpr 6
            (.tryStmt sfSp
              (.errLit sfSp (.errorUnion [0] .unit) 0)
              7 (.skip sfSp)))) =
        .ex (.errored 0 st') ∧
      Env.lookup st'.env 6 = none ∧
      Env.lookup st'.env 5 =
        some ⟨5, .scalar (.int false 64 0), .var⟩ := by
  have herrLit : runTask sliceForProgram ExternOracle.never 253
      (.expr sfBranchBodyState
        (.errLit sfSp (.errorUnion [0] .unit) 0)) =
      .ev (.ok (.err (.errorUnion [0] .unit) 0) sfBranchBodyState) := by
    rw [show (253 : Nat) = 252 + 1 by omega]
    exact sf_runTask_expr_errLit sliceForProgram ExternOracle.never 252
      sfBranchBodyState sfSp (.errorUnion [0] .unit) 0
  have htry : runTask sliceForProgram ExternOracle.never 254
      (.stmt sfBranchBodyState
        (.tryStmt sfSp (.errLit sfSp (.errorUnion [0] .unit) 0)
          7 (.skip sfSp))) =
      .ex (.errored 0 sfBranchBodyState) := by
    rw [show (254 : Nat) = 253 + 1 by omega]
    exact sf_runTask_stmt_tryStmt_err sliceForProgram ExternOracle.never 253
      sfBranchBodyState sfSp (.errLit sfSp (.errorUnion [0] .unit) 0)
      7 (.skip sfSp) (.errorUnion [0] .unit) 0 sfBranchBodyState herrLit
  have hstep := sf_branch_stmt_to_body
    (.tryStmt sfSp (.errLit sfSp (.errorUnion [0] .unit) 0)
      7 (.skip sfSp))
  rw [htry] at hstep
  simp only [TaskRes.asExit] at hstep
  have hdrop :
      ({ sfBranchBodyState with
          env := Env.drop sfBranchBodyState.env 6 } : State) =
        sliceForBranchEntry := by
    simp [sfBranchBodyState, sliceForBranchEntry, Env.drop]
  have hstepFinal := hstep
  rw [hdrop] at hstepFinal
  refine ⟨sliceForBranchEntry, hstepFinal, ?_, ?_⟩
  · simp [sliceForBranchEntry, sliceForWitnessEnv, Env.lookup]
  · simp [sliceForBranchEntry, sliceForWitnessEnv, Env.lookup]

#print axioms sliceForPins_count
#print axioms sliceForPins_digests
#print axioms runTask_stmt_sliceFor_eval
#print axioms runTask_sliceFor_succ
#print axioms sliceFor_program_wf
#print axioms witness_sliceFor_nonSlice_wf_false
#print axioms sliceFor_program_denotation_general
#print axioms sliceFor_program_bounds_fault
#print axioms sliceFor_program_denotation_success
#print axioms sliceFor_program_denotation_fault
#print axioms witness_sliceFor_empty
#print axioms witness_sliceFor_scope_drop_and_mutation
#print axioms witness_sliceFor_break_normal
#print axioms witness_sliceFor_return_propagates
#print axioms witness_sliceFor_error_propagates

end Zjson.Theory.ZigSubset.SourceClosure
