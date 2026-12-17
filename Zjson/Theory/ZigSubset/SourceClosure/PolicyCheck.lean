/-
Source denotation of the shipped `Parser.policyCheck` slice: the early return
on a high-byte-free body, the two `u64` out-parameters `nc` and `sur` lowered to
allocated pointer locals passed to `llzig_body_scan`, and the refusal through
`Parser.fail` at `body_start + nc.*` when the scan reports a noncharacter.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ErrorFlow
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.ExternDecls
import Zjson.ParserProof.StringBytes.PolicyScan

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc SliceDesc)
open Zjson.Semantics.Model
open Zjson.ParserProof.StringBytes

/-! ## Source model and program pieces -/

def policyCheckBody (pbytes : Nat → UInt8) (body_start close : Nat) : List Nat :=
  (List.range (close - body_start)).map (fun k => (pbytes (body_start + k)).toNat)

def policyCellAlloc (v : Nat) : Alloc := writeAllocNat (Alloc.empty 8) v 8

def policyCellPtr (id : Nat) : PtrDesc :=
  { alloc := id, offset := 0, elem := .u64, isConst := false, many := false }

def policyCheckStartState (pbytes : Nat → UInt8) (n i0 : Nat) : State :=
  { initialState with heap := parserDocHeap pbytes n i0, nextAlloc := 2 }

def policyCheckPreScanHeap (pbytes : Nat → UInt8) (n i0 : Nat) : Heap :=
  ((parserDocHeap pbytes n i0).setAlloc 2 (policyCellAlloc 0)).setAlloc 3
    (policyCellAlloc 0)

def policyCheckPostScanHeap (pbytes : Nat → UInt8) (n i0 : Nat) (s : TwScan) : Heap :=
  parserHeapWrite (parserHeapWrite (policyCheckPreScanHeap pbytes n i0) 2 0 s.nc 8)
    3 0 s.sur 8

def policyCheckFailHeap (pbytes : Nat → UInt8) (n i0 body_start : Nat)
    (s : TwScan) : Heap :=
  parserHeapWrite
    (parserHeapWrite
      (parserHeapWrite (policyCheckPostScanHeap pbytes n i0 s) 0 40 16 4)
      0 48 (body_start + s.nc) 8)
    0 56 0 1

private abbrev pcS : Span := scSpan
private def pcDocTy : Ty := .manyPtr true Ty.u8
private def pcSelfTy : Ty := parserPtrTy
private def pcNcPtrTy : Ty := .ptr false Ty.u64
private def pcSurPtrTy : Ty := .ptr false Ty.u64
private def pcSelfE : Expr := .local pcS 0 pcSelfTy
private def pcBodyStartLoc : Expr := .local pcS 1 Ty.u64
private def pcCloseLoc : Expr := .local pcS 2 Ty.u64
private def pcBodyHighLoc : Expr := .local pcS 3 .bool
private def pcNcPtrE : Expr := .local pcS 4 pcNcPtrTy
private def pcSurPtrE : Expr := .local pcS 5 pcSurPtrTy
private def pcFoundLoc : Expr := .local pcS 6 Ty.cUint
private def pcUnitLit : Expr := .unitLit pcS
private def pcSkip : Stmt := .skip pcS
private def pcRetUnit : Stmt := .ret pcS pcUnitLit
private def pcNotHigh : Expr := .unop pcS .bool .not pcBodyHighLoc
private def pcNcInit : Expr :=
  .addrOf pcS pcNcPtrTy (.intLit pcS Ty.u64 0)
private def pcSurInit : Expr :=
  .addrOf pcS pcSurPtrTy (.intLit pcS Ty.u64 0)
private def pcNcRead : Expr := .deref pcS Ty.u64 pcNcPtrE
private def pcDocE : Expr := .field pcS pcDocTy pcSelfE "doc"
private def pcExternCall : Expr :=
  .callExtern pcS 1000 Ty.cUint
    [.binop pcS pcDocTy .add pcDocE
        (.cast pcS .ascribe Ty.usize
          (.cast pcS .intCast Ty.usize pcBodyStartLoc)),
     .binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc,
     pcNcPtrE,
     pcSurPtrE]
private def pcCondFail : Expr :=
  .binop pcS .bool .ne
    (.binop pcS Ty.cUint .bitAnd pcFoundLoc
      (.comptimeConst pcS Ty.cUint "body_noncharacter"))
    (.intLit pcS Ty.cUint 0)
private def pcFailRet : Stmt :=
  .ret pcS
    (.call pcS 0 scanErrorTy
      [pcSelfE,
       .comptimeConst pcS Ty.cInt "reason_noncharacter",
       .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead])
private def pcFailIte : Stmt :=
  .ite pcS pcCondFail pcFailRet pcSkip
private def pcAfterExtern : Stmt := .seq pcS pcFailIte pcSkip
private def pcDecl6 : Stmt :=
  .decl pcS .const 6 Ty.cUint pcExternCall pcAfterExtern
private def pcDecl5 : Stmt :=
  .decl pcS .var 5 pcSurPtrTy pcSurInit pcDecl6
private def pcDecl4 : Stmt :=
  .decl pcS .var 4 pcNcPtrTy pcNcInit pcDecl5
private def pcEarlyIte : Stmt :=
  .ite pcS pcNotHigh pcRetUnit pcSkip
private def pcEarlySeq : Stmt := .seq pcS pcEarlyIte pcDecl4

private theorem pcFunc_body_eq : policyCheckFunc.body = pcEarlySeq := rfl

private theorem pcFunc_params_eq :
    policyCheckFunc.params =
      [⟨pcS, 0, parserPtrTy⟩, ⟨pcS, 1, Ty.u64⟩,
       ⟨pcS, 2, Ty.u64⟩, ⟨pcS, 3, .bool⟩] := rfl

private theorem pcFunc_ret_eq : policyCheckFunc.ret = scanErrorTy := rfl

/-! ## Heap helpers -/

private theorem parserHeapWrite_lookup_of_ne (h : Heap) (id id' : Nat)
    (base v n : Nat) (hne : id' ≠ id) :
    (parserHeapWrite h id base v n).lookup id' = h.lookup id' := by
  unfold parserHeapWrite
  cases hlook : h.lookup id with
  | none => rfl
  | some a =>
      simp [Heap.setAlloc, Heap.lookup, hne]

private theorem parserHeapWrite_lookup_self (h : Heap) (id base v n : Nat)
    (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (parserHeapWrite h id base v n).lookup id = some a' ∧
      a'.extent = a.extent ∧
      (∀ j, j < n → a'.bytes (base + j) =
        UInt8.ofNat (Nat.shiftRight v (8 * j))) ∧
      (∀ j, j < n → a'.init (base + j) = true) := by
  let a' : Alloc :=
    { a with
      bytes := fun j =>
        if j < base + n ∧ base ≤ j then
          UInt8.ofNat (Nat.shiftRight v (8 * (j - base)))
        else a.bytes j
      init := fun j =>
        if j < base + n ∧ base ≤ j then true else a.init j }
  refine ⟨a', ?_, rfl, ?_, ?_⟩
  · have hlook' : h.allocs id = some a := hlook
    simp [parserHeapWrite, hlook', a', Heap.setAlloc, Heap.lookup]
  · intro j hj
    have hlt : base + j < base + n := by omega
    have hle : base ≤ base + j := Nat.le_add_right base j
    have hsub : base + j - base = j := by omega
    simp [a', hlt, hle, hsub]
  · intro j hj
    have hlt : base + j < base + n := by omega
    have hle : base ≤ base + j := Nat.le_add_right base j
    simp [a', hlt, hle]

private theorem policyCheckPreScanHeap_lookup0 (pbytes : Nat → UInt8)
    (n i0 : Nat) :
    (policyCheckPreScanHeap pbytes n i0).lookup 0 =
      some (parserDocAlloc pbytes n i0) := by
  simp [policyCheckPreScanHeap, parserDocHeap, Heap.setAlloc, Heap.lookup,
    Heap.empty]

private theorem policyCheckPreScanHeap_lookup2 (pbytes : Nat → UInt8)
    (n i0 : Nat) :
    (policyCheckPreScanHeap pbytes n i0).lookup 2 =
      some (policyCellAlloc 0) := by
  simp [policyCheckPreScanHeap, Heap.setAlloc, Heap.lookup]

private theorem policyCheckPostScanHeap_lookup0 (pbytes : Nat → UInt8)
    (n i0 : Nat) (s : TwScan) :
    (policyCheckPostScanHeap pbytes n i0 s).lookup 0 =
      some (parserDocAlloc pbytes n i0) := by
  let pre := policyCheckPreScanHeap pbytes n i0
  let h1 := parserHeapWrite pre 2 0 s.nc 8
  have h2 : (policyCheckPostScanHeap pbytes n i0 s).lookup 0 = h1.lookup 0 :=
    parserHeapWrite_lookup_of_ne h1 3 0 0 s.sur 8 (by decide)
  have h1l : h1.lookup 0 = pre.lookup 0 :=
    parserHeapWrite_lookup_of_ne pre 2 0 0 s.nc 8 (by decide)
  rw [h2, h1l]
  exact policyCheckPreScanHeap_lookup0 pbytes n i0

private theorem policyCheckPostScanHeap_lookup2 (pbytes : Nat → UInt8)
    (n i0 : Nat) (s : TwScan) :
    ∃ a, (policyCheckPostScanHeap pbytes n i0 s).lookup 2 = some a ∧
      a.extent = 8 ∧
      (∀ j, j < 8 → a.bytes j =
        UInt8.ofNat (Nat.shiftRight s.nc (8 * j))) ∧
      (∀ j, j < 8 → a.init j = true) := by
  let pre := policyCheckPreScanHeap pbytes n i0
  let h1 := parserHeapWrite pre 2 0 s.nc 8
  obtain ⟨a1, hlook1, hext1, hbytes1, hinit1⟩ :=
    parserHeapWrite_lookup_self pre 2 0 s.nc 8 (policyCellAlloc 0)
      (policyCheckPreScanHeap_lookup2 pbytes n i0)
  have hpost : (policyCheckPostScanHeap pbytes n i0 s).lookup 2 =
      h1.lookup 2 :=
    parserHeapWrite_lookup_of_ne h1 3 2 0 s.sur 8 (by decide)
  refine ⟨a1, ?_, hext1, ?_, ?_⟩
  · rw [hpost]
    exact hlook1
  · intro j hj
    simpa [Nat.zero_add] using hbytes1 j hj
  · intro j hj
    simpa [Nat.zero_add] using hinit1 j hj

/-! ## Byte assembly and cell read -/

private theorem bytesNat_of_shiftBytes (a : Alloc) (base v : Nat) :
    ∀ n, (∀ j, j < n → a.bytes (base + j) =
        UInt8.ofNat (Nat.shiftRight v (8 * j))) →
      Ptr.bytesNat a base n = v % 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp [Ptr.bytesNat, Nat.mod_one]
  | succ n ih =>
      intro hb
      simp only [Ptr.bytesNat]
      rw [hb n (Nat.lt_succ_self n)]
      rw [ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))]
      simp only [UInt8.toNat_ofNat']
      rw [show Nat.shiftRight v (8 * n) = v / 2 ^ (8 * n) from
        Nat.shiftRight_eq_div_pow v (8 * n)]
      simp only [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rw [Nat.pow_mul, Nat.pow_mul]
      have hstep := Nat.mod_pow_succ (x := v) (b := 2 ^ 8) (k := n)
      rw [hstep]
      ac_rfl

private theorem policyCheckPostScanHeap_readCell2 (pbytes : Nat → UInt8)
    (n i0 : Nat) (s : TwScan) (hnc : s.nc < 2 ^ 64) :
    PtrOps.readVal? (policyCellPtr 2) Ty.u64
        (policyCheckPostScanHeap pbytes n i0 s) 0 =
      .ok (.scalar (.int false 64 s.nc)) := by
  obtain ⟨a, hlook, hext, hbytes, hinit⟩ :=
    policyCheckPostScanHeap_lookup2 pbytes n i0 s
  have hbound : (0 : Nat) + 8 ≤ a.extent := by omega
  have hreadable : ∀ j, j < a.extent → a.readable j = true := by
    intro j hj
    have hj8 : j < 8 := by omega
    simp [Alloc.readable, Alloc.inBounds, hj, hinit j hj8]
  have huninit : Ptr.uninit? a 0 8 = none :=
    uninit?_none_of_readable a hreadable 0 8 (by omega)
  have hbytesNat : Ptr.bytesNat a 0 8 = s.nc := by
    have hb : ∀ j, j < 8 → a.bytes (0 + j) =
        UInt8.ofNat (Nat.shiftRight s.nc (8 * j)) := fun j hj => by
      simpa [Nat.zero_add] using hbytes j hj
    have h := bytesNat_of_shiftBytes a 0 s.nc 8 hb
    rw [h]
    exact Nat.mod_eq_of_lt hnc
  have hval := readVal_u64_at (policyCheckPostScanHeap pbytes n i0 s) 2 0 s.nc a
    false hlook hbound huninit hbytesNat hnc
  simpa [policyCellPtr] using hval

private theorem policyCheckPreScan_docField_read (pbytes : Nat → UInt8)
    (n i0 : Nat) :
    readPtrField? policyCheckProgram parserPtr parserTy "doc"
        (policyCheckPreScanHeap pbytes n i0) = .ok docVal := by
  have h := readPtrField_docPtr_at policyCheckProgram parserPtr "Parser"
    parserFieldTypes parserLayoutEntry "doc" (policyCheckPreScanHeap pbytes n i0)
    (parserDocAlloc pbytes n i0) 0
    (parserLayout_lookup policyCheckProgram rfl)
    (by simp [parserFieldTypes, lookupPair?])
    (by simp [parserLayoutEntry, lookupPair?])
    (by simp [parserLayoutEntry])
    (policyCheckPreScanHeap_lookup0 pbytes n i0)
    (by simp [parserPtr, parserDocAlloc])
    (parserDocAlloc_uninit pbytes n i0 0 8 (by decide))
    (parserDocAlloc_bytesNat_doc pbytes n i0)
  rwa [parserTy_eq_fields]

/-! ## Evaluation helpers -/

private theorem evalBin_add_manyPtr_doc (n : Nat) (hn : n < 2 ^ 64) :
    evalBin .add (.manyPtr docPtrDesc Ty.u8) (.scalar (.int false 64 n)) =
      .ok (.manyPtr { docPtrDesc with offset := n } Ty.u8) := by
  have hle : n ≤ SliceDesc.maxUsize := by
    simp [SliceDesc.maxUsize]; omega
  have hadd : PtrOps.add? docPtrDesc n =
      some { docPtrDesc with offset := n } := by
    simp [PtrOps.add?, docPtrDesc, hle]
  have hcore : (Zjson.Core.Ty.u8).bytes = 1 := rfl
  have hsz : Ty.u8.byteSize? = some 1 := rfl
  have hok : Ty.elemAddOK Ty.u8 = true := rfl
  have heel : docPtrDesc.elem.bytes = 1 := rfl
  simp [evalBin, hok, hsz, heel, hadd]

private theorem evalBin_sub_u64 (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 64) :
    evalBin .sub (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a - b))) := by
  have hlt : a - b < 2 ^ 64 := by omega
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hle, hlt]

private theorem evalBin_bitAnd_u32 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem sc_evalBin_ne_int (w x y : Nat) :
    evalBin .ne (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x ≠ y)))) := by
  have heq := sc_val_int_eq_decide w x y
  have hbeq : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
    have hbne : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
        !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
    rw [hbne, heq]
    by_cases h : x = y
    · simp [h]
    · simp [h]
  simp [evalBin, hbeq]

private theorem evalCast_ascribe_u64 (v : Nat) (hv : v < 2 ^ 64) :
    evalCast .ascribe Ty.usize (.scalar (.int false 64 v)) =
      .ok (.scalar (.int false 64 v)) := by
  simp [evalCast, hv]

private theorem flags_bit0_eq_nonchar (s : TwScan) :
    decide ((s.flags &&& 1) ≠ 0) = s.nonchar := by
  cases s with
  | mk nonchar surrogate nc sur =>
      cases nonchar <;> cases surrogate <;> simp [TwScan.flags]

private theorem twFlags_mod2_of_nonchar {s : TwScan} (hnc : s.nonchar = true) :
    s.flags % 2 = 1 := by
  cases s with
  | mk nonchar surrogate nc sur =>
      simp [TwScan.flags] at hnc ⊢
      cases surrogate <;> simp [hnc]

private theorem sc_expr_unitLit (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) :
    runTask p o F (.expr st (.unitLit scSpan)) =
      .ev (.ok (.scalar .unit) st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]

private theorem sc_expr_callExtern (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (st1 : State) (v : Val) (h' : Heap)
    (hargs : runTask p o (F - 1) (.args st args) = .evArgs (.ok vs st1))
    (hcall : o.call fid vs st1.heap = some (.ok (v, h'))) :
    runTask p o F (.expr st (.callExtern scSpan fid ty args)) =
      .ev (.ok v { st1 with heap := h' }) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, hargs, hcall]

private theorem sc_expr_deref (p : Program) (o : ExternOracle) (F : Nat)
    (hF : 1 ≤ F) (st : State) (ty : Ty) (a : Expr) (d : PtrDesc)
    (elem : Ty) (v : Val)
    (ha : runTask p o (F - 1) (.expr st a) =
      .ev (.ok (.singlePtr d elem) st))
    (hv : liftAccessExcept (PtrOps.readElem? d elem st.heap) = .ok v) :
    runTask p o F (.expr st (.deref scSpan ty a)) =
      .ev (.ok v st) := by
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hv]

private theorem sc_expr_addrOf_u64_zero (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 2 ≤ F) (st : State) :
    runTask p o F
        (.expr st (.addrOf scSpan (.ptr false Ty.u64)
          (.intLit scSpan Ty.u64 0))) =
      .ev (.ok (.singlePtr (policyCellPtr st.nextAlloc) Ty.u64)
        { st with heap := st.heap.setAlloc st.nextAlloc (policyCellAlloc 0),
                  nextAlloc := st.nextAlloc + 1 }) := by
  have hof : Val.ofIntAt? Ty.u64 0 =
      some (.scalar (.int false 64 0)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  have hlit : runTask p o (F - 1)
      (.expr st (.intLit scSpan Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) :=
    sc_expr_intLit p o (F - 1) (by omega) st Ty.u64 0 _ hof
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hlit, Expr.ty, Val.asNat?, Ty.u64,
    Ty.byteSize?, Ty.toCoreTy?, policyCellAlloc, policyCellPtr]

private theorem sc_call_normal_errorUnion_unit (p : Program) (o : ExternOracle)
    (F : Nat) (hF : 1 ≤ F) (fid : Nat) (args : List Val) (st : State)
    (f : Func) (errs : ErrorSet) (st' : State)
    (hfunc : p.func? fid = some f)
    (hlen : args.length = f.params.length)
    (hret : f.ret = .errorUnion errs .unit)
    (hbody : runTask p o (F - 1)
        (.stmt { st with env := Env.ofParams f.params args, defers := [] }
          (Stmt.block f.span f.body)) = .ex (.normal st')) :
    runTask p o F (.call fid args st) =
      .run (.ok (.ok f.ret (.scalar .unit))
        { st' with env := st.env, defers := st.defers }) := by
  have hne : (Ty.errorUnion errs .unit == Ty.unit) = false := by
    cases hb : (Ty.errorUnion errs .unit == Ty.unit) with
    | false => rfl
    | true =>
        have he := Ty.eq_sound hb
        cases he
  rw [show F = (F - 1) + 1 by omega, runTask.eq_def]
  simp [hfunc, hlen, hret, hne, TaskRes.asExit, hbody]

/-! ## Refusal writer and the shared `Parser.fail` call -/

private theorem pc_phw_lookup_some (h : Heap) (id : Nat)
    (base v n : Nat) (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (parserHeapWrite h id base v n).lookup id = some a' ∧
      a'.extent = a.extent := by
  obtain ⟨a', hlook', hext, _, _⟩ :=
    parserHeapWrite_lookup_self h id base v n a hlook
  exact ⟨a', hlook', hext⟩

private theorem pc_writeVal_cInt (h : Heap) (base val : Nat) (a : Alloc)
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
  rw [ite_eq_left hmax]
  simp only [hcore, ite_true]
  have hwrite :
      Ptr.write?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h 0 base val 4 0) := by
    simp [Ptr.write?, hfault, hcore]
  rw [hwrite]
  rw [Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq h 0 a hlook base val 4 0
    (by omega)]
  simp [parserHeapWrite, hlook]

private theorem pc_writeVal_u64 (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u64, isConst := false,
          many := false }
        Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (parserHeapWrite h 0 base val 8) :=
  writeVal_u64_at h 0 base val a hlook hval hbound

private theorem pc_writeVal_bool (h : Heap) (base : Nat) (a : Alloc) (b : Bool)
    (hlook : h.lookup 0 = some a) (hbound : base + 1 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .bool, isConst := false,
          many := false }
        .bool h 0 (.scalar (.bool b)) =
      .ok (parserHeapWrite h 0 base (if b then 1 else 0) 1) := by
  have hbytes : Ty.bool.byteSize? = some 1 := rfl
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
        Bool.false_eq_true, ite_false, ite_true]
      have hwrite :
          Ptr.write?
            { alloc := 0, offset := base, elem := .bool, isConst := false,
              many := false } h 0 0 =
            .ok (Ptr.storeLoop h 0 base 0 1 0) := by
        simp [Ptr.write?, hfault, hcore]
      have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
        h 0 a hlook base 0 1 0 (by omega)
      have hloop' : Ptr.storeLoop h 0 base 0 1 0 =
          parserHeapWrite h 0 base 0 1 := by
        rw [hloop]
        simp [parserHeapWrite, hlook]
      rw [hwrite]
      simp [hloop']
  | true =>
      unfold PtrOps.writeVal?
      simp only [hbytes, Val.asNat?, Ty.maxValue?, hcore, ite_true]
      have hwrite :
          Ptr.write?
            { alloc := 0, offset := base, elem := .bool, isConst := false,
              many := false } h 0 1 =
            .ok (Ptr.storeLoop h 0 base 1 1 0) := by
        simp [Ptr.write?, hfault, hcore]
      have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
        h 0 a hlook base 1 1 0 (by omega)
      have hloop' : Ptr.storeLoop h 0 base 1 1 0 =
          parserHeapWrite h 0 base 1 1 := by
        rw [hloop]
        simp [parserHeapWrite, hlook]
      rw [hwrite]
      simp [hloop']

private theorem pc_storePtrField_refusal (p : Program) (h : Heap) (a : Alloc)
    (hlayout : p.layout = parserErrorLayout)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 72)
    (reason offset : Nat) (depth : Bool)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    storePtrField? p parserPtr parserTy "refusal"
        (.strct refusalTy
          [("reason", .scalar (.int true 32 reason)),
           ("offset", .scalar (.int false 64 offset)),
           ("depth", .scalar (.bool depth))]) h =
      .ok (parserHeapWrite
        (parserHeapWrite (parserHeapWrite h 0 40 reason 4) 0 48 offset 8)
        0 56 (if depth then 1 else 0) 1) := by
  have hbound1 : 40 + 4 ≤ a.extent := by omega
  have hw1 := pc_writeVal_cInt h 40 reason a hlook hr hbound1
  obtain ⟨a1, hlook1, hext1⟩ :=
    pc_phw_lookup_some h 0 40 reason 4 a hlook
  have hbound2 : 48 + 8 ≤ a1.extent := by omega
  have hw2 := pc_writeVal_u64 (parserHeapWrite h 0 40 reason 4) 48 offset
    a1 hlook1 ho hbound2
  obtain ⟨a2, hlook2, hext2⟩ :=
    pc_phw_lookup_some (parserHeapWrite h 0 40 reason 4) 0 48 offset 8 a1 hlook1
  have hbound3 : 56 + 1 ≤ a2.extent := by omega
  have hw3 := pc_writeVal_bool
    (parserHeapWrite (parserHeapWrite h 0 40 reason 4) 0 48 offset 8) 56
    a2 depth hlook2 hbound3
  simp [storePtrField?, writeStructFields?, hlayout, parserErrorLayout,
    parserLayoutEntry, refusalLayoutEntry, parserTy, refusalTy, parserPtr,
    LayoutTable.lookup, lookupPair?, Ty.toCoreTy?, Ty.byteSize?,
    Ty.cInt, Ty.u64, Val.field?, ty_beq_self,
    liftAccessExcept]
  rw [hw1]
  simp
  rw [hw2]
  simp
  rw [hw3]

private theorem pc_failCall_run (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc : p.func? 0 = some failFunc)
    (st : State) (a : Alloc)
    (hlook0 : st.heap.lookup 0 = some a) (hext : a.extent = 72)
    (reason offset : Nat) (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64)
    (F : Nat) (hF : 100 ≤ F) :
    runTask p o F
        (.call 0 [.singlePtr parserPtr parserTy,
          .scalar (.int true 32 reason),
          .scalar (.int false 64 offset)] st) =
      .run (.ok (.err scanErrorTy refusedCode)
        { st with heap := parserHeapWrite (parserHeapWrite (parserHeapWrite st.heap 0 40 reason 4) 0 48 offset 8) 0 56 0 1 }) := by
  let f : Func := failFunc
  let selfArg : Val := .singlePtr parserPtr parserTy
  let reasonArg : Val := .scalar (.int true 32 reason)
  let offsetArg : Val := .scalar (.int false 64 offset)
  let args : List Val := [selfArg, reasonArg, offsetArg]
  let entry : State :=
    { st with env := Env.ofParams f.params args, defers := [] }
  let depthVal : Val := .scalar (.bool false)
  let failHeap : Heap :=
    parserHeapWrite
      (parserHeapWrite
        (parserHeapWrite st.heap 0 40 reason 4) 0 48 offset 8)
      0 56 0 1
  let stStored : State := { entry with heap := failHeap }
  have hlookEnt0 : Env.lookup entry.env 0 = some ⟨0, selfArg, .const⟩ := by
    simp [entry, args, f, failFunc, Env.ofParams, selfArg, reasonArg,
      offsetArg, Env.lookup]
  have hlookEnt1 : Env.lookup entry.env 1 = some ⟨1, reasonArg, .const⟩ := by
    simp [entry, args, f, failFunc, Env.ofParams, selfArg, reasonArg,
      offsetArg, Env.lookup]
  have hlookEnt2 : Env.lookup entry.env 2 = some ⟨2, offsetArg, .const⟩ := by
    simp [entry, args, f, failFunc, Env.ofParams, selfArg, reasonArg,
      offsetArg, Env.lookup]
  have hbase : runTask p o (F - 4)
      (.expr entry (.local scSpan 0 parserPtrTy)) =
      .ev (.ok selfArg entry) := by
    have h := sc_expr_local p o (F - 4) (by omega) entry 0 parserPtrTy
      ⟨0, selfArg, .const⟩ hlookEnt0
    simpa [selfArg] using h
  have hReason : runTask p o (F - 6)
      (.expr entry (.local scSpan 1 Ty.cInt)) =
      .ev (.ok reasonArg entry) := by
    have h := sc_expr_local p o (F - 6) (by omega) entry 1 Ty.cInt
      ⟨1, reasonArg, .const⟩ hlookEnt1
    simpa [reasonArg] using h
  have hOffset : runTask p o (F - 7)
      (.expr entry (.local scSpan 2 Ty.u64)) =
      .ev (.ok offsetArg entry) := by
    have h := sc_expr_local p o (F - 7) (by omega) entry 2 Ty.u64
      ⟨2, offsetArg, .const⟩ hlookEnt2
    simpa [offsetArg] using h
  have hDepth : runTask p o (F - 8)
      (.expr entry (.boolLit scSpan false)) =
      .ev (.ok depthVal entry) := by
    have h := sc_expr_boolLit p o (F - 8) (by omega) entry false
    simpa [depthVal] using h
  have hNil : runTask p o (F - 8) (.args entry []) =
      .evArgs (.ok [] entry) :=
    sc_args_nil p o (F - 8) (by omega) entry
  have hArgsDepth : runTask p o (F - 7)
      (.args entry [.boolLit scSpan false]) =
      .evArgs (.ok [depthVal] entry) :=
    sc_args_cons p o (F - 7) (by omega) entry (.boolLit scSpan false) []
      depthVal entry [] entry
      (by
        have h' : runTask p o (F - 7 - 1)
            (.expr entry (.boolLit scSpan false)) =
            .ev (.ok depthVal entry) := by
          simpa [show F - 7 - 1 = F - 8 by omega] using hDepth
        exact h')
      (by
        have h' : runTask p o (F - 7 - 1) (.args entry []) =
            .evArgs (.ok [] entry) := by
          simpa [show F - 7 - 1 = F - 8 by omega] using hNil
        exact h')
  have hArgsOffset : runTask p o (F - 6)
      (.args entry [.local scSpan 2 Ty.u64, .boolLit scSpan false]) =
      .evArgs (.ok [offsetArg, depthVal] entry) :=
    sc_args_cons p o (F - 6) (by omega) entry (.local scSpan 2 Ty.u64)
      [.boolLit scSpan false] offsetArg entry [depthVal] entry
      (by
        have h' : runTask p o (F - 6 - 1)
            (.expr entry (.local scSpan 2 Ty.u64)) =
            .ev (.ok offsetArg entry) := by
          simpa [show F - 6 - 1 = F - 7 by omega, offsetArg] using hOffset
        exact h')
      (by
        have h' : runTask p o (F - 6 - 1)
            (.args entry [.boolLit scSpan false]) =
            .evArgs (.ok [depthVal] entry) := by
          simpa [show F - 6 - 1 = F - 7 by omega] using hArgsDepth
        exact h')
  have hArgsAll : runTask p o (F - 5)
      (.args entry
        [.local scSpan 1 Ty.cInt, .local scSpan 2 Ty.u64,
         .boolLit scSpan false]) =
      .evArgs (.ok [reasonArg, offsetArg, depthVal] entry) :=
    sc_args_cons p o (F - 5) (by omega) entry (.local scSpan 1 Ty.cInt)
      [.local scSpan 2 Ty.u64, .boolLit scSpan false] reasonArg entry
      [offsetArg, depthVal] entry
      (by
        have h' : runTask p o (F - 5 - 1)
            (.expr entry (.local scSpan 1 Ty.cInt)) =
            .ev (.ok reasonArg entry) := by
          simpa [show F - 5 - 1 = F - 6 by omega, reasonArg] using hReason
        exact h')
      (by
        have h' : runTask p o (F - 5 - 1)
            (.args entry [.local scSpan 2 Ty.u64, .boolLit scSpan false]) =
            .evArgs (.ok [offsetArg, depthVal] entry) := by
          simpa [show F - 5 - 1 = F - 6 by omega] using hArgsOffset
        exact h')
  let refusalVal : Val :=
    .strct refusalTy
      [("reason", reasonArg), ("offset", offsetArg), ("depth", depthVal)]
  have hStruct : runTask p o (F - 4)
      (.expr entry
        (.structLit scSpan refusalTy
          [("reason", .local scSpan 1 Ty.cInt),
           ("offset", .local scSpan 2 Ty.u64),
           ("depth", .boolLit scSpan false)])) =
      .ev (.ok refusalVal entry) := by
    have h := sc_expr_structLit p o (F - 4) (by omega) entry refusalTy
      [("reason", .local scSpan 1 Ty.cInt),
       ("offset", .local scSpan 2 Ty.u64),
       ("depth", .boolLit scSpan false)]
      [reasonArg, offsetArg, depthVal] entry
      (by
        have h' : runTask p o (F - 4 - 1)
            (.args entry
              [.local scSpan 1 Ty.cInt, .local scSpan 2 Ty.u64,
               .boolLit scSpan false]) =
            .evArgs (.ok [reasonArg, offsetArg, depthVal] entry) := by
          simpa [show F - 4 - 1 = F - 5 by omega] using hArgsAll
        exact h')
    simpa [refusalVal] using h
  have hStoreResult : storePtrField? p parserPtr parserTy "refusal"
      refusalVal entry.heap = .ok failHeap := by
    have hlookHeap : entry.heap.lookup 0 = some a := by
      simpa [entry] using hlook0
    have hstore := pc_storePtrField_refusal p entry.heap a hlayout hlookHeap hext
      reason offset false hr ho
    simpa [failHeap, refusalVal, reasonArg, offsetArg, depthVal, entry]
      using hstore
  have hStoreStmt : runTask p o (F - 3)
      (.stmt entry
        (.storeField scSpan (.local scSpan 0 parserPtrTy) "refusal"
          (.structLit scSpan refusalTy
            [("reason", .local scSpan 1 Ty.cInt),
             ("offset", .local scSpan 2 Ty.u64),
             ("depth", .boolLit scSpan false)]))) =
      .ex (.normal stStored) := by
    have h := sc_stmt_storeField_ptr p o (F - 3) (by omega) entry
      0 parserPtrTy "refusal"
      (.structLit scSpan refusalTy
        [("reason", .local scSpan 1 Ty.cInt),
         ("offset", .local scSpan 2 Ty.u64),
         ("depth", .boolLit scSpan false)])
      parserPtr parserTy refusalVal entry entry ⟨0, selfArg, .const⟩ _
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr entry (.local scSpan 0 parserPtrTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) entry) := by
          simpa [show F - 3 - 1 = F - 4 by omega, selfArg] using hbase
        exact h')
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr entry
              (.structLit scSpan refusalTy
                [("reason", .local scSpan 1 Ty.cInt),
                 ("offset", .local scSpan 2 Ty.u64),
                 ("depth", .boolLit scSpan false)])) =
            .ev (.ok refusalVal entry) := by
          simpa [show F - 3 - 1 = F - 4 by omega] using hStruct
        exact h')
      hlookEnt0 hStoreResult
    simpa [stStored, entry] using h
  have hErrExpr : runTask p o (F - 4)
      (.expr stStored (.errLit scSpan scanErrorTy refusedCode)) =
      .ev (.ok (.err scanErrorTy refusedCode) stStored) :=
    sc_expr_errLit p o (F - 4) (by omega) stStored scanErrorTy refusedCode
  have hRetStmt : runTask p o (F - 3)
      (.stmt stStored (.ret scSpan (.errLit scSpan scanErrorTy refusedCode))) =
      .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
    have h := sc_stmt_ret p o (F - 3) (by omega) stStored
      (.errLit scSpan scanErrorTy refusedCode)
      (.err scanErrorTy refusedCode) stStored
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr stStored (.errLit scSpan scanErrorTy refusedCode)) =
            .ev (.ok (.err scanErrorTy refusedCode) stStored) := by
          simpa [show F - 3 - 1 = F - 4 by omega] using hErrExpr
        exact h')
    simpa using h
  have hBody : runTask p o (F - 2)
      (.stmt entry
        (.seq scSpan
          (.storeField scSpan (.local scSpan 0 parserPtrTy) "refusal"
            (.structLit scSpan refusalTy
              [("reason", .local scSpan 1 Ty.cInt),
               ("offset", .local scSpan 2 Ty.u64),
               ("depth", .boolLit scSpan false)]))
          (.ret scSpan (.errLit scSpan scanErrorTy refusedCode)))) =
      .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
    have h := sc_stmt_seq p o (F - 2) (by omega) entry
      (.storeField scSpan (.local scSpan 0 parserPtrTy) "refusal"
        (.structLit scSpan refusalTy
          [("reason", .local scSpan 1 Ty.cInt),
           ("offset", .local scSpan 2 Ty.u64),
           ("depth", .boolLit scSpan false)]))
      (.ret scSpan (.errLit scSpan scanErrorTy refusedCode))
      stStored
      (.ex (.returned (.err scanErrorTy refusedCode) stStored))
      (by
        have h' : runTask p o (F - 2 - 1)
            (.stmt entry
              (.storeField scSpan (.local scSpan 0 parserPtrTy) "refusal"
                (.structLit scSpan refusalTy
                  [("reason", .local scSpan 1 Ty.cInt),
                   ("offset", .local scSpan 2 Ty.u64),
                   ("depth", .boolLit scSpan false)]))) =
            .ex (.normal stStored) := by
          simpa [show F - 2 - 1 = F - 3 by omega] using hStoreStmt
        exact h')
      (by
        have h' : runTask p o (F - 2 - 1)
            (.stmt stStored
              (.ret scSpan (.errLit scSpan scanErrorTy refusedCode))) =
            .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
          simpa [show F - 2 - 1 = F - 3 by omega] using hRetStmt
        exact h')
    simpa using h
  have hblock : runTask p o (F - 1)
      (.stmt { st with env := Env.ofParams f.params args, defers := [] }
        (Stmt.block f.span f.body)) =
      .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
    have hb : runTask p o (F - 1 - 1)
        (.stmt { { st with env := Env.ofParams f.params args, defers := [] }
          with defers := [] } f.body) =
        .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
      have hentry :
          ({ st with env := Env.ofParams f.params args, defers := [] } : State) =
            entry := rfl
      have hbdy : f.body =
          .seq scSpan
            (.storeField scSpan (.local scSpan 0 parserPtrTy) "refusal"
              (.structLit scSpan refusalTy
                [("reason", .local scSpan 1 Ty.cInt),
                 ("offset", .local scSpan 2 Ty.u64),
                 ("depth", .boolLit scSpan false)]))
            (.ret scSpan (.errLit scSpan scanErrorTy refusedCode)) := rfl
      have h' : runTask p o (F - 2) (.stmt entry f.body) =
          .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
        rw [hbdy]
        exact hBody
      simpa [hentry, show F - 1 - 1 = F - 2 by omega] using h'
    have hblk := sc_stmt_block_returned p o (F - 1) (by omega)
      { st with env := Env.ofParams f.params args, defers := [] }
      f.span f.body (.err scanErrorTy refusedCode) stStored hb
      (by simp [stStored, entry])
    simpa [stStored, entry] using hblk
  have hlen : args.length = f.params.length := rfl
  have hty : (.err scanErrorTy refusedCode : Val).hasTy f.ret = true := by
    simp [f, failFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := sc_call_returned p o F (by omega) 0 args st f
    (.err scanErrorTy refusedCode) stStored hfunc hlen hblock hty
  have hstate : { stStored with env := st.env, defers := st.defers } =
      { st with heap := failHeap } := by
    simp [stStored, entry, failHeap]
  simpa [args, selfArg, reasonArg, offsetArg, hstate, failHeap] using hcall

/-! ## Main denotation -/

theorem policyCheck_program_denotation
    (pbytes : Nat → UInt8) (n i0 body_start close : Nat)
    (body_high : Bool) (o : ExternOracle)
    (hn : n < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbs : body_start < 2 ^ 64) (hcl : close < 2 ^ 64)
    (hle : body_start ≤ close) (hcln : close ≤ n)
    (hscan : o.call 1000
      [.manyPtr { docPtrDesc with offset := body_start } Ty.u8,
       .scalar (.int false 64 (close - body_start)),
       .singlePtr (policyCellPtr 2) Ty.u64,
       .singlePtr (policyCellPtr 3) Ty.u64]
      (policyCheckPreScanHeap pbytes n i0) =
        some (.ok (.scalar (.int false 32
          (twBodyScan (policyCheckBody pbytes body_start close)).flags),
          policyCheckPostScanHeap pbytes n i0
            (twBodyScan (policyCheckBody pbytes body_start close))))) :
    ∃ v st,
      call policyCheckProgram o 512 1
        [.singlePtr parserPtr parserTy,
         .scalar (.int false 64 body_start),
         .scalar (.int false 64 close),
         .scalar (.bool body_high)]
        (policyCheckStartState pbytes n i0) = .ok v st ∧
      (if body_high then
        let s := twBodyScan (policyCheckBody pbytes body_start close)
        if s.nonchar then
          v = .err scanErrorTy refusedCode ∧
            st = { initialState with
              heap := policyCheckFailHeap pbytes n i0 body_start s,
              nextAlloc := 4 }
        else
          v = .ok scanErrorTy (.scalar .unit) ∧
            st = { initialState with
              heap := policyCheckPostScanHeap pbytes n i0 s,
              nextAlloc := 4 }
      else
        v = .ok scanErrorTy (.scalar .unit) ∧
          st = policyCheckStartState pbytes n i0) := by
  let bs := policyCheckBody pbytes body_start close
  let s := twBodyScan bs
  let p : Program := policyCheckProgram
  let f : Func := policyCheckFunc
  let st0 : State := policyCheckStartState pbytes n i0
  let selfVal : Val := .singlePtr parserPtr parserTy
  let bsVal : Val := .scalar (.int false 64 body_start)
  let clVal : Val := .scalar (.int false 64 close)
  let bhVal : Val := .scalar (.bool body_high)
  let args0 : List Val := [selfVal, bsVal, clVal, bhVal]
  let env0 : Env :=
    [⟨0, selfVal, .const⟩, ⟨1, bsVal, .const⟩,
     ⟨2, clVal, .const⟩, ⟨3, bhVal, .const⟩]
  let entry : State := { st0 with env := env0, defers := [] }
  let ncPtrVal : Val := .singlePtr (policyCellPtr 2) Ty.u64
  let surPtrVal : Val := .singlePtr (policyCellPtr 3) Ty.u64
  have hfunc1 : policyCheckProgram.func? 1 = some policyCheckFunc := rfl
  have hfunc0 : policyCheckProgram.func? 0 = some failFunc := rfl
  have hparams : f.params =
      [⟨pcS, 0, parserPtrTy⟩, ⟨pcS, 1, Ty.u64⟩,
       ⟨pcS, 2, Ty.u64⟩, ⟨pcS, 3, .bool⟩] := pcFunc_params_eq
  have hentry_eq :
      { st0 with env := Env.ofParams f.params args0, defers := [] } = entry := by
    simp [entry, env0, args0, selfVal, bsVal, clVal, bhVal, hparams, Env.ofParams]
  have hargs_len : args0.length = f.params.length := by
    simp [args0, hparams]
  have hs_len : bs.length = close - body_start := by
    simp [bs, policyCheckBody, List.length_map, List.length_range]
  have hs_len_lt : bs.length < 2 ^ 64 := by
    rw [hs_len]
    omega
  have hs_post := twBodyScan_post (bs := bs) hs_len_lt
  have hs_def : s = twBodyScan (policyCheckBody pbytes body_start close) := rfl
  have hcond_early (st : State) (hbh : body_high = false)
      (hlk3 : Env.lookup st.env 3 = some ⟨3, bhVal, .const⟩)
      (F : Nat) (hF : 4 ≤ F) :
      runTask p o F (.stmt st pcEarlyIte) =
        .ex (.returned (.scalar .unit) st) := by
    have hLoc : runTask p o (F - 2)
        (.expr st pcBodyHighLoc) =
        .ev (.ok (.scalar (.bool false)) st) := by
      have h := sc_expr_local p o (F - 2) (by omega) st 3 .bool
        ⟨3, bhVal, .const⟩ hlk3
      simpa [pcBodyHighLoc, bhVal, hbh] using h
    have hUn : evalUn .not (.scalar (.bool false)) =
        .ok (.scalar (.bool true)) := by
      simp [evalUn, Val.asBool?]
    have hNotHigh : runTask p o (F - 1)
        (.expr st pcNotHigh) =
        .ev (.ok (.scalar (.bool true)) st) := by
      have h := sc_expr_unop p o (F - 1) (by omega) st .bool .not
        pcBodyHighLoc (.scalar (.bool false)) (.scalar (.bool true))
        (by
          have h' : runTask p o (F - 1 - 1)
              (.expr st pcBodyHighLoc) =
              .ev (.ok (.scalar (.bool false)) st) := by
            simpa [show F - 1 - 1 = F - 2 by omega] using hLoc
          exact h')
        hUn
      simpa [pcNotHigh] using h
    have hUnit : runTask p o (F - 2)
        (.expr st pcUnitLit) =
        .ev (.ok (.scalar .unit) st) := by
      simpa [pcUnitLit, pcS] using
        sc_expr_unitLit p o (F - 2) (by omega) st
    have hRet : runTask p o (F - 1)
        (.stmt st pcRetUnit) =
        .ex (.returned (.scalar .unit) st) := by
      have h := sc_stmt_ret p o (F - 1) (by omega) st pcUnitLit
        (.scalar .unit) st (by
          have h' : runTask p o (F - 1 - 1) (.expr st pcUnitLit) =
              .ev (.ok (.scalar .unit) st) := by
            simpa [show F - 1 - 1 = F - 2 by omega] using hUnit
          exact h')
      simpa [pcRetUnit] using h
    have hIte := sc_stmt_ite_true p o F (by omega) st pcNotHigh pcRetUnit
      pcSkip (.ex (.returned (.scalar .unit) st))
      (by
        have h' : runTask p o (F - 1) (.expr st pcNotHigh) =
            .ev (.ok (.scalar (.bool true)) st) := hNotHigh
        exact h')
      (by
        have h' : runTask p o (F - 1) (.stmt st pcRetUnit) =
            .ex (.returned (.scalar .unit) st) := hRet
        exact h')
    simpa [pcEarlyIte] using hIte

  by_cases hbh : body_high
  · -- body_high = true: declarations, extern call, then scan result branch
    let env4 : Env := ⟨4, ncPtrVal, .var⟩ :: entry.env
    let env5 : Env := ⟨5, surPtrVal, .var⟩ :: env4
    let foundVal : Val := .scalar (.int false 32 s.flags)
    let env6 : Env := ⟨6, foundVal, .const⟩ :: env5
    let stNc : State := { entry with heap := (parserDocHeap pbytes n i0).setAlloc 2 (policyCellAlloc 0), nextAlloc := 3 }
    let st4 : State := { stNc with env := env4 }
    let stSur : State := { st4 with heap := st4.heap.setAlloc 3 (policyCellAlloc 0), nextAlloc := 4 }
    let st5 : State := { stSur with env := env5 }
    let stOracle : State :=
      { st5 with heap := policyCheckPostScanHeap pbytes n i0 s }
    let stFound : State := { stOracle with env := env6 }
    let ptrArgVal : Val :=
      .manyPtr { docPtrDesc with offset := body_start } Ty.u8
    let lenArgVal : Val := .scalar (.int false 64 (close - body_start))
    let vsExtern : List Val := [ptrArgVal, lenArgVal, ncPtrVal, surPtrVal]
    let reasonVal : Val := .scalar (.int true 32 16)
    let offsetVal : Val := .scalar (.int false 64 (body_start + s.nc))

    -- environment lookups in the declaration chain
    have hlkEntry0 : Env.lookup entry.env 0 = some ⟨0, selfVal, .const⟩ := by
      simp [entry, env0, selfVal, Env.lookup]
    have hlkEntry1 : Env.lookup entry.env 1 = some ⟨1, bsVal, .const⟩ := by
      simp [entry, env0, bsVal, Env.lookup]
    have hlkEntry2 : Env.lookup entry.env 2 = some ⟨2, clVal, .const⟩ := by
      simp [entry, env0, clVal, Env.lookup]
    have hlkEntry3 : Env.lookup entry.env 3 = some ⟨3, bhVal, .const⟩ := by
      simp [entry, env0, bhVal, Env.lookup]
    have hlk4_4 : Env.lookup st4.env 4 = some ⟨4, ncPtrVal, .var⟩ := by
      simp [st4, env4, Env.lookup]
    have hlk5_4 : Env.lookup st5.env 4 = some ⟨4, ncPtrVal, .var⟩ := by
      simp [st5, env5, env4, Env.lookup]
    have hlk5_5 : Env.lookup st5.env 5 = some ⟨5, surPtrVal, .var⟩ := by
      simp [st5, env5, Env.lookup]
    have hlk5_1 : Env.lookup st5.env 1 = some ⟨1, bsVal, .const⟩ := by
      simp [st5, entry, env5, env4, env0, bsVal, Env.lookup]
    have hlk5_2 : Env.lookup st5.env 2 = some ⟨2, clVal, .const⟩ := by
      simp [st5, entry, env5, env4, env0, clVal, Env.lookup]
    have hlk6_6 : Env.lookup stFound.env 6 = some ⟨6, foundVal, .const⟩ := by
      simp [stFound, env6, foundVal, Env.lookup]
    have hlk6_4 : Env.lookup stFound.env 4 = some ⟨4, ncPtrVal, .var⟩ := by
      simp [stFound, env6, env5, env4, Env.lookup]
    have hlk6_1 : Env.lookup stFound.env 1 = some ⟨1, bsVal, .const⟩ := by
      simp [stFound, entry, env6, env5, env4, env0, bsVal, Env.lookup]
    have hlk6_0 : Env.lookup stFound.env 0 = some ⟨0, selfVal, .const⟩ := by
      simp [stFound, entry, env6, env5, env4, env0, selfVal, Env.lookup]

    -- address-of pointer locals
    have hNcInit : runTask p o 508 (.expr entry pcNcInit) =
        .ev (.ok ncPtrVal stNc) := by
      have h := sc_expr_addrOf_u64_zero p o 508 (by omega) entry
      simpa [pcNcInit, pcNcPtrTy, pcS, ncPtrVal, stNc, entry, st0,
        policyCheckStartState, policyCellPtr] using h
    have hSurInit : runTask p o 507 (.expr st4 pcSurInit) =
        .ev (.ok surPtrVal stSur) := by
      have h := sc_expr_addrOf_u64_zero p o 507 (by omega) st4
      simpa [pcSurInit, pcSurPtrTy, pcS, surPtrVal, stSur, st4, stNc, entry,
        st0, policyCheckStartState, policyCellPtr] using h

    -- external body scan call
    have hLk5_0 : Env.lookup st5.env 0 = some ⟨0, selfVal, .const⟩ := by
      simp [st5, entry, env5, env4, env0, selfVal, Env.lookup]
    have hDocBase502 : runTask p o 502
        (.expr st5 (.local pcS 0 pcSelfTy)) =
        .ev (.ok (.singlePtr parserPtr parserTy) st5) := by
      have h := sc_expr_local p o 502 (by omega) st5 0 pcSelfTy
        ⟨0, selfVal, .const⟩ hLk5_0
      simpa [pcSelfTy, selfVal, pcS] using h
    have hDocE503 : runTask p o 503 (.expr st5 pcDocE) =
        .ev (.ok docVal st5) := by
      have hread : readPtrField? p parserPtr parserTy "doc" st5.heap =
          .ok docVal := by
        have hh : st5.heap = policyCheckPreScanHeap pbytes n i0 := rfl
        rw [hh]
        exact policyCheckPreScan_docField_read pbytes n i0
      have h := sc_expr_field_ptr p o 503 (by omega) st5 pcDocTy 0 pcSelfTy
        "doc" parserPtr parserTy docVal hDocBase502 hread
      simpa [pcDocE, pcSelfE, pcSelfTy, pcDocTy, pcS] using h
    have hBsLoc501 : runTask p o 501
        (.expr st5 pcBodyStartLoc) =
        .ev (.ok bsVal st5) := by
      have h := sc_expr_local p o 501 (by omega) st5 1 Ty.u64
        ⟨1, bsVal, .const⟩ hlk5_1
      simpa [pcBodyStartLoc, bsVal, pcS] using h
    have hBsLoc502 : runTask p o 502
        (.expr st5 pcBodyStartLoc) =
        .ev (.ok bsVal st5) := by
      have h := sc_expr_local p o 502 (by omega) st5 1 Ty.u64
        ⟨1, bsVal, .const⟩ hlk5_1
      simpa [pcBodyStartLoc, bsVal, pcS] using h
    have hClLoc502 : runTask p o 502
        (.expr st5 pcCloseLoc) =
        .ev (.ok clVal st5) := by
      have h := sc_expr_local p o 502 (by omega) st5 2 Ty.u64
        ⟨2, clVal, .const⟩ hlk5_2
      simpa [pcCloseLoc, clVal, pcS] using h
    have hInnerCast502 : runTask p o 502
        (.expr st5 (.cast pcS .intCast Ty.usize pcBodyStartLoc)) =
        .ev (.ok bsVal st5) := by
      have h := sc_expr_cast p o 502 (by omega) st5 .intCast Ty.usize
        pcBodyStartLoc bsVal bsVal
        (by
          have h' : runTask p o (502 - 1) (.expr st5 pcBodyStartLoc) =
              .ev (.ok bsVal st5) := by
            simpa [show 502 - 1 = 501 by omega] using hBsLoc501
          exact h')
        (sc_evalCast_intCast_usize body_start hbs)
      simpa [bsVal] using h
    have hOuterCast503 : runTask p o 503
        (.expr st5 (.cast pcS .ascribe Ty.usize
          (.cast pcS .intCast Ty.usize pcBodyStartLoc))) =
        .ev (.ok bsVal st5) := by
      have h := sc_expr_cast p o 503 (by omega) st5 .ascribe Ty.usize
        (.cast pcS .intCast Ty.usize pcBodyStartLoc) bsVal bsVal
        (by
          have h' : runTask p o (503 - 1)
              (.expr st5 (.cast pcS .intCast Ty.usize pcBodyStartLoc)) =
              .ev (.ok bsVal st5) := by
            simpa [show 503 - 1 = 502 by omega] using hInnerCast502
          exact h')
        (evalCast_ascribe_u64 body_start hbs)
      simpa [bsVal] using h
    have hArg0Expr504 : runTask p o 504
        (.expr st5
          (.binop pcS pcDocTy .add pcDocE
            (.cast pcS .ascribe Ty.usize
              (.cast pcS .intCast Ty.usize pcBodyStartLoc)))) =
        .ev (.ok ptrArgVal st5) := by
      have h := sc_expr_binop p o 504 (by omega) st5 pcDocTy .add pcDocE
        (.cast pcS .ascribe Ty.usize
          (.cast pcS .intCast Ty.usize pcBodyStartLoc))
        docVal bsVal ptrArgVal hDocE503 hOuterCast503
        (evalBin_add_manyPtr_doc body_start hbs)
      simpa [ptrArgVal, pcDocTy] using h
    have hArg1Expr503 : runTask p o 503
        (.expr st5 (.binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc)) =
        .ev (.ok lenArgVal st5) := by
      have h := sc_expr_binop p o 503 (by omega) st5 Ty.u64 .sub
        pcCloseLoc pcBodyStartLoc clVal bsVal lenArgVal
        hClLoc502 hBsLoc502 (evalBin_sub_u64 close body_start hle hcl)
      simpa [lenArgVal] using h
    have hArg3Expr501 : runTask p o 501
        (.expr st5 pcSurPtrE) =
        .ev (.ok surPtrVal st5) := by
      have h := sc_expr_local p o 501 (by omega) st5 5 pcSurPtrTy
        ⟨5, surPtrVal, .var⟩ hlk5_5
      simpa [pcSurPtrE, surPtrVal] using h
    have hArg2Expr502 : runTask p o 502
        (.expr st5 pcNcPtrE) =
        .ev (.ok ncPtrVal st5) := by
      have h := sc_expr_local p o 502 (by omega) st5 4 pcNcPtrTy
        ⟨4, ncPtrVal, .var⟩ hlk5_4
      simpa [pcNcPtrE, ncPtrVal] using h
    have hArgsNil501 : runTask p o 501 (.args st5 []) =
        .evArgs (.ok [] st5) :=
      sc_args_nil p o 501 (by omega) st5
    have hArgs3_502 : runTask p o 502 (.args st5 [pcSurPtrE]) =
        .evArgs (.ok [surPtrVal] st5) :=
      sc_args_cons p o 502 (by omega) st5 pcSurPtrE [] surPtrVal st5 [] st5
        (by
          have h' : runTask p o (502 - 1) (.expr st5 pcSurPtrE) =
              .ev (.ok surPtrVal st5) := by
            simpa [show 502 - 1 = 501 by omega] using hArg3Expr501
          exact h')
        (by
          have h' : runTask p o (502 - 1) (.args st5 []) =
              .evArgs (.ok [] st5) := by
            simpa [show 502 - 1 = 501 by omega] using hArgsNil501
          exact h')
    have hArgs2_503 : runTask p o 503
        (.args st5 [pcNcPtrE, pcSurPtrE]) =
        .evArgs (.ok [ncPtrVal, surPtrVal] st5) :=
      sc_args_cons p o 503 (by omega) st5 pcNcPtrE [pcSurPtrE] ncPtrVal st5
        [surPtrVal] st5
        (by
          have h' : runTask p o (503 - 1) (.expr st5 pcNcPtrE) =
              .ev (.ok ncPtrVal st5) := by
            simpa [show 503 - 1 = 502 by omega] using hArg2Expr502
          exact h')
        (by
          have h' : runTask p o (503 - 1) (.args st5 [pcSurPtrE]) =
              .evArgs (.ok [surPtrVal] st5) := by
            simpa [show 503 - 1 = 502 by omega] using hArgs3_502
          exact h')
    have hArgs1_504 : runTask p o 504
        (.args st5
          [.binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc,
           pcNcPtrE, pcSurPtrE]) =
        .evArgs (.ok [lenArgVal, ncPtrVal, surPtrVal] st5) :=
      sc_args_cons p o 504 (by omega) st5
        (.binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc)
        [pcNcPtrE, pcSurPtrE] lenArgVal st5 [ncPtrVal, surPtrVal] st5
        (by
          have h' : runTask p o (504 - 1)
              (.expr st5 (.binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc)) =
              .ev (.ok lenArgVal st5) := by
            simpa [show 504 - 1 = 503 by omega] using hArg1Expr503
          exact h')
        (by
          have h' : runTask p o (504 - 1)
              (.args st5 [pcNcPtrE, pcSurPtrE]) =
              .evArgs (.ok [ncPtrVal, surPtrVal] st5) := by
            simpa [show 504 - 1 = 503 by omega] using hArgs2_503
          exact h')
    have hExternArgs505 : runTask p o 505
        (.args st5
          [.binop pcS pcDocTy .add pcDocE
              (.cast pcS .ascribe Ty.usize
                (.cast pcS .intCast Ty.usize pcBodyStartLoc)),
           .binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc,
           pcNcPtrE, pcSurPtrE]) =
        .evArgs (.ok vsExtern st5) :=
      sc_args_cons p o 505 (by omega) st5
        (.binop pcS pcDocTy .add pcDocE
          (.cast pcS .ascribe Ty.usize
            (.cast pcS .intCast Ty.usize pcBodyStartLoc)))
        [.binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc,
         pcNcPtrE, pcSurPtrE]
        ptrArgVal st5 [lenArgVal, ncPtrVal, surPtrVal] st5
        (by
          have h' : runTask p o (505 - 1)
              (.expr st5
                (.binop pcS pcDocTy .add pcDocE
                  (.cast pcS .ascribe Ty.usize
                    (.cast pcS .intCast Ty.usize pcBodyStartLoc)))) =
              .ev (.ok ptrArgVal st5) := by
            simpa [show 505 - 1 = 504 by omega] using hArg0Expr504
          exact h')
        (by
          have h' : runTask p o (505 - 1)
              (.args st5
                [.binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc,
                 pcNcPtrE, pcSurPtrE]) =
              .evArgs (.ok [lenArgVal, ncPtrVal, surPtrVal] st5) := by
            simpa [show 505 - 1 = 504 by omega] using hArgs1_504
          exact h')
    have hExternCall506 : runTask p o 506
        (.expr st5 pcExternCall) =
        .ev (.ok foundVal stOracle) := by
      have hscan' : o.call 1000 vsExtern st5.heap =
          some (.ok (foundVal, policyCheckPostScanHeap pbytes n i0 s)) := by
        have hh : st5.heap = policyCheckPreScanHeap pbytes n i0 := rfl
        rw [hh]
        simpa [vsExtern, ptrArgVal, lenArgVal, ncPtrVal, surPtrVal,
          foundVal, s, bs] using hscan
      have h := sc_expr_callExtern p o 506 (by omega) st5 1000 Ty.cUint
        [.binop pcS pcDocTy .add pcDocE
            (.cast pcS .ascribe Ty.usize
              (.cast pcS .intCast Ty.usize pcBodyStartLoc)),
         .binop pcS Ty.u64 .sub pcCloseLoc pcBodyStartLoc,
         pcNcPtrE, pcSurPtrE]
        vsExtern st5 foundVal (policyCheckPostScanHeap pbytes n i0 s)
        hExternArgs505 hscan'
      simpa [pcExternCall, stOracle] using h

    -- conditional on the scan's noncharacter flag
    have hFailSeqResult :
        (s.nonchar = true →
          ∃ stFail, runTask p o 506 (.stmt stFound pcAfterExtern) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) ∧
            stFail = { stFound with
              heap := policyCheckFailHeap pbytes n i0 body_start s }) ∧
        (s.nonchar = false →
          runTask p o 506 (.stmt stFound pcAfterExtern) =
            .ex (.normal stFound)) := by
      have hCondBase : runTask p o 504 (.expr stFound pcCondFail) =
          .ev (.ok (.scalar (.bool (decide ((s.flags &&& 1) ≠ 0)))) stFound) := by
        have hFound502 : runTask p o 502 (.expr stFound pcFoundLoc) =
            .ev (.ok foundVal stFound) := by
          have h := sc_expr_local p o 502 (by omega) stFound 6 Ty.cUint
            ⟨6, foundVal, .const⟩ hlk6_6
          simpa [pcFoundLoc, foundVal, pcS] using h
        have hConst502 : runTask p o 502
            (.expr stFound
              (.comptimeConst pcS Ty.cUint "body_noncharacter")) =
            .ev (.ok (.scalar (.int false 32 1)) stFound) := by
          have hfind : policyCheckProgram.globals.find?
              (fun d => d.name == "body_noncharacter") =
                some bodyNoncharacterGlobal := rfl
          have hval : Val.ofIntAt? bodyNoncharacterGlobal.ty
              bodyNoncharacterGlobal.value =
                some (.scalar (.int false 32 1)) := by
            simp [bodyNoncharacterGlobal, Val.ofIntAt?, SVal.ofIntAt?,
              Ty.cUint]
          have h := sc_expr_comptimeConst p o 502 (by omega) stFound
            Ty.cUint "body_noncharacter" bodyNoncharacterGlobal
            (.scalar (.int false 32 1)) hfind rfl hval
          simpa [pcS] using h
        have hAnd503 : runTask p o 503
            (.expr stFound
              (.binop pcS Ty.cUint .bitAnd pcFoundLoc
                (.comptimeConst pcS Ty.cUint "body_noncharacter"))) =
            .ev (.ok (.scalar (.int false 32 (s.flags &&& 1))) stFound) := by
          have h := sc_expr_binop p o 503 (by omega) stFound Ty.cUint
            .bitAnd pcFoundLoc
            (.comptimeConst pcS Ty.cUint "body_noncharacter")
            foundVal (.scalar (.int false 32 1))
            (.scalar (.int false 32 (s.flags &&& 1))) hFound502 hConst502
            (evalBin_bitAnd_u32 s.flags 1)
          simpa [foundVal, pcS] using h
        have hLit503 : runTask p o 503
            (.expr stFound (.intLit pcS Ty.cUint 0)) =
            .ev (.ok (.scalar (.int false 32 0)) stFound) := by
          have hof : Val.ofIntAt? Ty.cUint 0 =
              some (.scalar (.int false 32 0)) := by
            simp [Val.ofIntAt?, SVal.ofIntAt?]
          have h := sc_expr_intLit p o 503 (by omega) stFound Ty.cUint 0 _
            hof
          simpa [pcS] using h
        have h := sc_expr_binop p o 504 (by omega) stFound .bool .ne
          (.binop pcS Ty.cUint .bitAnd pcFoundLoc
            (.comptimeConst pcS Ty.cUint "body_noncharacter"))
          (.intLit pcS Ty.cUint 0)
          (.scalar (.int false 32 (s.flags &&& 1)))
          (.scalar (.int false 32 0))
          (.scalar (.bool (decide ((s.flags &&& 1) ≠ 0))))
          hAnd503 hLit503 (sc_evalBin_ne_int 32 (s.flags &&& 1) 0)
        simpa [pcCondFail] using h
      have hCondNonchar : runTask p o 504 (.expr stFound pcCondFail) =
          .ev (.ok (.scalar (.bool s.nonchar)) stFound) := by
        rw [hCondBase, flags_bit0_eq_nonchar s]
      constructor
      · intro hnc
        -- failure path
        have hnc64 : s.nc < 2 ^ 64 := by
          have hflags := twFlags_mod2_of_nonchar hnc
          have hbound := hs_post.2.1 hflags
          have hlen_eq := hs_len
          dsimp [s] at hbound ⊢
          omega
        have hOffLt : body_start + s.nc < 2 ^ 64 :=
          (by
            have hbound := hs_post.2.1 (twFlags_mod2_of_nonchar hnc)
            have hlen_eq := hs_len
            dsimp [s] at hbound ⊢
            omega)
        have hZero : Val.ofIntAt? Ty.cUint 0 =
            some (.scalar (.int false 32 0)) := by
          simp [Val.ofIntAt?, SVal.ofIntAt?]
        have hAddExpr499 : runTask p o 499
            (.expr stFound
              (.binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead)) =
            .ev (.ok (.scalar (.int false 64 (body_start + s.nc))) stFound) := by
          have hBs498 : runTask p o 498
              (.expr stFound pcBodyStartLoc) =
              .ev (.ok bsVal stFound) := by
            have h := sc_expr_local p o 498 (by omega) stFound 1 Ty.u64
              ⟨1, bsVal, .const⟩ hlk6_1
            simpa [pcBodyStartLoc, bsVal, pcS] using h
          have hNcLocal497 : runTask p o 497
              (.expr stFound pcNcPtrE) =
              .ev (.ok (.singlePtr (policyCellPtr 2) Ty.u64) stFound) := by
            have h := sc_expr_local p o 497 (by omega) stFound 4 pcNcPtrTy
              ⟨4, ncPtrVal, .var⟩ hlk6_4
            simpa [pcNcPtrE, ncPtrVal] using h
          have hRead : liftAccessExcept
              (PtrOps.readElem? (policyCellPtr 2) Ty.u64 stFound.heap) =
              .ok (.scalar (.int false 64 s.nc)) := by
            have hr' : PtrOps.readElem? (policyCellPtr 2) Ty.u64 stFound.heap =
                .ok (.scalar (.int false 64 s.nc)) := by
              have hh : stFound.heap = policyCheckPostScanHeap pbytes n i0 s := rfl
              rw [hh]
              have hr := policyCheckPostScanHeap_readCell2 pbytes n i0 s hnc64
              simpa [PtrOps.readElem?] using hr
            rw [hr']
            rfl
          have hDeref498 : runTask p o 498
              (.expr stFound pcNcRead) =
              .ev (.ok (.scalar (.int false 64 s.nc)) stFound) := by
            have h := sc_expr_deref p o 498 (by omega) stFound Ty.u64
              pcNcPtrE (policyCellPtr 2) Ty.u64
              (.scalar (.int false 64 s.nc)) hNcLocal497 hRead
            simpa [pcNcRead, pcS] using h
          have h := sc_expr_binop p o 499 (by omega) stFound Ty.u64 .add
            pcBodyStartLoc pcNcRead bsVal
            (.scalar (.int false 64 s.nc))
            (.scalar (.int false 64 (body_start + s.nc)))
            hBs498 hDeref498 (sc_evalBin_add_u64 body_start s.nc hOffLt)
          simpa [bsVal] using h
        have hArgsNil499 : runTask p o 499 (.args stFound []) =
            .evArgs (.ok [] stFound) :=
          sc_args_nil p o 499 (by omega) stFound
        have hArgsAdd500 : runTask p o 500
            (.args stFound
              [.binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]) =
            .evArgs (.ok [.scalar (.int false 64 (body_start + s.nc))]
              stFound) :=
          sc_args_cons p o 500 (by omega) stFound
            (.binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead) []
            (.scalar (.int false 64 (body_start + s.nc))) stFound [] stFound
            (by
              have h' : runTask p o (500 - 1)
                  (.expr stFound
                    (.binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead)) =
                  .ev (.ok (.scalar (.int false 64 (body_start + s.nc)))
                    stFound) := by
                simpa [show 500 - 1 = 499 by omega] using hAddExpr499
              exact h')
            (by
              have h' : runTask p o (500 - 1) (.args stFound []) =
                  .evArgs (.ok [] stFound) := by
                simpa [show 500 - 1 = 499 by omega] using hArgsNil499
              exact h')
        have hReason500 : runTask p o 500
            (.expr stFound
              (.comptimeConst pcS Ty.cInt "reason_noncharacter")) =
            .ev (.ok reasonVal stFound) := by
          have hfind : policyCheckProgram.globals.find?
              (fun d => d.name == "reason_noncharacter") =
                some reasonNoncharacterGlobal := rfl
          have hval : Val.ofIntAt? reasonNoncharacterGlobal.ty
              reasonNoncharacterGlobal.value =
                some reasonVal := by
            simp [reasonNoncharacterGlobal, reasonVal, Val.ofIntAt?,
              SVal.ofIntAt?, Ty.cInt]
          have h := sc_expr_comptimeConst p o 500 (by omega) stFound
            Ty.cInt "reason_noncharacter" reasonNoncharacterGlobal
            reasonVal hfind rfl hval
          simpa [pcS] using h
        have hArgsReason501 : runTask p o 501
            (.args stFound
              [.comptimeConst pcS Ty.cInt "reason_noncharacter",
               .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]) =
            .evArgs (.ok [reasonVal,
              .scalar (.int false 64 (body_start + s.nc))] stFound) :=
          sc_args_cons p o 501 (by omega) stFound
            (.comptimeConst pcS Ty.cInt "reason_noncharacter")
            [.binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]
            reasonVal stFound
            [.scalar (.int false 64 (body_start + s.nc))] stFound
            (by
              have h' : runTask p o (501 - 1)
                  (.expr stFound
                    (.comptimeConst pcS Ty.cInt "reason_noncharacter")) =
                  .ev (.ok reasonVal stFound) := by
                simpa [show 501 - 1 = 500 by omega] using hReason500
              exact h')
            (by
              have h' : runTask p o (501 - 1)
                  (.args stFound
                    [.binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]) =
                  .evArgs (.ok [.scalar (.int false 64 (body_start + s.nc))]
                    stFound) := by
                simpa [show 501 - 1 = 500 by omega] using hArgsAdd500
              exact h')
        have hSelf501 : runTask p o 501
            (.expr stFound pcSelfE) =
            .ev (.ok selfVal stFound) := by
          have h := sc_expr_local p o 501 (by omega) stFound 0 pcSelfTy
            ⟨0, selfVal, .const⟩ hlk6_0
          simpa [pcSelfE, selfVal] using h
        have hCallArgs502 : runTask p o 502
            (.args stFound
              [pcSelfE,
               .comptimeConst pcS Ty.cInt "reason_noncharacter",
               .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]) =
            .evArgs (.ok [selfVal, reasonVal,
              .scalar (.int false 64 (body_start + s.nc))] stFound) :=
          sc_args_cons p o 502 (by omega) stFound pcSelfE
            [.comptimeConst pcS Ty.cInt "reason_noncharacter",
             .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]
            selfVal stFound
            [reasonVal, .scalar (.int false 64 (body_start + s.nc))] stFound
            (by
              have h' : runTask p o (502 - 1) (.expr stFound pcSelfE) =
                  .ev (.ok selfVal stFound) := by
                simpa [show 502 - 1 = 501 by omega] using hSelf501
              exact h')
            (by
              have h' : runTask p o (502 - 1)
                  (.args stFound
                    [.comptimeConst pcS Ty.cInt "reason_noncharacter",
                     .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]) =
                  .evArgs (.ok [reasonVal,
                    .scalar (.int false 64 (body_start + s.nc))] stFound) := by
                simpa [show 502 - 1 = 501 by omega] using hArgsReason501
              exact h')
        have hLook0Post : stFound.heap.lookup 0 =
            some (parserDocAlloc pbytes n i0) := by
          have hh : stFound.heap = policyCheckPostScanHeap pbytes n i0 s := rfl
          rw [hh]
          exact policyCheckPostScanHeap_lookup0 pbytes n i0 s
        let stFail : State :=
          { stFound with heap := policyCheckFailHeap pbytes n i0 body_start s }
        have hFailCall : runTask p o 502
            (.call 0 [selfVal, reasonVal,
              .scalar (.int false 64 (body_start + s.nc))] stFound) =
            .run (.ok (.err scanErrorTy refusedCode) stFail) := by
          have h := pc_failCall_run p o rfl hfunc0 stFound
            (parserDocAlloc pbytes n i0) hLook0Post rfl 16
            (body_start + s.nc) (by decide) hOffLt 502 (by omega)
          simpa [stFail, stFound, stOracle, policyCheckFailHeap, reasonVal,
            selfVal] using h
        have hCallExpr503 : runTask p o 503
            (.expr stFound
              (.call pcS 0 scanErrorTy
                [pcSelfE,
                 .comptimeConst pcS Ty.cInt "reason_noncharacter",
                 .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead])) =
            .ev (.ok (.err scanErrorTy refusedCode) stFail) := by
          have hAsRun : (runTask p o 502
              (.call 0 [selfVal, reasonVal,
                .scalar (.int false 64 (body_start + s.nc))] stFound)).asRun =
              .ok (.err scanErrorTy refusedCode) stFail := by
            rw [hFailCall]
            rfl
          have h := sc_expr_call p o 503 (by omega) stFound 0 scanErrorTy
            [pcSelfE,
             .comptimeConst pcS Ty.cInt "reason_noncharacter",
             .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]
            [selfVal, reasonVal,
              .scalar (.int false 64 (body_start + s.nc))]
            stFound (.err scanErrorTy refusedCode) stFail
            (by
              have h' : runTask p o (503 - 1)
                  (.args stFound
                    [pcSelfE,
                     .comptimeConst pcS Ty.cInt "reason_noncharacter",
                     .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead]) =
                  .evArgs (.ok [selfVal, reasonVal,
                    .scalar (.int false 64 (body_start + s.nc))] stFound) := by
                simpa [show 503 - 1 = 502 by omega] using hCallArgs502
              exact h')
            hAsRun
          simpa [pcS] using h
        have hFailRet504 : runTask p o 504
            (.stmt stFound pcFailRet) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
          have h := sc_stmt_ret p o 504 (by omega) stFound
            (.call pcS 0 scanErrorTy
              [pcSelfE,
               .comptimeConst pcS Ty.cInt "reason_noncharacter",
               .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead])
            (.err scanErrorTy refusedCode) stFail
            (by
              have h' : runTask p o (504 - 1)
                  (.expr stFound
                    (.call pcS 0 scanErrorTy
                      [pcSelfE,
                       .comptimeConst pcS Ty.cInt "reason_noncharacter",
                       .binop pcS Ty.u64 .add pcBodyStartLoc pcNcRead])) =
                  .ev (.ok (.err scanErrorTy refusedCode) stFail) := by
                simpa [show 504 - 1 = 503 by omega] using hCallExpr503
              exact h')
          simpa [pcFailRet] using h
        have hCondTrue504 : runTask p o 504 (.expr stFound pcCondFail) =
            .ev (.ok (.scalar (.bool true)) stFound) := by
          rw [hCondNonchar]
          simp [hnc]
        have hFailIte505 : runTask p o 505
            (.stmt stFound pcFailIte) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
          have h := sc_stmt_ite_true p o 505 (by omega) stFound pcCondFail
            pcFailRet pcSkip
            (.ex (.returned (.err scanErrorTy refusedCode) stFail))
            (by
              have h' : runTask p o (505 - 1) (.expr stFound pcCondFail) =
                  .ev (.ok (.scalar (.bool true)) stFound) := by
                simpa [show 505 - 1 = 504 by omega] using hCondTrue504
              exact h')
            (by
              have h' : runTask p o (505 - 1) (.stmt stFound pcFailRet) =
                  .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
                simpa [show 505 - 1 = 504 by omega] using hFailRet504
              exact h')
          simpa [pcFailIte] using h
        have hSeq506 : runTask p o 506
            (.stmt stFound pcAfterExtern) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
          have h := sc_stmt_seq_returned p o 506 (by omega) stFound
            pcFailIte pcSkip (.err scanErrorTy refusedCode) stFail
            (by
              have h' : runTask p o (506 - 1) (.stmt stFound pcFailIte) =
                  .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
                simpa [show 506 - 1 = 505 by omega] using hFailIte505
              exact h')
          simpa [pcAfterExtern] using h
        exact ⟨stFail, hSeq506, rfl⟩
      · intro hnc
        have hCondFalse504 : runTask p o 504 (.expr stFound pcCondFail) =
            .ev (.ok (.scalar (.bool false)) stFound) := by
          rw [hCondNonchar]
          simp [hnc]
        have hSkip504 : runTask p o 504 (.stmt stFound pcSkip) =
            .ex (.normal stFound) :=
          sc_stmt_skip p o 504 (by omega) stFound
        have hIte505 : runTask p o 505 (.stmt stFound pcFailIte) =
            .ex (.normal stFound) := by
          have h := sc_stmt_ite_false p o 505 (by omega) stFound pcCondFail
            pcFailRet pcSkip (.ex (.normal stFound))
            (by
              have h' : runTask p o (505 - 1) (.expr stFound pcCondFail) =
                  .ev (.ok (.scalar (.bool false)) stFound) := by
                simpa [show 505 - 1 = 504 by omega] using hCondFalse504
              exact h')
            (by
              have h' : runTask p o (505 - 1) (.stmt stFound pcSkip) =
                  .ex (.normal stFound) := by
                simpa [show 505 - 1 = 504 by omega] using hSkip504
              exact h')
          simpa [pcFailIte] using h
        have hSkip505 : runTask p o 505 (.stmt stFound pcSkip) =
            .ex (.normal stFound) :=
          sc_stmt_skip p o 505 (by omega) stFound
        have hSeq506 : runTask p o 506
            (.stmt stFound pcAfterExtern) =
            .ex (.normal stFound) := by
          have h := sc_stmt_seq p o 506 (by omega) stFound pcFailIte pcSkip
            stFound (.ex (.normal stFound))
            (by
              have h' : runTask p o (506 - 1) (.stmt stFound pcFailIte) =
                  .ex (.normal stFound) := by
                simpa [show 506 - 1 = 505 by omega] using hIte505
              exact h')
            (by
              have h' : runTask p o (506 - 1) (.stmt stFound pcSkip) =
                  .ex (.normal stFound) := by
                simpa [show 506 - 1 = 505 by omega] using hSkip505
              exact h')
          simpa [pcAfterExtern] using h
        exact hSeq506
    obtain ⟨hFailCase, hCleanCase⟩ := hFailSeqResult

    -- branch on the two cases directly.
    by_cases hnc : s.nonchar
    · obtain ⟨stFail, hSeq, hstFailEq⟩ := hFailCase hnc
      have hBody510 : runTask p o 510 (.stmt entry pcEarlySeq) =
          .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
        have hDecl6 : runTask p o 507 (.stmt st5 pcDecl6) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
          have h := sc_stmt_decl p o 507 (by omega) st5 .const 6 Ty.cUint
            pcExternCall pcAfterExtern foundVal stOracle
            (.ex (.returned (.err scanErrorTy refusedCode) stFail))
            hExternCall506
            (by
              have hst : ({ stOracle with
                  env := ⟨6, foundVal, .const⟩ :: stOracle.env } : State) =
                  stFound := rfl
              have h' : runTask p o (507 - 1)
                  (.stmt { stOracle with
                    env := ⟨6, foundVal, .const⟩ :: stOracle.env }
                    pcAfterExtern) =
                  .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
                rw [hst]
                exact hSeq
              exact h')
          simpa [pcDecl6] using h
        have hDecl5 : runTask p o 508 (.stmt st4 pcDecl5) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
          have h := sc_stmt_decl p o 508 (by omega) st4 .var 5 pcSurPtrTy
            pcSurInit pcDecl6 surPtrVal stSur
            (.ex (.returned (.err scanErrorTy refusedCode) stFail))
            hSurInit
            (by
              have hst : ({ stSur with
                  env := ⟨5, surPtrVal, .var⟩ :: stSur.env } : State) = st5 :=
                rfl
              have h' : runTask p o (508 - 1)
                  (.stmt { stSur with
                    env := ⟨5, surPtrVal, .var⟩ :: stSur.env } pcDecl6) =
                  .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
                rw [hst]
                exact hDecl6
              exact h')
          simpa [pcDecl5] using h
        have hDecl4 : runTask p o 509 (.stmt entry pcDecl4) =
            .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
          have h := sc_stmt_decl p o 509 (by omega) entry .var 4 pcNcPtrTy
            pcNcInit pcDecl5 ncPtrVal stNc
            (.ex (.returned (.err scanErrorTy refusedCode) stFail))
            hNcInit
            (by
              have hst : ({ stNc with
                  env := ⟨4, ncPtrVal, .var⟩ :: stNc.env } : State) = st4 :=
                rfl
              have h' : runTask p o (509 - 1)
                  (.stmt { stNc with
                    env := ⟨4, ncPtrVal, .var⟩ :: stNc.env } pcDecl5) =
                  .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
                rw [hst]
                exact hDecl5
              exact h')
          simpa [pcDecl4] using h
        have hIte509 : runTask p o 509 (.stmt entry pcEarlyIte) =
            .ex (.normal entry) := by
          have hLoc : runTask p o 507
              (.expr entry pcBodyHighLoc) =
              .ev (.ok (.scalar (.bool true)) entry) := by
            have h := sc_expr_local p o 507 (by omega) entry 3 .bool
              ⟨3, bhVal, .const⟩ hlkEntry3
            simpa [pcBodyHighLoc, bhVal, hbh] using h
          have hUn : evalUn .not (.scalar (.bool true)) =
              .ok (.scalar (.bool false)) := by
            simp [evalUn, Val.asBool?]
          have hNotHigh : runTask p o 508 (.expr entry pcNotHigh) =
              .ev (.ok (.scalar (.bool false)) entry) := by
            have h := sc_expr_unop p o 508 (by omega) entry .bool .not
              pcBodyHighLoc (.scalar (.bool true)) (.scalar (.bool false))
              (by
                have h' : runTask p o (508 - 1) (.expr entry pcBodyHighLoc) =
                    .ev (.ok (.scalar (.bool true)) entry) := by
                  simpa [show 508 - 1 = 507 by omega] using hLoc
                exact h')
              hUn
            simpa [pcNotHigh] using h
          have hSkip508 : runTask p o 508 (.stmt entry pcSkip) =
              .ex (.normal entry) :=
            sc_stmt_skip p o 508 (by omega) entry
          have h := sc_stmt_ite_false p o 509 (by omega) entry pcNotHigh
            pcRetUnit pcSkip (.ex (.normal entry))
            (by
              have h' : runTask p o (509 - 1) (.expr entry pcNotHigh) =
                  .ev (.ok (.scalar (.bool false)) entry) := by
                simpa [show 509 - 1 = 508 by omega] using hNotHigh
              exact h')
            (by
              have h' : runTask p o (509 - 1) (.stmt entry pcSkip) =
                  .ex (.normal entry) := by
                simpa [show 509 - 1 = 508 by omega] using hSkip508
              exact h')
          simpa [pcEarlyIte] using h
        have h := sc_stmt_seq p o 510 (by omega) entry pcEarlyIte pcDecl4
          entry (.ex (.returned (.err scanErrorTy refusedCode) stFail))
          hIte509 hDecl4
        simpa [pcEarlySeq] using h
      have hdefersFail : stFail.defers = [] := by
        simp [hstFailEq, stFound, stOracle, st5, stSur, st4, stNc, entry]
      have hBody510' : runTask p o 510
          (.stmt { entry with defers := [] } f.body) =
          .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
        rw [pcFunc_body_eq]
        simpa using hBody510
      have hBlock511 : runTask p o 511
          (.stmt entry (Stmt.block f.span f.body)) =
          .ex (.returned (.err scanErrorTy refusedCode)
            { stFail with defers := entry.defers }) :=
        sc_stmt_block_returned p o 511 (by omega) entry f.span f.body
          (.err scanErrorTy refusedCode) stFail hBody510' hdefersFail
      have hBlockEntry : runTask p o 511
          (.stmt { st0 with env := Env.ofParams f.params args0, defers := [] }
            (Stmt.block f.span f.body)) =
          .ex (.returned (.err scanErrorTy refusedCode)
            { stFail with defers := entry.defers }) := by
        rw [← hentry_eq]
        exact hBlock511
      have hty : (.err scanErrorTy refusedCode : Val).hasTy f.ret = true := by
        simp [f, pcFunc_ret_eq, Val.hasTy, Val.ty?, ty_beq_self]
      have hCallRun := sc_call_returned p o 512 (by omega) 1 args0 st0 f
        (.err scanErrorTy refusedCode) { stFail with defers := entry.defers }
        hfunc1 hargs_len hBlockEntry hty
      have hstFinal : { stFail with
          env := st0.env, defers := st0.defers } =
          { initialState with
            heap := policyCheckFailHeap pbytes n i0 body_start s,
            nextAlloc := 4 } := by
        have hstFailEq' : stFail =
            { stFound with
              heap := policyCheckFailHeap pbytes n i0 body_start s } := hstFailEq
        simp [hstFailEq', stFound, stOracle, st5, stSur, st4, stNc, entry, st0,
          policyCheckStartState, initialState]
      have hCallTask : call policyCheckProgram o 512 1
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 body_start),
           .scalar (.int false 64 close), .scalar (.bool body_high)]
          (policyCheckStartState pbytes n i0) =
          .ok (.err scanErrorTy refusedCode)
            { stFail with env := st0.env, defers := st0.defers } := by
        show (runTask policyCheckProgram o 512
          (.call 1 args0 st0)).asRun = _
        have h := hCallRun
        show (runTask p o 512 (.call 1 args0 st0)).asRun = _
        rw [h]
        rfl
      refine ⟨.err scanErrorTy refusedCode,
        { stFail with env := st0.env, defers := st0.defers }, ?_, ?_⟩
      · have hcall' : call policyCheckProgram o 512 1
            [.singlePtr parserPtr parserTy, .scalar (.int false 64 body_start),
             .scalar (.int false 64 close), .scalar (.bool body_high)]
            (policyCheckStartState pbytes n i0) =
            .ok (.err scanErrorTy refusedCode)
              { stFail with env := st0.env, defers := st0.defers } := by
          simpa [p, args0, selfVal, bsVal, clVal, bhVal, st0] using hCallTask
        exact hcall'
      · simp only [ite_eq_left hbh]
        rw [show twBodyScan (policyCheckBody pbytes body_start close) = s from hs_def.symm]
        simp [hnc, hstFinal]
    · -- clean scan
      have hncFalse : s.nonchar = false := by
        cases h : s.nonchar <;> simp_all
      have hSeq := hCleanCase hncFalse
      have hBody510 : runTask p o 510 (.stmt entry pcEarlySeq) =
          .ex (.normal stFound) := by
        have hDecl6 : runTask p o 507 (.stmt st5 pcDecl6) =
            .ex (.normal stFound) := by
          have h := sc_stmt_decl p o 507 (by omega) st5 .const 6 Ty.cUint
            pcExternCall pcAfterExtern foundVal stOracle
            (.ex (.normal stFound)) hExternCall506
            (by
              have hst : ({ stOracle with
                  env := ⟨6, foundVal, .const⟩ :: stOracle.env } : State) =
                  stFound := rfl
              have h' : runTask p o (507 - 1)
                  (.stmt { stOracle with
                    env := ⟨6, foundVal, .const⟩ :: stOracle.env }
                    pcAfterExtern) =
                  .ex (.normal stFound) := by
                rw [hst]
                exact hSeq
              exact h')
          simpa [pcDecl6] using h
        have hDecl5 : runTask p o 508 (.stmt st4 pcDecl5) =
            .ex (.normal stFound) := by
          have h := sc_stmt_decl p o 508 (by omega) st4 .var 5 pcSurPtrTy
            pcSurInit pcDecl6 surPtrVal stSur
            (.ex (.normal stFound)) hSurInit
            (by
              have hst : ({ stSur with
                  env := ⟨5, surPtrVal, .var⟩ :: stSur.env } : State) = st5 :=
                rfl
              have h' : runTask p o (508 - 1)
                  (.stmt { stSur with
                    env := ⟨5, surPtrVal, .var⟩ :: stSur.env } pcDecl6) =
                  .ex (.normal stFound) := by
                rw [hst]
                exact hDecl6
              exact h')
          simpa [pcDecl5] using h
        have hDecl4 : runTask p o 509 (.stmt entry pcDecl4) =
            .ex (.normal stFound) := by
          have h := sc_stmt_decl p o 509 (by omega) entry .var 4 pcNcPtrTy
            pcNcInit pcDecl5 ncPtrVal stNc
            (.ex (.normal stFound)) hNcInit
            (by
              have hst : ({ stNc with
                  env := ⟨4, ncPtrVal, .var⟩ :: stNc.env } : State) = st4 :=
                rfl
              have h' : runTask p o (509 - 1)
                  (.stmt { stNc with
                    env := ⟨4, ncPtrVal, .var⟩ :: stNc.env } pcDecl5) =
                  .ex (.normal stFound) := by
                rw [hst]
                exact hDecl5
              exact h')
          simpa [pcDecl4] using h
        have hIte509 : runTask p o 509 (.stmt entry pcEarlyIte) =
            .ex (.normal entry) := by
          have hLoc : runTask p o 507
              (.expr entry pcBodyHighLoc) =
              .ev (.ok (.scalar (.bool true)) entry) := by
            have h := sc_expr_local p o 507 (by omega) entry 3 .bool
              ⟨3, bhVal, .const⟩ hlkEntry3
            simpa [pcBodyHighLoc, bhVal, hbh] using h
          have hUn : evalUn .not (.scalar (.bool true)) =
              .ok (.scalar (.bool false)) := by
            simp [evalUn, Val.asBool?]
          have hNotHigh : runTask p o 508 (.expr entry pcNotHigh) =
              .ev (.ok (.scalar (.bool false)) entry) := by
            have h := sc_expr_unop p o 508 (by omega) entry .bool .not
              pcBodyHighLoc (.scalar (.bool true)) (.scalar (.bool false))
              (by
                have h' : runTask p o (508 - 1) (.expr entry pcBodyHighLoc) =
                    .ev (.ok (.scalar (.bool true)) entry) := by
                  simpa [show 508 - 1 = 507 by omega] using hLoc
                exact h')
              hUn
            simpa [pcNotHigh] using h
          have hSkip508 : runTask p o 508 (.stmt entry pcSkip) =
              .ex (.normal entry) :=
            sc_stmt_skip p o 508 (by omega) entry
          have h := sc_stmt_ite_false p o 509 (by omega) entry pcNotHigh
            pcRetUnit pcSkip (.ex (.normal entry))
            (by
              have h' : runTask p o (509 - 1) (.expr entry pcNotHigh) =
                  .ev (.ok (.scalar (.bool false)) entry) := by
                simpa [show 509 - 1 = 508 by omega] using hNotHigh
              exact h')
            (by
              have h' : runTask p o (509 - 1) (.stmt entry pcSkip) =
                  .ex (.normal entry) := by
                simpa [show 509 - 1 = 508 by omega] using hSkip508
              exact h')
          simpa [pcEarlyIte] using h
        have h := sc_stmt_seq p o 510 (by omega) entry pcEarlyIte pcDecl4
          entry (.ex (.normal stFound)) hIte509 hDecl4
        simpa [pcEarlySeq] using h
      have hdefersFound : stFound.defers = [] := by
        simp [stFound, stOracle, st5, stSur, st4, stNc, entry]
      have hBody510' : runTask p o 510
          (.stmt { entry with defers := [] } f.body) =
          .ex (.normal stFound) := by
        rw [pcFunc_body_eq]
        simpa using hBody510
      have hBlock511 : runTask p o 511
          (.stmt entry (Stmt.block f.span f.body)) =
          .ex (.normal { stFound with defers := entry.defers }) :=
        sc_stmt_block_normal p o 511 (by omega) entry f.span f.body
          stFound hBody510' hdefersFound
      have hBlockEntry : runTask p o 511
          (.stmt { st0 with env := Env.ofParams f.params args0, defers := [] }
            (Stmt.block f.span f.body)) =
          .ex (.normal { stFound with defers := entry.defers }) := by
        rw [← hentry_eq]
        exact hBlock511
      have hCallRun := sc_call_normal_errorUnion_unit p o 512 (by omega) 1
        args0 st0 f scanErrorCodes { stFound with defers := entry.defers }
        hfunc1 hargs_len rfl hBlockEntry
      have hCallRun' : runTask p o 512 (.call 1 args0 st0) =
          .run (.ok (.ok scanErrorTy (.scalar .unit))
            { { stFound with defers := entry.defers } with
              env := st0.env, defers := st0.defers }) := by
        simpa [f, pcFunc_ret_eq] using hCallRun
      have hstFinal : { { stFound with defers := entry.defers } with
          env := st0.env, defers := st0.defers } =
          { initialState with
            heap := policyCheckPostScanHeap pbytes n i0 s, nextAlloc := 4 } := by
        simp [stFound, stOracle, st5, stSur, st0,
          policyCheckStartState, initialState]
      have hCallTask : call policyCheckProgram o 512 1
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 body_start),
           .scalar (.int false 64 close), .scalar (.bool body_high)]
          (policyCheckStartState pbytes n i0) =
          .ok (.ok scanErrorTy (.scalar .unit))
            { { stFound with defers := entry.defers } with
              env := st0.env, defers := st0.defers } := by
        show (runTask policyCheckProgram o 512
          (.call 1 args0 st0)).asRun = _
        have h := hCallRun'
        show (runTask p o 512 (.call 1 args0 st0)).asRun = _
        rw [h]
        rfl
      refine ⟨.ok scanErrorTy (.scalar .unit),
        { { stFound with defers := entry.defers } with
          env := st0.env, defers := st0.defers }, ?_, ?_⟩
      · have hcall' : call policyCheckProgram o 512 1
            [.singlePtr parserPtr parserTy, .scalar (.int false 64 body_start),
             .scalar (.int false 64 close), .scalar (.bool body_high)]
            (policyCheckStartState pbytes n i0) =
            .ok (.ok scanErrorTy (.scalar .unit))
              { { stFound with defers := entry.defers } with
                env := st0.env, defers := st0.defers } := by
          simpa [p, args0, selfVal, bsVal, clVal, bhVal, st0] using hCallTask
        exact hcall'
      · simp only [ite_eq_left hbh]
        rw [show twBodyScan (policyCheckBody pbytes body_start close) = s from hs_def.symm]
        simp [hncFalse, hstFinal]
  · -- body_high = false: early return
    have hbhfalse : body_high = false := by
      cases body_high <;> simp_all
    have hlkEntry3e : Env.lookup entry.env 3 = some ⟨3, bhVal, .const⟩ := by
      simp [entry, env0, bhVal, Env.lookup]
    have hIte509 := hcond_early entry hbhfalse hlkEntry3e 509 (by omega)
    have hbody_early : runTask p o 510 (.stmt entry pcEarlySeq) =
        .ex (.returned (.scalar .unit) entry) := by
      have h := sc_stmt_seq_returned p o 510 (by omega) entry pcEarlyIte
        pcDecl4 (.scalar .unit) entry hIte509
      simpa [pcEarlySeq] using h
    have hdefersEntry : entry.defers = [] := by
      simp [entry]
    have hBody510' : runTask p o 510
        (.stmt { entry with defers := [] } f.body) =
        .ex (.returned (.scalar .unit) entry) := by
      rw [pcFunc_body_eq]
      simpa [hdefersEntry] using hbody_early
    have hBlock511 : runTask p o 511
        (.stmt entry (Stmt.block f.span f.body)) =
        .ex (.returned (.scalar .unit) { entry with defers := entry.defers }) :=
      sc_stmt_block_returned p o 511 (by omega) entry f.span f.body
        (.scalar .unit) entry hBody510' hdefersEntry
    have hBlockEntry : runTask p o 511
        (.stmt { st0 with env := Env.ofParams f.params args0, defers := [] }
          (Stmt.block f.span f.body)) =
        .ex (.returned (.scalar .unit) { entry with defers := entry.defers }) := by
      rw [← hentry_eq]
      exact hBlock511
    have htyOk : (.scalar .unit : Val).hasTy .unit = true := by
      simp [Val.hasTy, Val.ty?, ty_beq_self]
    have htyNot : (.scalar .unit : Val).hasTy
        (.errorUnion scanErrorCodes .unit) = false := by
      have hne1 : (Ty.unit == Ty.errorUnion scanErrorCodes .unit) = false := by
        cases hb : (Ty.unit == Ty.errorUnion scanErrorCodes .unit) with
        | false => rfl
        | true =>
            have he := Ty.eq_sound hb
            cases he
      have hne2 : (Ty.errorUnion scanErrorCodes .unit == Ty.unit) = false := by
        cases hb : (Ty.errorUnion scanErrorCodes .unit == Ty.unit) with
        | false => rfl
        | true =>
            have he := Ty.eq_sound hb
            cases he
      simp [Val.hasTy, Val.ty?, hne1]
    have hretEq : f.ret = .errorUnion scanErrorCodes .unit := by
      simp [f, pcFunc_ret_eq, scanErrorTy]
    have hCallRun := sc_call_errorUnion_ok p o 512 (by omega) 1 args0 st0 f
      scanErrorCodes .unit (.scalar .unit)
      { entry with defers := entry.defers }
      hfunc1 hargs_len hretEq htyOk htyNot hBlockEntry
    have hCallRun' : runTask p o 512 (.call 1 args0 st0) =
        .run (.ok (.ok scanErrorTy (.scalar .unit))
          { { entry with defers := entry.defers } with
            env := st0.env, defers := st0.defers }) := by
      simpa [f, pcFunc_ret_eq, scanErrorTy] using hCallRun
    have hrestore : { { entry with defers := entry.defers } with
        env := st0.env, defers := st0.defers } = st0 := by
      simp [entry, st0, policyCheckStartState, initialState]
    have hCallTask : call policyCheckProgram o 512 1
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 body_start),
         .scalar (.int false 64 close), .scalar (.bool body_high)]
        (policyCheckStartState pbytes n i0) =
        .ok (.ok scanErrorTy (.scalar .unit))
          { { entry with defers := entry.defers } with
            env := st0.env, defers := st0.defers } := by
      show (runTask policyCheckProgram o 512
        (.call 1 args0 st0)).asRun = _
      have h := hCallRun'
      show (runTask p o 512 (.call 1 args0 st0)).asRun = _
      rw [h]
      rfl
    refine ⟨.ok scanErrorTy (.scalar .unit),
      { { entry with defers := entry.defers } with
        env := st0.env, defers := st0.defers }, ?_, ?_⟩
    · have hcall' : call policyCheckProgram o 512 1
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 body_start),
           .scalar (.int false 64 close), .scalar (.bool body_high)]
          (policyCheckStartState pbytes n i0) =
          .ok (.ok scanErrorTy (.scalar .unit))
            { { entry with defers := entry.defers } with
              env := st0.env, defers := st0.defers } := by
        simpa [p, args0, selfVal, bsVal, clVal, bhVal, st0] using hCallTask
      exact hcall'
    · simp only [ite_eq_right hbh]
      rw [hrestore]
      simp [st0, policyCheckStartState]

/-! ## Witnesses -/

def policyCheckScanOracle (pbytes : Nat → UInt8) (n i0 body_start close : Nat) :
    ExternOracle :=
  { call := fun fid _ _ =>
      if fid = 1000 then
        some (.ok (.scalar (.int false 32
            (twBodyScan (policyCheckBody pbytes body_start close)).flags),
          policyCheckPostScanHeap pbytes n i0
            (twBodyScan (policyCheckBody pbytes body_start close))))
      else none }

def witnessCleanBytes : Nat → UInt8 := fun j => if j = 0 then 0x61 else 0

def witnessNoncharBytes : Nat → UInt8 := fun j =>
  if j = 0 then 0xEF else if j = 1 then 0xBF else if j = 2 then 0xBE else 0

theorem witness_policyCheck_early :
    ∃ v st,
      call policyCheckProgram
        (policyCheckScanOracle witnessCleanBytes 1 0 0 1)
        512 1
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 64 1), .scalar (.bool false)]
        (policyCheckStartState witnessCleanBytes 1 0) = .ok v st ∧
      v = .ok scanErrorTy (.scalar .unit) ∧
      st = policyCheckStartState witnessCleanBytes 1 0 := by
  have h := policyCheck_program_denotation witnessCleanBytes 1 0 0 1 false
    (policyCheckScanOracle witnessCleanBytes 1 0 0 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [policyCheckScanOracle])
  obtain ⟨v, st, hcall, hcond⟩ := h
  exact ⟨v, st, hcall, by simpa using hcond⟩

theorem witness_policyCheck_clean_scan :
    ∃ v st,
      call policyCheckProgram
        (policyCheckScanOracle witnessCleanBytes 1 0 0 1)
        512 1
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 64 1), .scalar (.bool true)]
        (policyCheckStartState witnessCleanBytes 1 0) = .ok v st ∧
      v = .ok scanErrorTy (.scalar .unit) ∧
      st = { initialState with
        heap := policyCheckPostScanHeap witnessCleanBytes 1 0
          (twBodyScan (policyCheckBody witnessCleanBytes 0 1)),
        nextAlloc := 4 } := by
  have hs : twBodyScan (policyCheckBody witnessCleanBytes 0 1) =
      ⟨false, false, 0, 18446744073709551615⟩ := by
    have hbody : policyCheckBody witnessCleanBytes 0 1 = [0x61] := by
      decide
    unfold twBodyScan
    rw [hbody]
    rw [twScanFrom_skip (b := 0x61) (t := []) (by decide)]
    simp
  have h := policyCheck_program_denotation witnessCleanBytes 1 0 0 1 true
    (policyCheckScanOracle witnessCleanBytes 1 0 0 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [policyCheckScanOracle])
  obtain ⟨v, st, hcall, hcond⟩ := h
  refine ⟨v, st, hcall, ?_⟩
  simpa [hs] using hcond

theorem witness_policyCheck_noncharacter :
    ∃ v st,
      call policyCheckProgram
        (policyCheckScanOracle witnessNoncharBytes 3 0 0 3)
        512 1
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 0),
         .scalar (.int false 64 3), .scalar (.bool true)]
        (policyCheckStartState witnessNoncharBytes 3 0) = .ok v st ∧
      v = .err scanErrorTy refusedCode ∧
      st = { initialState with
        heap := policyCheckFailHeap witnessNoncharBytes 3 0 0
          ⟨true, false, 0, 18446744073709551615⟩,
        nextAlloc := 4 } := by
  have hs : twBodyScan (policyCheckBody witnessNoncharBytes 0 3) =
      ⟨true, false, 0, 18446744073709551615⟩ := by
    have hbody : policyCheckBody witnessNoncharBytes 0 3 =
        [0xEF, 0xBF, 0xBE] := by
      decide
    unfold twBodyScan
    rw [hbody]
    rw [twScanFrom_three (b0 := 0xEF) (b1 := 0xBF) (b2 := 0xBE) (t := [])
      (by decide) (by decide) (by decide)]
    have hnc : LeanLLVM.JSON.IsNoncharacter (cp3 0xEF 0xBF 0xBE) = true := by
      rfl
    rw [ite_eq_left hnc]
    simp
  have h := policyCheck_program_denotation witnessNoncharBytes 3 0 0 3 true
    (policyCheckScanOracle witnessNoncharBytes 3 0 0 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [policyCheckScanOracle])
  obtain ⟨v, st, hcall, hcond⟩ := h
  refine ⟨v, st, hcall, ?_⟩
  simpa [hs] using hcond

#print axioms policyCheck_program_denotation
#print axioms witness_policyCheck_early
#print axioms witness_policyCheck_clean_scan
#print axioms witness_policyCheck_noncharacter

end Zjson.Theory.ZigSubset.SourceClosure
