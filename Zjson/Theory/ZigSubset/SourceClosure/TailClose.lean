/-
Source denotation of the shipped `Parser.tailClose` slice
(`python/src/zigolean_fused_ext.zig:524-538`): the bounded tail scan returns
at the closing quote, skips one escaped byte with `j += 2`, and otherwise
advances by one until it falls past the document and refuses with
`sink.reason_unexpected_end` at `self.i`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

/-! ## Source model -/

/-- Fuel-indexed tail scan. `none` is the source's `self.fail(...)` exit. -/
def tailCloseModelAux (d : Nat → UInt8) (n : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fm + 1, j =>
      if j < n then
        if d j = (0x22 : UInt8) then some j
        else if d j = (0x5C : UInt8) then tailCloseModelAux d n fm (j + 2)
        else tailCloseModelAux d n fm (j + 1)
      else none

def tailCloseModel (d : Nat → UInt8) (n start : Nat) : Option Nat :=
  tailCloseModelAux d n (n - start + 1) start

def tailCloseFuel (n : Nat) : Nat := 256 * (n + 2)

/-- The final heap of the refusal path: reason 1 at 40, offset `i0` at 48,
and `depth = false` at 56. -/
def tailCloseFailHeap (pbytes : Nat → UInt8) (n i0 : Nat) : Heap :=
  parserHeapWrite
    (parserHeapWrite
      (parserHeapWrite (parserDocHeap pbytes n i0) 0 40 1 4)
      0 48 i0 8)
    0 56 0 1

/-! ## Program pieces -/

private abbrev s := scSpan
private def docTy : Ty := .manyPtr true Ty.u8
private def selfTy : Ty := parserPtrTy
private def selfVal : Val := .singlePtr parserPtr parserTy
private def startVal (start : Nat) : Val := .scalar (.int false 64 start)
private def jVal (j : Nat) : Val := .scalar (.int false 64 j)
private def nVal (n : Nat) : Val := .scalar (.int false 64 n)
private def cVal (c : Nat) : Val := .scalar (.int false 8 c)

private def selfE : Expr := .local s 0 selfTy
private def startLoc : Expr := .local s 1 Ty.u64
private def dLoc : Expr := .local s 2 docTy
private def nLoc : Expr := .local s 3 Ty.u64
private def jLoc : Expr := .local s 4 Ty.u64
private def cLoc : Expr := .local s 5 Ty.u8
private def docE : Expr := .field s docTy selfE "doc"
private def nE : Expr := .field s Ty.u64 selfE "n"
private def iE : Expr := .field s Ty.u64 selfE "i"
private def cE : Expr :=
  .index s Ty.u8 dLoc (.cast s .intCast Ty.usize jLoc)
private def condJ : Expr := .binop s .bool .lt jLoc nLoc
private def condQuote : Expr :=
  .binop s .bool .eq cLoc (.intLit s Ty.u8 0x22)
private def condBack : Expr :=
  .binop s .bool .eq cLoc (.intLit s Ty.u8 0x5C)
private def backAssign : Stmt :=
  .assign s 4 (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 2))
private def backBranch : Stmt := .seq s backAssign (.cont s)
private def incJ : Stmt :=
  .seq s (.assign s 4 (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 1)))
    (.skip s)
private def afterQuote : Stmt :=
  .seq s (.ite s condQuote (.ret s jLoc) (.skip s))
    (.seq s (.ite s condBack backBranch (.skip s)) incJ)
private def whileBody : Stmt := .decl s .const 5 Ty.u8 cE afterQuote
private def whileS : Stmt := .while s condJ none whileBody
private def failCall : Expr :=
  .call s 0 scanErrorTy
    [selfE, .comptimeConst s Ty.cInt "reason_unexpected_end", iE]
private def failRet : Stmt := .ret s failCall
private def whileRet : Stmt := .seq s whileS failRet
private def declJ : Stmt := .decl s .var 4 Ty.u64 startLoc whileRet
private def declN : Stmt := .decl s .const 3 Ty.u64 nE declJ
private def declD : Stmt := .decl s .const 2 docTy docE declN

private theorem tailCloseFunc_body_eq : tailCloseFunc.body = declD := rfl

/-! ## Environments -/

private def tlEntryEnv (start : Nat) : Env :=
  [⟨0, selfVal, .const⟩, ⟨1, startVal start, .const⟩]

private def tlDEnv (start : Nat) : Env :=
  [⟨2, docVal, .const⟩, ⟨0, selfVal, .const⟩,
   ⟨1, startVal start, .const⟩]

private def tlNEnv (start n : Nat) : Env :=
  [⟨3, nVal n, .const⟩, ⟨2, docVal, .const⟩,
   ⟨0, selfVal, .const⟩, ⟨1, startVal start, .const⟩]

private def tlBaseEnv (start n j : Nat) : Env :=
  [⟨4, jVal j, .var⟩, ⟨3, nVal n, .const⟩, ⟨2, docVal, .const⟩,
   ⟨0, selfVal, .const⟩, ⟨1, startVal start, .const⟩]

private def tlEnv (start n j : Nat) (extra : Env) : Env :=
  extra ++ tlBaseEnv start n j

private def tlExtraOk (extra : Env) : Prop :=
  ∀ b, b ∈ extra → b.id = 5

private def tlCBind (c : Nat) : Binding :=
  ⟨5, cVal c, .const⟩

private def tlState (pbytes : Nat → UInt8) (n i0 start j : Nat)
    (extra : Env) : State :=
  { initialState with heap := parserDocHeap pbytes n i0, env := tlEnv start n j extra }

private def tlEntryState (pbytes : Nat → UInt8) (n i0 start : Nat) : State :=
  { initialState with heap := parserDocHeap pbytes n i0, env := tlEntryEnv start }

private theorem lookup_append (a b : Env) (x : LocalId) :
    Env.lookup (a ++ b) x =
      match Env.lookup a x with
      | some v => some v
      | none => Env.lookup b x := by
  induction a with
  | nil => simp [Env.lookup]
  | cons h t ih =>
      simp only [List.cons_append, Env.lookup]
      by_cases hx : h.id = x
      · simp [hx]
      · simp [hx, ih]

private theorem env_assign_append_none (a b : Env) (x : LocalId) (v : Val)
    (h : Env.lookup a x = none) :
    Env.assign? (a ++ b) x v =
      match Env.assign? b x v with
      | .ok b' => .ok (a ++ b')
      | .error e => .error e := by
  induction a with
  | nil =>
      simp only [List.nil_append]
      cases Env.assign? b x v <;> rfl
  | cons hd tl ih =>
      have hne : hd.id ≠ x := by
        intro heq
        simp [Env.lookup, heq] at h
      have htl : Env.lookup tl x = none := by
        simpa [Env.lookup, hne] using h
      rw [List.cons_append, Env.assign?, if_neg hne]
      rw [ih htl]
      cases Env.assign? b x v with
      | ok bs' => simp
      | error e => simp

private theorem tlExtra_none (extra : Env) (h : tlExtraOk extra)
    (x : LocalId) (hx : x ≠ 5) : Env.lookup extra x = none := by
  induction extra with
  | nil => rfl
  | cons b rest ih =>
      have hb : b.id = 5 := h b (by simp)
      have hrest : tlExtraOk rest :=
        fun d hd => h d (by simp [hd])
      have hne : b.id ≠ x := by
        intro hbx
        apply hx
        rw [← hbx, hb]
      simp [Env.lookup, hne, ih hrest]

private theorem tlEnv_lookup_base (start n j : Nat) (extra : Env)
    (h : tlExtraOk extra) (x : LocalId) (hx : x ≠ 5) :
    Env.lookup (tlEnv start n j extra) x =
      Env.lookup (tlBaseEnv start n j) x := by
  rw [tlEnv, lookup_append, tlExtra_none extra h x hx]

private theorem tlEnv_lookup0 (start n j : Nat) (extra : Env)
    (h : tlExtraOk extra) :
    Env.lookup (tlEnv start n j extra) 0 =
      some ⟨0, selfVal, .const⟩ := by
  rw [tlEnv_lookup_base start n j extra h 0 (by decide)]
  simp [tlBaseEnv, Env.lookup]

private theorem tlEnv_lookup1 (start n j : Nat) (extra : Env)
    (h : tlExtraOk extra) :
    Env.lookup (tlEnv start n j extra) 1 =
      some ⟨1, startVal start, .const⟩ := by
  rw [tlEnv_lookup_base start n j extra h 1 (by decide)]
  simp [tlBaseEnv, Env.lookup]

private theorem tlEnv_lookup2 (start n j : Nat) (extra : Env)
    (h : tlExtraOk extra) :
    Env.lookup (tlEnv start n j extra) 2 =
      some ⟨2, docVal, .const⟩ := by
  rw [tlEnv_lookup_base start n j extra h 2 (by decide)]
  simp [tlBaseEnv, Env.lookup]

private theorem tlEnv_lookup3 (start n j : Nat) (extra : Env)
    (h : tlExtraOk extra) :
    Env.lookup (tlEnv start n j extra) 3 =
      some ⟨3, nVal n, .const⟩ := by
  rw [tlEnv_lookup_base start n j extra h 3 (by decide)]
  simp [tlBaseEnv, Env.lookup]

private theorem tlEnv_lookup4 (start n j : Nat) (extra : Env)
    (h : tlExtraOk extra) :
    Env.lookup (tlEnv start n j extra) 4 =
      some ⟨4, jVal j, .var⟩ := by
  rw [tlEnv_lookup_base start n j extra h 4 (by decide)]
  simp [tlBaseEnv, Env.lookup]

private theorem tlExtraOk_cons5 (c : Nat) (extra : Env)
    (h : tlExtraOk extra) : tlExtraOk (tlCBind c :: extra) := by
  intro b hb
  simp only [List.mem_cons] at hb
  cases hb with
  | inl heq => subst heq; rfl
  | inr hin => exact h b hin

private theorem tlEnv_lookup5_head (start n j c : Nat) (extra : Env) :
    Env.lookup (tlEnv start n j (tlCBind c :: extra)) 5 =
      some (tlCBind c) := by
  rw [tlEnv, lookup_append]
  simp [tlCBind, Env.lookup]

private theorem tlEnv_assign4 (start n j j' : Nat) (extra : Env)
    (h : tlExtraOk extra) :
    Env.assign? (tlEnv start n j extra) 4 (jVal j') =
      .ok (tlEnv start n j' extra) := by
  have hnone : Env.lookup extra 4 = none := tlExtra_none extra h 4 (by decide)
  rw [tlEnv, env_assign_append_none extra (tlBaseEnv start n j) 4 (jVal j') hnone]
  have hb : Env.assign? (tlBaseEnv start n j) 4 (jVal j') =
      .ok (tlBaseEnv start n j') := by
    simp [tlBaseEnv, Env.assign?]
  rw [hb]
  rfl

private theorem tlEntryEnv_lookup0 (start : Nat) :
    Env.lookup (tlEntryEnv start) 0 = some ⟨0, selfVal, .const⟩ := by
  simp [tlEntryEnv, Env.lookup]

private theorem tlEntryEnv_lookup1 (start : Nat) :
    Env.lookup (tlEntryEnv start) 1 = some ⟨1, startVal start, .const⟩ := by
  simp [tlEntryEnv, Env.lookup]

private theorem tlDEnv_lookup0 (start : Nat) :
    Env.lookup (tlDEnv start) 0 = some ⟨0, selfVal, .const⟩ := by
  simp [tlDEnv, Env.lookup]

private theorem tlDEnv_lookup1 (start : Nat) :
    Env.lookup (tlDEnv start) 1 = some ⟨1, startVal start, .const⟩ := by
  simp [tlDEnv, Env.lookup]

private theorem tlNEnv_lookup0 (start n : Nat) :
    Env.lookup (tlNEnv start n) 0 = some ⟨0, selfVal, .const⟩ := by
  simp [tlNEnv, Env.lookup]

private theorem tlNEnv_lookup1 (start n : Nat) :
    Env.lookup (tlNEnv start n) 1 = some ⟨1, startVal start, .const⟩ := by
  simp [tlNEnv, Env.lookup]

/-! ## Refusal writer facts for the shared `fail` function -/

private theorem phw_lookup_some (h : Heap) (id : Nat)
    (base v n : Nat) (a : Alloc) (hlook : h.lookup id = some a) :
    ∃ a', (parserHeapWrite h id base v n).lookup id = some a' ∧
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
  simp [parserHeapWrite, hlook, a', Heap.setAlloc, Heap.lookup]

private theorem tl_writeVal_cInt (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 32)
    (hbound : base + 4 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } Ty.cInt h 0 (.scalar (.int true 32 val)) =
      .ok (parserHeapWrite h 0 base val 4) := by
  have hmax : val ≤ 2 ^ 32 - 1 := by omega
  have hbytes : Ty.cInt.byteSize? = some 4 := rfl
  have hcore : (Zjson.Core.Ty.u32).bytes = 4 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } h 0 = none := by
    unfold Ptr.writeFault?
    simp [hlook, hcore, hbound]
  have hwrite :
      Ptr.write?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h 0 base val 4 0) := by
    unfold Ptr.write?
    simp [hcore, hfault]
  have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
    h 0 a hlook base val 4 0 (by omega)
  have hloop' : Ptr.storeLoop h 0 base val 4 0 =
      parserHeapWrite h 0 base val 4 := by
    rw [hloop]
    simp [parserHeapWrite, hlook]
  unfold PtrOps.writeVal?
  simp only [hbytes, Val.asNat?, Ty.maxValue?]
  rw [if_pos hcore.symm]
  rw [if_pos hmax]
  have hwrite' :
      Ptr.write?
        { alloc := 0, offset := base, elem := .u32, isConst := false,
          many := false } h 0 val =
        .ok (Ptr.storeLoop h 0 base val 4 0) := hwrite
  rw [hwrite']
  simp [hloop']

private theorem tl_writeVal_u64 (h : Heap) (base val : Nat) (a : Alloc)
    (hlook : h.lookup 0 = some a) (hval : val < 2 ^ 64)
    (hbound : base + 8 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .u64, isConst := false,
          many := false } Ty.u64 h 0 (.scalar (.int false 64 val)) =
      .ok (parserHeapWrite h 0 base val 8) :=
  writeVal_u64_at h 0 base val a hlook hval hbound

private theorem tl_writeVal_bool (h : Heap) (base : Nat) (a : Alloc) (b : Bool)
    (hlook : h.lookup 0 = some a) (hbound : base + 1 ≤ a.extent) :
    PtrOps.writeVal?
        { alloc := 0, offset := base, elem := .bool, isConst := false,
          many := false } Ty.bool h 0 (.scalar (.bool b)) =
      .ok (parserHeapWrite h 0 base (if b then 1 else 0) 1) := by
  have hbytes : Ty.bool.byteSize? = some 1 := rfl
  have hcore : (Zjson.Core.Ty.bool).bytes = 1 := rfl
  have hfault :
      Ptr.writeFault?
        { alloc := 0, offset := base, elem := .bool, isConst := false,
          many := false } h 0 = none := by
    unfold Ptr.writeFault?
    simp [hlook, hcore, hbound]
  cases b with
  | false =>
      unfold PtrOps.writeVal?
      simp only [hbytes, Val.asNat?, Ty.maxValue?, hcore,
        Bool.false_eq_true, if_false, if_true]
      have hwrite :
          Ptr.write?
            { alloc := 0, offset := base, elem := .bool, isConst := false,
              many := false } h 0 0 =
            .ok (Ptr.storeLoop h 0 base 0 1 0) := by
        unfold Ptr.write?
        simp [hcore, hfault]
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
      simp only [hbytes, Val.asNat?, Ty.maxValue?, hcore, if_true]
      have hwrite :
          Ptr.write?
            { alloc := 0, offset := base, elem := .bool, isConst := false,
              many := false } h 0 1 =
            .ok (Ptr.storeLoop h 0 base 1 1 0) := by
        unfold Ptr.write?
        simp [hcore, hfault]
      have hloop := Zjson.Theory.ZigSubset.MemoryModel.z0_storeLoop_eq
        h 0 a hlook base 1 1 0 (by omega)
      have hloop' : Ptr.storeLoop h 0 base 1 1 0 =
          parserHeapWrite h 0 base 1 1 := by
        rw [hloop]
        simp [parserHeapWrite, hlook]
      rw [hwrite]
      simp [hloop']

private theorem tl_storePtrField_refusal (p : Program) (h : Heap) (a : Alloc)
    (hlayout : p.layout = parserErrorLayout)
    (hlook : h.lookup 0 = some a) (hext : a.extent = 72)
    (reason offset : Nat) (depth : Bool)
    (hr : reason < 2 ^ 32) (ho : offset < 2 ^ 64) :
    storePtrField? p parserPtr parserTy "refusal"
        (.strct refusalTy
          [("reason", .scalar (.int true 32 reason)),
           ("offset", .scalar (.int false 64 offset)),
           ("depth", .scalar (.bool depth))]) h =
      .ok (parserHeapWrite (parserHeapWrite (parserHeapWrite h 0 40 reason 4) 0 48 offset 8)
        0 56 (if depth then 1 else 0) 1) := by
  have h1look : h.lookup 0 = some a := hlook
  have hbound1 : 40 + 4 ≤ a.extent := by omega
  have hw1 := tl_writeVal_cInt h 40 reason a hlook hr hbound1
  obtain ⟨a1, hlook1, hext1⟩ :=
    phw_lookup_some h 0 40 reason 4 a hlook
  have hbound2 : 48 + 8 ≤ a1.extent := by omega
  have hw2 := tl_writeVal_u64 (parserHeapWrite h 0 40 reason 4) 48 offset
    a1 hlook1 ho hbound2
  obtain ⟨a2, hlook2, hext2⟩ :=
    phw_lookup_some (parserHeapWrite h 0 40 reason 4) 0 48 offset 8 a1 hlook1
  have hbound3 : 56 + 1 ≤ a2.extent := by omega
  have hw3 := tl_writeVal_bool
    (parserHeapWrite (parserHeapWrite h 0 40 reason 4) 0 48 offset 8) 56
    a2 depth hlook2 hbound3
  simp [storePtrField?, writeStructFields?, hlayout, parserErrorLayout,
    parserLayoutEntry, refusalLayoutEntry, parserTy, refusalTy, parserPtr,
    LayoutTable.lookup, lookupPair?, Ty.toCoreTy?, Ty.byteSize?,
    Ty.maxValue?, Ty.cInt, Ty.u64, Val.field?, ty_beq_self,
    liftAccessExcept]
  rw [hw1]
  simp only [liftAccessExcept]
  rw [hw2]
  simp only [liftAccessExcept]
  rw [hw3]

/-! ## Refusal call and condition evaluation -/

private theorem tlFailCall_run (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc : p.func? 0 = some failFunc)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hi : i0 < 2 ^ 64)
    (st : State) (hheap : st.heap = parserDocHeap pbytes n i0)
    (F : Nat) (hF : 100 ≤ F) :
    runTask p o F
        (.call 0 [selfVal, .scalar (.int true 32 1),
          .scalar (.int false 64 i0)] st) =
      .run (.ok (.err scanErrorTy refusedCode)
        { st with heap := tailCloseFailHeap pbytes n i0 }) := by
  let f : Func := failFunc
  let selfArg : Val := selfVal
  let reasonArg : Val := .scalar (.int true 32 1)
  let offsetArg : Val := .scalar (.int false 64 i0)
  let args : List Val := [selfArg, reasonArg, offsetArg]
  let entry : State :=
    { st with env := Env.ofParams f.params args, defers := [] }
  let depthVal : Val := .scalar (.bool false)
  let stStored : State :=
    { entry with heap := tailCloseFailHeap pbytes n i0 }
  have hlook0 : Env.lookup entry.env 0 = some ⟨0, selfArg, .const⟩ := by
    simp [entry, args, f, failFunc, Env.ofParams, selfArg, reasonArg,
      offsetArg, Env.lookup]
  have hlook1 : Env.lookup entry.env 1 = some ⟨1, reasonArg, .const⟩ := by
    simp [entry, args, f, failFunc, Env.ofParams, selfArg, reasonArg,
      offsetArg, Env.lookup]
  have hlook2 : Env.lookup entry.env 2 = some ⟨2, offsetArg, .const⟩ := by
    simp [entry, args, f, failFunc, Env.ofParams, selfArg, reasonArg,
      offsetArg, Env.lookup]
  have hbase : runTask p o (F - 4)
      (.expr entry (.local s 0 parserPtrTy)) =
      .ev (.ok selfArg entry) := by
    have h := sc_expr_local p o (F - 4) (by omega) entry 0 parserPtrTy
      ⟨0, selfArg, .const⟩ hlook0
    simpa [s] using h
  have hReason : runTask p o (F - 6)
      (.expr entry (.local s 1 Ty.cInt)) =
      .ev (.ok reasonArg entry) := by
    have h := sc_expr_local p o (F - 6) (by omega) entry 1 Ty.cInt
      ⟨1, reasonArg, .const⟩ hlook1
    simpa [s] using h
  have hOffset : runTask p o (F - 7)
      (.expr entry (.local s 2 Ty.u64)) =
      .ev (.ok offsetArg entry) := by
    have h := sc_expr_local p o (F - 7) (by omega) entry 2 Ty.u64
      ⟨2, offsetArg, .const⟩ hlook2
    simpa [s] using h
  have hDepth : runTask p o (F - 8)
      (.expr entry (.boolLit s false)) =
      .ev (.ok depthVal entry) := by
    have h := sc_expr_boolLit p o (F - 8) (by omega) entry false
    simpa [depthVal, s] using h
  have hNil : runTask p o (F - 8) (.args entry []) =
      .evArgs (.ok [] entry) :=
    sc_args_nil p o (F - 8) (by omega) entry
  have hArgsDepth : runTask p o (F - 7)
      (.args entry [.boolLit s false]) =
      .evArgs (.ok [depthVal] entry) :=
    sc_args_cons p o (F - 7) (by omega) entry (.boolLit s false) []
      depthVal entry [] entry
      (by
        have h' : runTask p o (F - 7 - 1)
            (.expr entry (.boolLit s false)) =
            .ev (.ok depthVal entry) := by
          simpa [show F - 7 - 1 = F - 8 by omega, s] using hDepth
        exact h')
      (by
        have h' : runTask p o (F - 7 - 1) (.args entry []) =
            .evArgs (.ok [] entry) := by
          simpa [show F - 7 - 1 = F - 8 by omega] using hNil
        exact h')
  have hArgsOffset : runTask p o (F - 6)
      (.args entry [.local s 2 Ty.u64, .boolLit s false]) =
      .evArgs (.ok [offsetArg, depthVal] entry) :=
    sc_args_cons p o (F - 6) (by omega) entry (.local s 2 Ty.u64)
      [.boolLit s false] offsetArg entry [depthVal] entry
      (by
        have h' : runTask p o (F - 6 - 1)
            (.expr entry (.local s 2 Ty.u64)) =
            .ev (.ok offsetArg entry) := by
          simpa [show F - 6 - 1 = F - 7 by omega, s] using hOffset
        exact h')
      (by
        have h' : runTask p o (F - 6 - 1)
            (.args entry [.boolLit s false]) =
            .evArgs (.ok [depthVal] entry) := by
          simpa [show F - 6 - 1 = F - 7 by omega, s] using hArgsDepth
        exact h')
  have hArgsAll : runTask p o (F - 5)
      (.args entry
        [.local s 1 Ty.cInt, .local s 2 Ty.u64, .boolLit s false]) =
      .evArgs (.ok [reasonArg, offsetArg, depthVal] entry) :=
    sc_args_cons p o (F - 5) (by omega) entry (.local s 1 Ty.cInt)
      [.local s 2 Ty.u64, .boolLit s false] reasonArg entry
      [offsetArg, depthVal] entry
      (by
        have h' : runTask p o (F - 5 - 1)
            (.expr entry (.local s 1 Ty.cInt)) =
            .ev (.ok reasonArg entry) := by
          simpa [show F - 5 - 1 = F - 6 by omega, s] using hReason
        exact h')
      (by
        have h' : runTask p o (F - 5 - 1)
            (.args entry [.local s 2 Ty.u64, .boolLit s false]) =
            .evArgs (.ok [offsetArg, depthVal] entry) := by
          simpa [show F - 5 - 1 = F - 6 by omega, s] using hArgsOffset
        exact h')
  let refusalVal : Val :=
    .strct refusalTy
      [("reason", reasonArg), ("offset", offsetArg), ("depth", depthVal)]
  have hStruct : runTask p o (F - 4)
      (.expr entry
        (.structLit s refusalTy
          [("reason", .local s 1 Ty.cInt),
           ("offset", .local s 2 Ty.u64),
           ("depth", .boolLit s false)])) =
      .ev (.ok refusalVal entry) := by
    have h := sc_expr_structLit p o (F - 4) (by omega) entry refusalTy
      [("reason", .local s 1 Ty.cInt),
       ("offset", .local s 2 Ty.u64),
       ("depth", .boolLit s false)]
      [reasonArg, offsetArg, depthVal] entry
      (by
        have h' : runTask p o (F - 4 - 1)
            (.args entry
              [.local s 1 Ty.cInt, .local s 2 Ty.u64, .boolLit s false]) =
            .evArgs (.ok [reasonArg, offsetArg, depthVal] entry) := by
          simpa [show F - 4 - 1 = F - 5 by omega, s] using hArgsAll
        exact h')
    simpa [refusalVal, s] using h
  have hStoreResult : storePtrField? p parserPtr parserTy "refusal"
      refusalVal entry.heap =
      .ok (tailCloseFailHeap pbytes n i0) := by
    have hlookHeap : entry.heap.lookup 0 =
        some (parserDocAlloc pbytes n i0) := by
      rw [show entry.heap = parserDocHeap pbytes n i0 by
        simp [entry, hheap]]
      exact parserDocHeap_lookup0 pbytes n i0
    have hstore := tl_storePtrField_refusal p entry.heap
      (parserDocAlloc pbytes n i0) hlayout hlookHeap rfl 1 i0 false
      (by decide) hi
    simpa [tailCloseFailHeap, refusalVal, reasonArg, offsetArg, depthVal,
      parserDocAlloc, entry, hheap] using hstore
  have hStoreStmt : runTask p o (F - 3)
      (.stmt entry
        (.storeField s (.local s 0 parserPtrTy) "refusal"
          (.structLit s refusalTy
            [("reason", .local s 1 Ty.cInt),
             ("offset", .local s 2 Ty.u64),
             ("depth", .boolLit s false)]))) =
      .ex (.normal stStored) := by
    have h := sc_stmt_storeField_ptr p o (F - 3) (by omega) entry
      0 parserPtrTy "refusal"
      (.structLit s refusalTy
        [("reason", .local s 1 Ty.cInt),
         ("offset", .local s 2 Ty.u64),
         ("depth", .boolLit s false)])
      parserPtr parserTy refusalVal entry entry ⟨0, selfArg, .const⟩ _
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr entry (.local scSpan 0 parserPtrTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) entry) := by
          simpa [show F - 3 - 1 = F - 4 by omega, s, scSpan, selfArg,
            selfVal] using hbase
        exact h')
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr entry
              (.structLit s refusalTy
                [("reason", .local s 1 Ty.cInt),
                 ("offset", .local s 2 Ty.u64),
                 ("depth", .boolLit s false)])) =
            .ev (.ok refusalVal entry) := by
          simpa [show F - 3 - 1 = F - 4 by omega] using hStruct
        exact h')
      hlook0 hStoreResult
    simpa [stStored, entry, s] using h
  have hErrExpr : runTask p o (F - 4)
      (.expr stStored (.errLit s scanErrorTy refusedCode)) =
      .ev (.ok (.err scanErrorTy refusedCode) stStored) :=
    sc_expr_errLit p o (F - 4) (by omega) stStored scanErrorTy refusedCode
  have hRetStmt : runTask p o (F - 3)
      (.stmt stStored (.ret s (.errLit s scanErrorTy refusedCode))) =
      .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
    have h := sc_stmt_ret p o (F - 3) (by omega) stStored
      (.errLit s scanErrorTy refusedCode) (.err scanErrorTy refusedCode)
      stStored
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr stStored (.errLit s scanErrorTy refusedCode)) =
            .ev (.ok (.err scanErrorTy refusedCode) stStored) := by
          simpa [show F - 3 - 1 = F - 4 by omega, s] using hErrExpr
        exact h')
    simpa [s] using h
  have hBody : runTask p o (F - 2)
      (.stmt entry
        (.seq s
          (.storeField s (.local s 0 parserPtrTy) "refusal"
            (.structLit s refusalTy
              [("reason", .local s 1 Ty.cInt),
               ("offset", .local s 2 Ty.u64),
               ("depth", .boolLit s false)]))
          (.ret s (.errLit s scanErrorTy refusedCode)))) =
      .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
    have h := sc_stmt_seq p o (F - 2) (by omega) entry
      (.storeField s (.local s 0 parserPtrTy) "refusal"
        (.structLit s refusalTy
          [("reason", .local s 1 Ty.cInt),
           ("offset", .local s 2 Ty.u64),
           ("depth", .boolLit s false)]))
      (.ret s (.errLit s scanErrorTy refusedCode))
      stStored
      (.ex (.returned (.err scanErrorTy refusedCode) stStored))
      (by
        have h' : runTask p o (F - 2 - 1)
            (.stmt entry
              (.storeField s (.local s 0 parserPtrTy) "refusal"
                (.structLit s refusalTy
                  [("reason", .local s 1 Ty.cInt),
                   ("offset", .local s 2 Ty.u64),
                   ("depth", .boolLit s false)]))) =
            .ex (.normal stStored) := by
          simpa [show F - 2 - 1 = F - 3 by omega, s] using hStoreStmt
        exact h')
      (by
        have h' : runTask p o (F - 2 - 1)
            (.stmt stStored
              (.ret s (.errLit s scanErrorTy refusedCode))) =
            .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
          simpa [show F - 2 - 1 = F - 3 by omega, s] using hRetStmt
        exact h')
    simpa [s] using h
  have hblock : runTask p o (F - 1)
      (.stmt { st with env := Env.ofParams f.params args, defers := [] }
        (Stmt.block f.span f.body)) =
      .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
    have hb : runTask p o (F - 1 - 1)
        (.stmt { { st with env := Env.ofParams f.params args, defers := [] }
          with defers := [] } f.body) =
        .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
      have hentry : ({ st with env := Env.ofParams f.params args, defers := [] } : State) =
          entry := rfl
      have h' : runTask p o (F - 2)
          (.stmt entry f.body) =
          .ex (.returned (.err scanErrorTy refusedCode) stStored) := by
        have hbdy : f.body =
            .seq s
              (.storeField s (.local s 0 parserPtrTy) "refusal"
                (.structLit s refusalTy
                  [("reason", .local s 1 Ty.cInt),
                   ("offset", .local s 2 Ty.u64),
                   ("depth", .boolLit s false)]))
              (.ret s (.errLit s scanErrorTy refusedCode)) := rfl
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
      { st with heap := tailCloseFailHeap pbytes n i0 } := by
    simp [stStored, entry]
  simpa [args, selfArg, reasonArg, offsetArg, hstate] using hcall

private theorem runTlCond (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j : Nat) (extra : Env)
    (hextra : tlExtraOk extra)
    (F : Nat) (hF : 20 ≤ F) :
    runTask p o F (.expr (tlState pbytes n i0 start j extra) condJ) =
      .ev (.ok (.scalar (.bool (decide (j < n))))
        (tlState pbytes n i0 start j extra)) := by
  let st : State := tlState pbytes n i0 start j extra
  have hJ : runTask p o (F - 1) (.expr st jLoc) =
      .ev (.ok (jVal j) st) := by
    have h := sc_expr_local p o (F - 1) (by omega) st 4 Ty.u64
      ⟨4, jVal j, .var⟩ (by simpa [st, tlState] using tlEnv_lookup4 start n j extra hextra)
    simpa [s, jLoc] using h
  have hN : runTask p o (F - 1) (.expr st nLoc) =
      .ev (.ok (nVal n) st) := by
    have h := sc_expr_local p o (F - 1) (by omega) st 3 Ty.u64
      ⟨3, nVal n, .const⟩ (by simpa [st, tlState] using tlEnv_lookup3 start n j extra hextra)
    simpa [s, nLoc] using h
  have h := sc_expr_binop p o F (by omega) st .bool .lt jLoc nLoc
    (jVal j) (nVal n) (.scalar (.bool (decide (j < n)))) hJ hN
    (sc_evalBin_lt_int 64 j n)
  simpa [condJ, jVal, nVal, s] using h

private theorem runTlCExpr (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hj64 : j < 2 ^ 64) (hlt : j < n)
    (F : Nat) (hF : 10 ≤ F) :
    runTask p o F (.expr (tlState pbytes n i0 start j extra) cE) =
      .ev (.ok (.scalar (.int false 8 (pbytes j).toNat))
        (tlState pbytes n i0 start j extra)) := by
  let st : State := tlState pbytes n i0 start j extra
  have hD : runTask p o (F - 1) (.expr st dLoc) =
      .ev (.ok docVal st) := by
    have h := sc_expr_local p o (F - 1) (by omega) st 2 docTy
      ⟨2, docVal, .const⟩ (by simpa [st, tlState] using tlEnv_lookup2 start n j extra hextra)
    simpa [s, dLoc] using h
  have hJ : runTask p o (F - 2) (.expr st jLoc) =
      .ev (.ok (jVal j) st) := by
    have h := sc_expr_local p o (F - 2) (by omega) st 4 Ty.u64
      ⟨4, jVal j, .var⟩ (by simpa [st, tlState] using tlEnv_lookup4 start n j extra hextra)
    simpa [s, jLoc] using h
  have hCast : runTask p o (F - 1)
      (.expr st (.cast s .intCast Ty.usize jLoc)) =
      .ev (.ok (.scalar (.int false 64 j)) st) := by
    have h := sc_expr_cast p o (F - 1) (by omega) st .intCast Ty.usize jLoc
      (jVal j) (.scalar (.int false 64 j))
      (by
        have h' : runTask p o (F - 1 - 1) (.expr st jLoc) =
            .ev (.ok (jVal j) st) := by
          simpa [show F - 1 - 1 = F - 2 by omega] using hJ
        exact h')
      (sc_evalCast_intCast_usize j hj64)
    simpa [s] using h
  have hlook1 : st.heap.lookup 1 = some (docAlloc pbytes n) := by
    simpa [st, tlState] using parserDocHeap_lookup1 pbytes n i0
  have hIdx := sc_expr_index p o F (by omega) st Ty.u8 dLoc
    (.cast s .intCast Ty.usize jLoc) docVal (.scalar (.int false 64 j))
    (.scalar (.int false 8 (pbytes j).toNat)) hD hCast
    (evalIndex_docByte st.heap pbytes n j hlt hlook1)
  simpa [cE, dLoc, s] using hIdx

private theorem runTlCondQuote (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j c : Nat) (extra : Env)
    (F : Nat) (hF : 4 ≤ F) :
    runTask p o F
        (.expr (tlState pbytes n i0 start j (tlCBind c :: extra)) condQuote) =
      .ev (.ok (.scalar (.bool (decide (c = 0x22))))
        (tlState pbytes n i0 start j (tlCBind c :: extra))) := by
  let st := tlState pbytes n i0 start j (tlCBind c :: extra)
  have hC : runTask p o (F - 1) (.expr st cLoc) =
      .ev (.ok (cVal c) st) := by
    have h := sc_expr_local p o (F - 1) (by omega) st 5 Ty.u8
      (tlCBind c) (by simpa [st, tlState] using tlEnv_lookup5_head start n j c extra)
    simpa [s, cLoc, cVal, tlCBind] using h
  have hLit : runTask p o (F - 1)
      (.expr st (.intLit s Ty.u8 0x22)) =
      .ev (.ok (.scalar (.int false 8 0x22)) st) := by
    have hof : Val.ofIntAt? Ty.u8 0x22 =
        some (.scalar (.int false 8 0x22)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
    exact sc_expr_intLit p o (F - 1) (by omega) st Ty.u8 0x22 _ hof
  have h := sc_expr_binop p o F (by omega) st .bool .eq cLoc
    (.intLit s Ty.u8 0x22) (cVal c) (.scalar (.int false 8 0x22))
    (.scalar (.bool (decide (c = 0x22)))) hC hLit
    (sc_evalBin_eq_int 8 c 0x22)
  simpa [condQuote, cVal, s] using h

private theorem runTlCondBack (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j c : Nat) (extra : Env)
    (F : Nat) (hF : 4 ≤ F) :
    runTask p o F
        (.expr (tlState pbytes n i0 start j (tlCBind c :: extra)) condBack) =
      .ev (.ok (.scalar (.bool (decide (c = 0x5C))))
        (tlState pbytes n i0 start j (tlCBind c :: extra))) := by
  let st := tlState pbytes n i0 start j (tlCBind c :: extra)
  have hC : runTask p o (F - 1) (.expr st cLoc) =
      .ev (.ok (cVal c) st) := by
    have h := sc_expr_local p o (F - 1) (by omega) st 5 Ty.u8
      (tlCBind c) (by simpa [st, tlState] using tlEnv_lookup5_head start n j c extra)
    simpa [s, cLoc, cVal, tlCBind] using h
  have hLit : runTask p o (F - 1)
      (.expr st (.intLit s Ty.u8 0x5C)) =
      .ev (.ok (.scalar (.int false 8 0x5C)) st) := by
    have hof : Val.ofIntAt? Ty.u8 0x5C =
        some (.scalar (.int false 8 0x5C)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
    exact sc_expr_intLit p o (F - 1) (by omega) st Ty.u8 0x5C _ hof
  have h := sc_expr_binop p o F (by omega) st .bool .eq cLoc
    (.intLit s Ty.u8 0x5C) (cVal c) (.scalar (.int false 8 0x5C))
    (.scalar (.bool (decide (c = 0x5C)))) hC hLit
    (sc_evalBin_eq_int 8 c 0x5C)
  simpa [condBack, cVal, s] using h

/-! ## Loop body branch lemmas -/

private theorem runTlAfter_quote (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j c : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hc22 : c = 0x22)
    (H : Nat) (hH : 40 ≤ H) :
    runTask p o H
        (.stmt (tlState pbytes n i0 start j (tlCBind c :: extra)) afterQuote) =
      .ex (.returned (.scalar (.int false 64 j))
        (tlState pbytes n i0 start j (tlCBind c :: extra))) := by
  let st := tlState pbytes n i0 start j (tlCBind c :: extra)
  have hextra' := tlExtraOk_cons5 c extra hextra
  have hCondRaw := runTlCondQuote p o pbytes n i0 start j c extra
    (H - 2) (by omega)
  have hCondTrue : runTask p o (H - 2) (.expr st condQuote) =
      .ev (.ok (.scalar (.bool true)) st) := by
    have h' := hCondRaw
    simpa [st, decide_eq_true hc22] using h'
  have hJ : runTask p o (H - 3) (.expr st jLoc) =
      .ev (.ok (jVal j) st) := by
    have h := sc_expr_local p o (H - 3) (by omega) st 4 Ty.u64
      ⟨4, jVal j, .var⟩ (by simpa [st, tlState] using tlEnv_lookup4 start n j (tlCBind c :: extra) hextra')
    simpa [s, jLoc] using h
  have hRet : runTask p o (H - 2)
      (.stmt st (.ret s jLoc)) =
      .ex (.returned (jVal j) st) := by
    have h := sc_stmt_ret p o (H - 2) (by omega) st jLoc (jVal j) st
      (by simpa [show H - 2 - 1 = H - 3 by omega, s] using hJ)
    simpa [s] using h
  have hIte : runTask p o (H - 1)
      (.stmt st (.ite s condQuote (.ret s jLoc) (.skip s))) =
      .ex (.returned (jVal j) st) := by
    have h := sc_stmt_ite_true p o (H - 1) (by omega) st condQuote
      (.ret s jLoc) (.skip s) (.ex (.returned (jVal j) st))
      (by
        have h' : runTask p o (H - 1 - 1) (.expr st condQuote) =
            .ev (.ok (.scalar (.bool true)) st) := by
          simpa [show H - 1 - 1 = H - 2 by omega] using hCondTrue
        exact h')
      (by
        have h' : runTask p o (H - 1 - 1)
            (.stmt st (.ret s jLoc)) =
            .ex (.returned (jVal j) st) := by
          simpa [show H - 1 - 1 = H - 2 by omega, s] using hRet
        exact h')
    simpa [s] using h
  have h := sc_stmt_seq_returned p o H (by omega) st
    (.ite s condQuote (.ret s jLoc) (.skip s))
    (.seq s (.ite s condBack backBranch (.skip s)) incJ)
    (jVal j) st
    (by
      have h' : runTask p o (H - 1)
          (.stmt st (.ite s condQuote (.ret s jLoc) (.skip s))) =
          .ex (.returned (jVal j) st) := by
        simpa [show H - 1 = H - 1 by omega, s] using hIte
      exact h')
  simpa [afterQuote, jVal, s] using h

private theorem runTlAfter_back (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j c : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hc : c ≠ 0x22) (hcbc : c = 0x5C)
    (hsafe : j + 2 < 2 ^ 64)
    (H : Nat) (hH : 40 ≤ H) :
    runTask p o H
        (.stmt (tlState pbytes n i0 start j (tlCBind c :: extra)) afterQuote) =
      .ex (.continued (tlState pbytes n i0 start (j + 2)
        (tlCBind c :: extra))) := by
  let extra' : Env := tlCBind c :: extra
  let st := tlState pbytes n i0 start j extra'
  let st2 := tlState pbytes n i0 start (j + 2) extra'
  have hextra' := tlExtraOk_cons5 c extra hextra
  have hCondQRaw := runTlCondQuote p o pbytes n i0 start j c extra (H - 2) (by omega)
  have hCondQ : runTask p o (H - 2) (.expr st condQuote) =
      .ev (.ok (.scalar (.bool false)) st) := by
    have h' := hCondQRaw
    simpa [st, decide_eq_false hc] using h'
  have hSkipQ : runTask p o (H - 2) (.stmt st (.skip s)) =
      .ex (.normal st) := sc_stmt_skip p o (H - 2) (by omega) st
  have hIteQ : runTask p o (H - 1)
      (.stmt st (.ite s condQuote (.ret s jLoc) (.skip s))) =
      .ex (.normal st) := by
    have h := sc_stmt_ite_false p o (H - 1) (by omega) st condQuote
      (.ret s jLoc) (.skip s) (.ex (.normal st))
      (by
        have h' : runTask p o (H - 1 - 1) (.expr st condQuote) =
            .ev (.ok (.scalar (.bool false)) st) := by
          simpa [show H - 1 - 1 = H - 2 by omega] using hCondQ
        exact h')
      (by
        have h' : runTask p o (H - 1 - 1)
            (.stmt st (.skip s)) = .ex (.normal st) := by
          simpa [show H - 1 - 1 = H - 2 by omega, s] using hSkipQ
        exact h')
    simpa [s] using h
  have hCondBRaw := runTlCondBack p o pbytes n i0 start j c extra (H - 3) (by omega)
  have hCondB : runTask p o (H - 3) (.expr st condBack) =
      .ev (.ok (.scalar (.bool true)) st) := by
    have h' := hCondBRaw
    simpa [st, decide_eq_true hcbc] using h'
  have hJ : runTask p o (H - 6) (.expr st jLoc) =
      .ev (.ok (jVal j) st) := by
    have h := sc_expr_local p o (H - 6) (by omega) st 4 Ty.u64
      ⟨4, jVal j, .var⟩ (by simpa [st, tlState] using tlEnv_lookup4 start n j extra' hextra')
    simpa [s, jLoc] using h
  have hTwo : runTask p o (H - 6) (.expr st (.intLit s Ty.u64 2)) =
      .ev (.ok (.scalar (.int false 64 2)) st) := by
    have hof : Val.ofIntAt? Ty.u64 2 =
        some (.scalar (.int false 64 2)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    exact sc_expr_intLit p o (H - 6) (by omega) st Ty.u64 2 _ hof
  have hAddRhs : runTask p o (H - 5)
      (.expr st (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 2))) =
      .ev (.ok (.scalar (.int false 64 (j + 2))) st) := by
    have h := sc_expr_binop p o (H - 5) (by omega) st Ty.u64 .add jLoc
      (.intLit s Ty.u64 2) (jVal j) (.scalar (.int false 64 2))
      (.scalar (.int false 64 (j + 2)))
      (by simpa [show (H - 5) - 1 = H - 6 by omega, jVal, s] using hJ)
      (by simpa [show (H - 5) - 1 = H - 6 by omega, s] using hTwo)
      (sc_evalBin_add_u64 j 2 hsafe)
    simpa [jVal, s] using h
  have hAssign : runTask p o (H - 4)
      (.stmt st (.assign s 4 (.binop s Ty.u64 .add jLoc
        (.intLit s Ty.u64 2)))) =
      .ex (.normal st2) := by
    have h := sc_stmt_assign p o (H - 4) (by omega) st 4
      (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 2))
      (.scalar (.int false 64 (j + 2))) st (tlEnv start n (j + 2) extra')
      (by
        have h' : runTask p o (H - 4 - 1)
            (.expr st (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 2))) =
            .ev (.ok (.scalar (.int false 64 (j + 2))) st) := by
          simpa [show H - 4 - 1 = H - 5 by omega, s] using hAddRhs
        exact h')
      (by
        have h' : Env.assign? st.env 4
            (.scalar (.int false 64 (j + 2))) =
            .ok (tlEnv start n (j + 2) extra') := by
          simpa [st, tlState, jVal]
            using tlEnv_assign4 start n j (j + 2) extra' hextra'
        exact h')
    simpa [st2, st, tlState, s] using h
  have hCont : runTask p o (H - 4) (.stmt st2 (.cont s)) =
      .ex (.continued st2) := sc_stmt_cont p o (H - 4) (by omega) st2
  have hBackBranch : runTask p o (H - 3) (.stmt st backBranch) =
      .ex (.continued st2) := by
    have h := sc_stmt_seq p o (H - 3) (by omega) st
      (.assign s 4 (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 2)))
      (.cont s) st2 (.ex (.continued st2))
      (by
        have h' : runTask p o (H - 3 - 1)
            (.stmt st (.assign s 4 (.binop s Ty.u64 .add jLoc
              (.intLit s Ty.u64 2)))) =
            .ex (.normal st2) := by
          simpa [show H - 3 - 1 = H - 4 by omega, s] using hAssign
        exact h')
      (by
        have h' : runTask p o (H - 3 - 1) (.stmt st2 (.cont s)) =
            .ex (.continued st2) := by
          simpa [show H - 3 - 1 = H - 4 by omega, s] using hCont
        exact h')
    simpa [backBranch, backAssign, s] using h
  have hIteBack : runTask p o (H - 2)
      (.stmt st (.ite s condBack backBranch (.skip s))) =
      .ex (.continued st2) := by
    have h := sc_stmt_ite_true p o (H - 2) (by omega) st condBack
      backBranch (.skip s) (.ex (.continued st2))
      (by
        have h' : runTask p o (H - 2 - 1) (.expr st condBack) =
            .ev (.ok (.scalar (.bool true)) st) := by
          simpa [show H - 2 - 1 = H - 3 by omega] using hCondB
        exact h')
      (by
        have h' : runTask p o (H - 2 - 1) (.stmt st backBranch) =
            .ex (.continued st2) := by
          simpa [show H - 2 - 1 = H - 3 by omega, s] using hBackBranch
        exact h')
    simpa [s] using h
  have hRest : runTask p o (H - 1)
      (.stmt st (.seq s (.ite s condBack backBranch (.skip s)) incJ)) =
      .ex (.continued st2) := by
    have h := sc_stmt_seq_continued p o (H - 1) (by omega) st
      (.ite s condBack backBranch (.skip s)) incJ st2
      (by
        have h' : runTask p o (H - 1 - 1)
            (.stmt st (.ite s condBack backBranch (.skip s))) =
            .ex (.continued st2) := by
          simpa [show H - 1 - 1 = H - 2 by omega, s] using hIteBack
        exact h')
    simpa [s] using h
  have h := sc_stmt_seq p o H (by omega) st
    (.ite s condQuote (.ret s jLoc) (.skip s))
    (.seq s (.ite s condBack backBranch (.skip s)) incJ)
    st (.ex (.continued st2)) hIteQ hRest
  simpa [afterQuote, st2, s] using h

private theorem runTlAfter_norm (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j c : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hc : c ≠ 0x22) (hcb : c ≠ 0x5C)
    (hsafe : j + 1 < 2 ^ 64)
    (H : Nat) (hH : 40 ≤ H) :
    runTask p o H
        (.stmt (tlState pbytes n i0 start j (tlCBind c :: extra)) afterQuote) =
      .ex (.normal (tlState pbytes n i0 start (j + 1)
        (tlCBind c :: extra))) := by
  let extra' : Env := tlCBind c :: extra
  let st := tlState pbytes n i0 start j extra'
  let st1 := tlState pbytes n i0 start (j + 1) extra'
  have hextra' := tlExtraOk_cons5 c extra hextra
  have hCondQRaw := runTlCondQuote p o pbytes n i0 start j c extra (H - 2) (by omega)
  have hCondQ : runTask p o (H - 2) (.expr st condQuote) =
      .ev (.ok (.scalar (.bool false)) st) := by
    have h' := hCondQRaw
    simpa [st, decide_eq_false hc] using h'
  have hSkipQ : runTask p o (H - 2) (.stmt st (.skip s)) =
      .ex (.normal st) := sc_stmt_skip p o (H - 2) (by omega) st
  have hIteQ : runTask p o (H - 1)
      (.stmt st (.ite s condQuote (.ret s jLoc) (.skip s))) =
      .ex (.normal st) := by
    have h := sc_stmt_ite_false p o (H - 1) (by omega) st condQuote
      (.ret s jLoc) (.skip s) (.ex (.normal st))
      (by
        have h' : runTask p o (H - 1 - 1) (.expr st condQuote) =
            .ev (.ok (.scalar (.bool false)) st) := by
          simpa [show H - 1 - 1 = H - 2 by omega] using hCondQ
        exact h')
      (by
        have h' : runTask p o (H - 1 - 1)
            (.stmt st (.skip s)) = .ex (.normal st) := by
          simpa [show H - 1 - 1 = H - 2 by omega, s] using hSkipQ
        exact h')
    simpa [s] using h
  have hCondBRaw := runTlCondBack p o pbytes n i0 start j c extra (H - 3) (by omega)
  have hCondB : runTask p o (H - 3) (.expr st condBack) =
      .ev (.ok (.scalar (.bool false)) st) := by
    have h' := hCondBRaw
    simpa [st, decide_eq_false hcb] using h'
  have hSkipB : runTask p o (H - 3) (.stmt st (.skip s)) =
      .ex (.normal st) := sc_stmt_skip p o (H - 3) (by omega) st
  have hIteB : runTask p o (H - 2)
      (.stmt st (.ite s condBack backBranch (.skip s))) =
      .ex (.normal st) := by
    have h := sc_stmt_ite_false p o (H - 2) (by omega) st condBack
      backBranch (.skip s) (.ex (.normal st))
      (by
        have h' : runTask p o (H - 2 - 1) (.expr st condBack) =
            .ev (.ok (.scalar (.bool false)) st) := by
          simpa [show H - 2 - 1 = H - 3 by omega] using hCondB
        exact h')
      (by
        have h' : runTask p o (H - 2 - 1)
            (.stmt st (.skip s)) = .ex (.normal st) := by
          simpa [show H - 2 - 1 = H - 3 by omega, s] using hSkipB
        exact h')
    simpa [s] using h
  have hJ : runTask p o (H - 5) (.expr st jLoc) =
      .ev (.ok (jVal j) st) := by
    have h := sc_expr_local p o (H - 5) (by omega) st 4 Ty.u64
      ⟨4, jVal j, .var⟩ (by simpa [st, tlState] using tlEnv_lookup4 start n j extra' hextra')
    simpa [s, jLoc] using h
  have hOne : runTask p o (H - 5) (.expr st (.intLit s Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) := by
    have hof : Val.ofIntAt? Ty.u64 1 =
        some (.scalar (.int false 64 1)) := by
      simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
    exact sc_expr_intLit p o (H - 5) (by omega) st Ty.u64 1 _ hof
  have hAddRhs : runTask p o (H - 4)
      (.expr st (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (j + 1))) st) := by
    have h := sc_expr_binop p o (H - 4) (by omega) st Ty.u64 .add jLoc
      (.intLit s Ty.u64 1) (jVal j) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (j + 1)))
      (by simpa [show (H - 4) - 1 = H - 5 by omega, jVal, s] using hJ)
      (by simpa [show (H - 4) - 1 = H - 5 by omega, s] using hOne)
      (sc_evalBin_add_u64 j 1 hsafe)
    simpa [jVal, s] using h
  have hAssign : runTask p o (H - 3)
      (.stmt st (.assign s 4 (.binop s Ty.u64 .add jLoc
        (.intLit s Ty.u64 1)))) =
      .ex (.normal st1) := by
    have h := sc_stmt_assign p o (H - 3) (by omega) st 4
      (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 1))
      (.scalar (.int false 64 (j + 1))) st (tlEnv start n (j + 1) extra')
      (by
        have h' : runTask p o (H - 3 - 1)
            (.expr st (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 1))) =
            .ev (.ok (.scalar (.int false 64 (j + 1))) st) := by
          simpa [show H - 3 - 1 = H - 4 by omega, s] using hAddRhs
        exact h')
      (by
        have h' : Env.assign? st.env 4
            (.scalar (.int false 64 (j + 1))) =
            .ok (tlEnv start n (j + 1) extra') := by
          simpa [st, tlState, jVal]
            using tlEnv_assign4 start n j (j + 1) extra' hextra'
        exact h')
    simpa [st1, st, tlState, s] using h
  have hSkip1 : runTask p o (H - 3) (.stmt st1 (.skip s)) =
      .ex (.normal st1) := sc_stmt_skip p o (H - 3) (by omega) st1
  have hIncJ : runTask p o (H - 2)
      (.stmt st (.seq s (.assign s 4 (.binop s Ty.u64 .add jLoc
        (.intLit s Ty.u64 1))) (.skip s))) =
      .ex (.normal st1) := by
    have h := sc_stmt_seq p o (H - 2) (by omega) st
      (.assign s 4 (.binop s Ty.u64 .add jLoc (.intLit s Ty.u64 1)))
      (.skip s) st1 (.ex (.normal st1))
      (by
        have h' : runTask p o (H - 2 - 1)
            (.stmt st (.assign s 4 (.binop s Ty.u64 .add jLoc
              (.intLit s Ty.u64 1)))) =
            .ex (.normal st1) := by
          simpa [show H - 2 - 1 = H - 3 by omega, s] using hAssign
        exact h')
      (by
        have h' : runTask p o (H - 2 - 1)
            (.stmt st1 (.skip s)) = .ex (.normal st1) := by
          simpa [show H - 2 - 1 = H - 3 by omega, s] using hSkip1
        exact h')
    simpa [incJ, s] using h
  have hRest : runTask p o (H - 1)
      (.stmt st (.seq s (.ite s condBack backBranch (.skip s)) incJ)) =
      .ex (.normal st1) := by
    have h := sc_stmt_seq p o (H - 1) (by omega) st
      (.ite s condBack backBranch (.skip s)) incJ st (.ex (.normal st1))
      (by
        have h' : runTask p o (H - 1 - 1)
            (.stmt st (.ite s condBack backBranch (.skip s))) =
            .ex (.normal st) := by
          simpa [show H - 1 - 1 = H - 2 by omega, s] using hIteB
        exact h')
      (by
        have h' : runTask p o (H - 1 - 1)
            (.stmt st incJ) = .ex (.normal st1) := by
          simpa [show H - 1 - 1 = H - 2 by omega, incJ, s] using hIncJ
        exact h')
    simpa [s] using h
  have h := sc_stmt_seq p o H (by omega) st
    (.ite s condQuote (.ret s jLoc) (.skip s))
    (.seq s (.ite s condBack backBranch (.skip s)) incJ)
    st (.ex (.normal st1)) hIteQ hRest
  simpa [afterQuote, st1, s] using h

private theorem runTlBody_quote (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hj64 : j < 2 ^ 64) (hlt : j < n)
    (hq : pbytes j = (0x22 : UInt8))
    (B : Nat) (hB : 120 ≤ B) :
    runTask p o B (.stmt (tlState pbytes n i0 start j extra) whileBody) =
      .ex (.returned (.scalar (.int false 64 j))
        (tlState pbytes n i0 start j
          (tlCBind (pbytes j).toNat :: extra))) := by
  let st := tlState pbytes n i0 start j extra
  let c := (pbytes j).toNat
  let extra' : Env := tlCBind c :: extra
  have hextra' := tlExtraOk_cons5 c extra hextra
  have hc22 : c = 0x22 := by simp [c, hq]
  have hInit : runTask p o (B - 1) (.expr st cE) =
      .ev (.ok (cVal c) st) := by
    have h := runTlCExpr p o pbytes n i0 start j extra hextra hj64 hlt
      (B - 1) (by omega)
    simpa [st, cVal, c] using h
  have hAfter := runTlAfter_quote p o pbytes n i0 start j c extra
    hextra hc22 (B - 1) (by omega)
  have hBody : runTask p o (B - 1)
      (.stmt { st with env := tlCBind c :: st.env } afterQuote) =
      .ex (.returned (.scalar (.int false 64 j))
        (tlState pbytes n i0 start j extra')) := by
    have heq : ({ st with env := tlCBind c :: st.env } : State) =
        tlState pbytes n i0 start j extra' := by
      simp [st, tlState, tlEnv, extra', List.cons_append]
    rw [heq]
    simpa [extra', c] using hAfter
  have h := sc_stmt_decl p o B (by omega) st .const 5 Ty.u8 cE
    afterQuote (cVal c) st (.ex (.returned (.scalar (.int false 64 j))
      (tlState pbytes n i0 start j extra')))
    (by simpa [show B - 1 = B - 1 by omega] using hInit)
    (by
      have h' : runTask p o (B - 1)
          (.stmt { st with env := ⟨5, cVal c, .const⟩ :: st.env } afterQuote) =
          .ex (.returned (.scalar (.int false 64 j))
            (tlState pbytes n i0 start j extra')) := by
        have heq2 : ({ st with env := ⟨5, cVal c, .const⟩ :: st.env } : State) =
            { st with env := tlCBind c :: st.env } := by
          simp [tlCBind]
        rw [heq2]
        exact hBody
      exact h')
  simpa [whileBody, st, extra', c, cVal, s] using h

private theorem runTlBody_back (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hj64 : j < 2 ^ 64) (hlt : j < n)
    (hqne : pbytes j ≠ (0x22 : UInt8))
    (hb : pbytes j = (0x5C : UInt8))
    (hsafe : j + 2 < 2 ^ 64)
    (B : Nat) (hB : 120 ≤ B) :
    runTask p o B (.stmt (tlState pbytes n i0 start j extra) whileBody) =
      .ex (.continued (tlState pbytes n i0 start (j + 2)
        (tlCBind (pbytes j).toNat :: extra))) := by
  let st := tlState pbytes n i0 start j extra
  let c := (pbytes j).toNat
  let extra' : Env := tlCBind c :: extra
  have hextra' := tlExtraOk_cons5 c extra hextra
  have hcne22 : c ≠ 0x22 := by
    intro h
    apply hqne
    have h' := congrArg UInt8.ofNat h
    simpa [c, UInt8.ofNat_toNat] using h'
  have hcbc : c = 0x5C := by simp [c, hb]
  have hInit : runTask p o (B - 1) (.expr st cE) =
      .ev (.ok (cVal c) st) := by
    have h := runTlCExpr p o pbytes n i0 start j extra hextra hj64 hlt
      (B - 1) (by omega)
    simpa [st, cVal, c] using h
  have hAfter := runTlAfter_back p o pbytes n i0 start j c extra
    hextra hcne22 hcbc hsafe (B - 1) (by omega)
  have hBody : runTask p o (B - 1)
      (.stmt { st with env := tlCBind c :: st.env } afterQuote) =
      .ex (.continued (tlState pbytes n i0 start (j + 2) extra')) := by
    have heq : ({ st with env := tlCBind c :: st.env } : State) =
        tlState pbytes n i0 start j extra' := by
      simp [st, tlState, tlEnv, extra', List.cons_append]
    rw [heq]
    simpa [extra', c] using hAfter
  have h := sc_stmt_decl p o B (by omega) st .const 5 Ty.u8 cE
    afterQuote (cVal c) st (.ex (.continued
      (tlState pbytes n i0 start (j + 2) extra')))
    hInit
    (by
      have h' : runTask p o (B - 1)
          (.stmt { st with env := ⟨5, cVal c, .const⟩ :: st.env } afterQuote) =
          .ex (.continued (tlState pbytes n i0 start (j + 2) extra')) := by
        have heq2 : ({ st with env := ⟨5, cVal c, .const⟩ :: st.env } : State) =
            { st with env := tlCBind c :: st.env } := by
          simp [tlCBind]
        rw [heq2]
        exact hBody
      exact h')
  simpa [whileBody, st, extra', c, cVal, s] using h

private theorem runTlBody_norm (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j : Nat) (extra : Env)
    (hextra : tlExtraOk extra) (hj64 : j < 2 ^ 64) (hlt : j < n)
    (hqne : pbytes j ≠ (0x22 : UInt8))
    (hbne : pbytes j ≠ (0x5C : UInt8))
    (hsafe : j + 1 < 2 ^ 64)
    (B : Nat) (hB : 120 ≤ B) :
    runTask p o B (.stmt (tlState pbytes n i0 start j extra) whileBody) =
      .ex (.normal (tlState pbytes n i0 start (j + 1)
        (tlCBind (pbytes j).toNat :: extra))) := by
  let st := tlState pbytes n i0 start j extra
  let c := (pbytes j).toNat
  let extra' : Env := tlCBind c :: extra
  have hextra' := tlExtraOk_cons5 c extra hextra
  have hcne22 : c ≠ 0x22 := by
    intro h
    apply hqne
    have h' := congrArg UInt8.ofNat h
    simpa [c, UInt8.ofNat_toNat] using h'
  have hcne5C : c ≠ 0x5C := by
    intro h
    apply hbne
    have h' := congrArg UInt8.ofNat h
    simpa [c, UInt8.ofNat_toNat] using h'
  have hInit : runTask p o (B - 1) (.expr st cE) =
      .ev (.ok (cVal c) st) := by
    have h := runTlCExpr p o pbytes n i0 start j extra hextra hj64 hlt
      (B - 1) (by omega)
    simpa [st, cVal, c] using h
  have hAfter := runTlAfter_norm p o pbytes n i0 start j c extra
    hextra hcne22 hcne5C hsafe (B - 1) (by omega)
  have hBody : runTask p o (B - 1)
      (.stmt { st with env := tlCBind c :: st.env } afterQuote) =
      .ex (.normal (tlState pbytes n i0 start (j + 1) extra')) := by
    have heq : ({ st with env := tlCBind c :: st.env } : State) =
        tlState pbytes n i0 start j extra' := by
      simp [st, tlState, tlEnv, extra', List.cons_append]
    rw [heq]
    simpa [extra', c] using hAfter
  have h := sc_stmt_decl p o B (by omega) st .const 5 Ty.u8 cE
    afterQuote (cVal c) st (.ex (.normal
      (tlState pbytes n i0 start (j + 1) extra')))
    hInit
    (by
      have h' : runTask p o (B - 1)
          (.stmt { st with env := ⟨5, cVal c, .const⟩ :: st.env } afterQuote) =
          .ex (.normal (tlState pbytes n i0 start (j + 1) extra')) := by
        have heq2 : ({ st with env := ⟨5, cVal c, .const⟩ :: st.env } : State) =
            { st with env := tlCBind c :: st.env } := by
          simp [tlCBind]
        rw [heq2]
        exact hBody
      exact h')
  simpa [whileBody, st, extra', c, cVal, s] using h

/-! ## Loop lemmas -/

private theorem runTlLoop_ge (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start j : Nat)
    (hge : n ≤ j) (extra : Env) (hextra : tlExtraOk extra)
    (fm : Nat) (hfm : 1 ≤ fm)
    (fuel : Nat) (hfuel : 200 + fm ≤ fuel) :
    match tailCloseModelAux pbytes n fm j with
    | some q => ∃ extra',
        runTask p o fuel
            (.loop (tlState pbytes n i0 start j extra) condJ none whileBody) =
          .ex (.returned (.scalar (.int false 64 q))
            (tlState pbytes n i0 start q extra'))
    | none => ∃ j' extra',
        runTask p o fuel
            (.loop (tlState pbytes n i0 start j extra) condJ none whileBody) =
          .ex (.normal (tlState pbytes n i0 start j' extra')) ∧
          tlExtraOk extra' := by
  have hm : tailCloseModelAux pbytes n fm j = none := by
    obtain ⟨fm0, rfl⟩ : ∃ fm0, fm = fm0 + 1 := ⟨fm - 1, by omega⟩
    simp [tailCloseModelAux, show ¬ j < n by omega]
  rw [hm]
  refine ⟨j, extra, ?_, hextra⟩
  have hcondRaw := runTlCond p o pbytes n i0 start j extra hextra
    (fuel - 1) (by omega)
  have hcondFalse :
      runTask p o (fuel - 1)
          (.expr (tlState pbytes n i0 start j extra) condJ) =
        .ev (.ok (.scalar (.bool false))
          (tlState pbytes n i0 start j extra)) := by
    have h' := hcondRaw
    simpa [decide_eq_false (by omega : ¬ j < n)] using h'
  have hloop := sc_loop_false p o fuel (by omega)
    (tlState pbytes n i0 start j extra) condJ whileBody hcondFalse
  simpa [condJ] using hloop

private theorem runTlLoop_le (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 start : Nat)
    (hn : n + 2 < 2 ^ 64) :
    ∀ (k j fm : Nat), j + k = n →
      n - j + 1 ≤ fm →
      ∀ extra, tlExtraOk extra →
      ∀ fuel, 200 + fm ≤ fuel →
        match tailCloseModelAux pbytes n fm j with
        | some q => ∃ extra',
            runTask p o fuel
                (.loop (tlState pbytes n i0 start j extra) condJ none whileBody) =
              .ex (.returned (.scalar (.int false 64 q))
                (tlState pbytes n i0 start q extra'))
        | none => ∃ j' extra',
            runTask p o fuel
                (.loop (tlState pbytes n i0 start j extra) condJ none whileBody) =
              .ex (.normal (tlState pbytes n i0 start j' extra')) ∧
              tlExtraOk extra' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro j fm hjk hfm extra hextra fuel hfuel
      by_cases hge : n ≤ j
      · have hfm1 : 1 ≤ fm := by omega
        exact runTlLoop_ge p o pbytes n i0 start j hge extra hextra
          fm hfm1 fuel hfuel
      · have hlt : j < n := by omega
        have hj64 : j < 2 ^ 64 := by omega
        have hfm_ge2 : 2 ≤ fm := by omega
        obtain ⟨fm0, rfl⟩ : ∃ fm0, fm = fm0 + 1 := ⟨fm - 1, by omega⟩
        have hfm_needed : n - j ≤ fm0 := by omega
        have hcondRaw := runTlCond p o pbytes n i0 start j extra hextra
          (fuel - 1) (by omega)
        have hcondTrue :
            runTask p o (fuel - 1)
                (.expr (tlState pbytes n i0 start j extra) condJ) =
              .ev (.ok (.scalar (.bool true))
                (tlState pbytes n i0 start j extra)) := by
          have h' := hcondRaw
          simpa [decide_eq_true hlt] using h'
        have hBodyFuel : 120 ≤ fuel - 1 := by omega
        have hm_step : tailCloseModelAux pbytes n (fm0 + 1) j =
            if pbytes j = (0x22 : UInt8) then some j
            else if pbytes j = (0x5C : UInt8) then
              tailCloseModelAux pbytes n fm0 (j + 2)
            else tailCloseModelAux pbytes n fm0 (j + 1) := by
          have h' : (fm0 + 1) = fm0 + 1 := rfl
          rw [tailCloseModelAux]
          simp [hlt]
        by_cases hq : pbytes j = (0x22 : UInt8)
        · have hm : tailCloseModelAux pbytes n (fm0 + 1) j = some j := by
            have h' := hm_step
            simp [hq] at h'
            exact h'
          have hbody := runTlBody_quote p o pbytes n i0 start j extra
            hextra hj64 hlt hq (fuel - 1) hBodyFuel
          have hloop := sc_loop_returned p o fuel (by omega)
            (tlState pbytes n i0 start j extra)
            (tlState pbytes n i0 start j
              (tlCBind (pbytes j).toNat :: extra))
            condJ whileBody (jVal j) hcondTrue hbody
          rw [hm]
          refine ⟨tlCBind (pbytes j).toNat :: extra, ?_⟩
          simpa [jVal] using hloop
        · have hqne : (pbytes j).toNat ≠ 0x22 := by
            intro h
            apply hq
            have h' := congrArg UInt8.ofNat h
            simpa [UInt8.ofNat_toNat] using h'
          by_cases hb : pbytes j = (0x5C : UInt8)
          · have hm : tailCloseModelAux pbytes n (fm0 + 1) j =
                tailCloseModelAux pbytes n fm0 (j + 2) := by
              have h' := hm_step
              simp [hq, hb] at h'
              exact h'
            have hbsafe : j + 2 < 2 ^ 64 := by omega
            have hbody := runTlBody_back p o pbytes n i0 start j extra
              hextra hj64 hlt hq hb hbsafe (fuel - 1) hBodyFuel
            have hloop := sc_loop_continued p o fuel (by omega)
              (tlState pbytes n i0 start j extra)
              (tlState pbytes n i0 start (j + 2)
                (tlCBind (pbytes j).toNat :: extra))
              condJ whileBody hcondTrue hbody
            rw [hm]
            rw [hloop]
            have hextra' : tlExtraOk
                (tlCBind (pbytes j).toNat :: extra) :=
              tlExtraOk_cons5 (pbytes j).toNat extra hextra
            by_cases h2le : j + 2 ≤ n
            · have hjk2 : j + 2 + (n - (j + 2)) = n := by omega
              have hk2lt : n - (j + 2) < k := by omega
              have hfm2 : n - (j + 2) + 1 ≤ fm0 := by omega
              exact ih (n - (j + 2)) hk2lt (j + 2) fm0 hjk2 hfm2
                (tlCBind (pbytes j).toNat :: extra) hextra'
                (fuel - 1) (by omega)
            · have hge2 : n ≤ j + 2 := by omega
              have hfm1 : 1 ≤ fm0 := by omega
              exact runTlLoop_ge p o pbytes n i0 start (j + 2) hge2
                (tlCBind (pbytes j).toNat :: extra) hextra'
                fm0 hfm1 (fuel - 1) (by omega)
          · have hbne : (pbytes j).toNat ≠ 0x5C := by
              intro h
              apply hb
              have h' := congrArg UInt8.ofNat h
              simpa [UInt8.ofNat_toNat] using h'
            have hm : tailCloseModelAux pbytes n (fm0 + 1) j =
                tailCloseModelAux pbytes n fm0 (j + 1) := by
              have h' := hm_step
              simp [hq, hb] at h'
              exact h'
            have hsafe1 : j + 1 < 2 ^ 64 := by omega
            have hbody := runTlBody_norm p o pbytes n i0 start j extra
              hextra hj64 hlt hq hb hsafe1 (fuel - 1) hBodyFuel
            have hloop := sc_loop_normal p o fuel (by omega)
              (tlState pbytes n i0 start j extra)
              (tlState pbytes n i0 start (j + 1)
                (tlCBind (pbytes j).toNat :: extra))
              condJ whileBody hcondTrue hbody
            rw [hm]
            rw [hloop]
            have hextra' : tlExtraOk
                (tlCBind (pbytes j).toNat :: extra) :=
              tlExtraOk_cons5 (pbytes j).toNat extra hextra
            have hjk1 : j + 1 + (n - (j + 1)) = n := by omega
            have hfm1 : n - (j + 1) + 1 ≤ fm0 := by
              have heq1 : n - (j + 1) + 1 = n - j := by omega
              rw [heq1]
              exact hfm_needed
            have hklt : n - (j + 1) < k := by omega
            exact ih (n - (j + 1)) hklt (j + 1) fm0 hjk1 hfm1
              (tlCBind (pbytes j).toNat :: extra) hextra'
              (fuel - 1) (by omega)

/-! ## Failure return and body execution -/

private theorem runTlFailRet (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc : p.func? 0 = some failFunc)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hi : i0 < 2 ^ 64)
    (st : State) (hheap : st.heap = parserDocHeap pbytes n i0)
    (hdefers : st.defers = [])
    (hlook0 : Env.lookup st.env 0 = some ⟨0, selfVal, .const⟩)
    (F : Nat) (hF : 200 ≤ F) :
    runTask p o F (.stmt st failRet) =
      .ex (.returned (.err scanErrorTy refusedCode)
        { st with heap := tailCloseFailHeap pbytes n i0 }) := by
  let reasonVal : Val := .scalar (.int true 32 1)
  let offsetVal : Val := .scalar (.int false 64 i0)
  have hSelf : runTask p o (F - 3) (.expr st selfE) =
      .ev (.ok selfVal st) := by
    have h := sc_expr_local p o (F - 3) (by omega) st 0 selfTy
      ⟨0, selfVal, .const⟩ hlook0
    simpa [selfE, selfTy, s] using h
  have hReason : runTask p o (F - 4)
      (.expr st (.comptimeConst s Ty.cInt "reason_unexpected_end")) =
      .ev (.ok reasonVal st) := by
    let g : GlobalDecl := ⟨"reason_unexpected_end", Ty.cInt, 1⟩
    have hfind : p.globals.find? (fun d => d.name == "reason_unexpected_end") =
        some g := by
      simp [hglob, tailCloseGlobals, g]
    have hval : Val.ofIntAt? g.ty g.value = some reasonVal := by
      simp [g, reasonVal, Val.ofIntAt?, SVal.ofIntAt?, Ty.cInt]
    have h := sc_expr_comptimeConst p o (F - 4) (by omega) st Ty.cInt
      "reason_unexpected_end" g reasonVal hfind rfl hval
    simpa [s] using h
  have hISelf : runTask p o (F - 6)
      (.expr st (.local s 0 selfTy)) = .ev (.ok selfVal st) := by
    have h := sc_expr_local p o (F - 6) (by omega) st 0 selfTy
      ⟨0, selfVal, .const⟩ hlook0
    simpa [s] using h
  have hIE : runTask p o (F - 5) (.expr st iE) =
      .ev (.ok offsetVal st) := by
    have hread : readPtrField? p parserPtr parserTy "i" st.heap =
        .ok offsetVal := by
      rw [hheap]
      simpa [offsetVal] using parserIField_read p hlayout pbytes n i0 hi
    have h := sc_expr_field_ptr p o (F - 5) (by omega) st Ty.u64 0 selfTy
      "i" parserPtr parserTy offsetVal
      (by
        have h' : runTask p o (F - 5 - 1)
            (.expr st (.local scSpan 0 selfTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) st) := by
          simpa [show F - 5 - 1 = F - 6 by omega, selfVal, selfTy, s,
            scSpan] using hISelf
        exact h')
      hread
    simpa [iE, selfE, selfTy, s, offsetVal] using h
  have hNil : runTask p o (F - 5) (.args st []) =
      .evArgs (.ok [] st) := sc_args_nil p o (F - 5) (by omega) st
  have hArgsTail : runTask p o (F - 4) (.args st [iE]) =
      .evArgs (.ok [offsetVal] st) := by
    have h := sc_args_cons p o (F - 4) (by omega) st iE [] offsetVal st
      [] st
      (by
        have h' : runTask p o (F - 4 - 1) (.expr st iE) =
            .ev (.ok offsetVal st) := by
          simpa [show F - 4 - 1 = F - 5 by omega] using hIE
        exact h')
      (by
        have h' : runTask p o (F - 4 - 1) (.args st []) =
            .evArgs (.ok [] st) := by
          simpa [show F - 4 - 1 = F - 5 by omega] using hNil
        exact h')
    simpa using h
  have hArgsRest : runTask p o (F - 3)
      (.args st [.comptimeConst s Ty.cInt "reason_unexpected_end", iE]) =
      .evArgs (.ok [reasonVal, offsetVal] st) := by
    have h := sc_args_cons p o (F - 3) (by omega) st
      (.comptimeConst s Ty.cInt "reason_unexpected_end") [iE]
      reasonVal st [offsetVal] st
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr st (.comptimeConst s Ty.cInt "reason_unexpected_end")) =
            .ev (.ok reasonVal st) := by
          simpa [show F - 3 - 1 = F - 4 by omega, s] using hReason
        exact h')
      (by
        have h' : runTask p o (F - 3 - 1) (.args st [iE]) =
            .evArgs (.ok [offsetVal] st) := by
          simpa [show F - 3 - 1 = F - 4 by omega] using hArgsTail
        exact h')
    simpa using h
  have hArgsAll : runTask p o (F - 2)
      (.args st [selfE, .comptimeConst s Ty.cInt "reason_unexpected_end",
        iE]) =
      .evArgs (.ok [selfVal, reasonVal, offsetVal] st) := by
    have h := sc_args_cons p o (F - 2) (by omega) st selfE
      [.comptimeConst s Ty.cInt "reason_unexpected_end", iE]
      selfVal st [reasonVal, offsetVal] st
      (by
        have h' : runTask p o (F - 2 - 1) (.expr st selfE) =
            .ev (.ok selfVal st) := by
          simpa [show F - 2 - 1 = F - 3 by omega, selfE, selfTy, s]
            using hSelf
        exact h')
      (by
        have h' : runTask p o (F - 2 - 1)
            (.args st [.comptimeConst s Ty.cInt "reason_unexpected_end", iE]) =
            .evArgs (.ok [reasonVal, offsetVal] st) := by
          simpa [show F - 2 - 1 = F - 3 by omega] using hArgsRest
        exact h')
    simpa using h
  let failSt : State := { st with heap := tailCloseFailHeap pbytes n i0 }
  have hCallTask := tlFailCall_run p o hlayout hfunc pbytes n i0 hi st hheap
    (F - 2) (by omega)
  have hCallRun : (runTask p o (F - 2)
      (.call 0 [selfVal, reasonVal, offsetVal] st)).asRun =
      .ok (.err scanErrorTy refusedCode) failSt := by
    rw [show [selfVal, reasonVal, offsetVal] =
      [selfVal, .scalar (.int true 32 1), .scalar (.int false 64 i0)] from rfl]
    rw [hCallTask]
    rfl
  have hCallExpr : runTask p o (F - 1) (.expr st failCall) =
      .ev (.ok (.err scanErrorTy refusedCode) failSt) := by
    have h := sc_expr_call p o (F - 1) (by omega) st 0 scanErrorTy
      [selfE, .comptimeConst s Ty.cInt "reason_unexpected_end", iE]
      [selfVal, reasonVal, offsetVal] st
      (.err scanErrorTy refusedCode) failSt
      (by
        have h' : runTask p o (F - 1 - 1)
            (.args st [selfE,
              .comptimeConst s Ty.cInt "reason_unexpected_end", iE]) =
            .evArgs (.ok [selfVal, reasonVal, offsetVal] st) := by
          simpa [show F - 1 - 1 = F - 2 by omega, s] using hArgsAll
        exact h')
      (by
        have h' : (runTask p o (F - 1 - 1)
            (.call 0 [selfVal, reasonVal, offsetVal] st)).asRun =
            .ok (.err scanErrorTy refusedCode) failSt := by
          simpa [show F - 1 - 1 = F - 2 by omega] using hCallRun
        exact h')
    simpa [failCall, s] using h
  have hRet := sc_stmt_ret p o F (by omega) st failCall
    (.err scanErrorTy refusedCode) failSt
    (by
      have h' : runTask p o (F - 1) (.expr st failCall) =
          .ev (.ok (.err scanErrorTy refusedCode) failSt) := by
        simpa using hCallExpr
      exact h')
  simpa [failRet, failSt, s, hdefers] using hRet

/-! ## Outer body -/

private theorem runTlBody (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc : p.func? 0 = some failFunc)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat → UInt8) (n i0 start : Nat)
    (hn : n + 2 < 2 ^ 64) (hs : start < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∀ (F : Nat), n + 300 ≤ F →
      match tailCloseModel pbytes n start with
      | some q => ∃ st,
          runTask p o F
              (.stmt (tlEntryState pbytes n i0 start) declD) =
            .ex (.returned (.scalar (.int false 64 q)) st) ∧
          st.heap = parserDocHeap pbytes n i0 ∧ st.defers = [] ∧
          st.nextAlloc = 0
      | none => ∃ st,
          runTask p o F
              (.stmt (tlEntryState pbytes n i0 start) declD) =
            .ex (.returned (.err scanErrorTy refusedCode) st) ∧
          st.heap = tailCloseFailHeap pbytes n i0 ∧ st.defers = [] ∧
          st.nextAlloc = 0 := by
  intro F hF
  let st0 : State := tlEntryState pbytes n i0 start
  let st1 : State :=
    { initialState with heap := parserDocHeap pbytes n i0, env := tlDEnv start }
  let st2 : State :=
    { initialState with heap := parserDocHeap pbytes n i0, env := tlNEnv start n }
  let stJ : State := tlState pbytes n i0 start start []
  have hnlt : n < 2 ^ 64 := by omega
  have hSelf0 : Env.lookup st0.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [st0, tlEntryState, tlEntryEnv, selfVal, Env.lookup]
  have hSelf1 : Env.lookup st1.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [st1, tlDEnv, selfVal, Env.lookup]
  have hStartLookup : Env.lookup st2.env 1 =
      some ⟨1, startVal start, .const⟩ := by
    simp [st2, tlNEnv, Env.lookup]
  have hDocBase : runTask p o (F - 2)
      (.expr st0 (.local s 0 selfTy)) = .ev (.ok selfVal st0) := by
    have h := sc_expr_local p o (F - 2) (by omega) st0 0 selfTy
      ⟨0, selfVal, .const⟩ hSelf0
    simpa [selfTy, s] using h
  have hDocInit : runTask p o (F - 1) (.expr st0 docE) =
      .ev (.ok docVal st0) := by
    have h := sc_expr_field_ptr p o (F - 1) (by omega) st0 docTy 0 selfTy
      "doc" parserPtr parserTy docVal
      (by
        have h' : runTask p o (F - 1 - 1)
            (.expr st0 (.local scSpan 0 selfTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) st0) := by
          simpa [show F - 1 - 1 = F - 2 by omega, selfVal, selfTy, s,
            scSpan] using hDocBase
        exact h')
      (parserDocField_read p hlayout pbytes n i0)
    simpa [docE, selfE, selfTy, s] using h
  have hNBase : runTask p o (F - 3)
      (.expr st1 (.local s 0 selfTy)) = .ev (.ok selfVal st1) := by
    have h := sc_expr_local p o (F - 3) (by omega) st1 0 selfTy
      ⟨0, selfVal, .const⟩ hSelf1
    simpa [selfTy, s] using h
  have hNInit : runTask p o (F - 2) (.expr st1 nE) =
      .ev (.ok (.scalar (.int false 64 n)) st1) := by
    have h := sc_expr_field_ptr p o (F - 2) (by omega) st1 Ty.u64 0 selfTy
      "n" parserPtr parserTy (.scalar (.int false 64 n))
      (by
        have h' : runTask p o (F - 2 - 1)
            (.expr st1 (.local scSpan 0 selfTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) st1) := by
          simpa [show F - 2 - 1 = F - 3 by omega, selfVal, selfTy, s,
            scSpan] using hNBase
        exact h')
      (parserNField_read p hlayout pbytes n i0 hnlt)
    simpa [nE, selfE, selfTy, s] using h
  have hStartInit : runTask p o (F - 3) (.expr st2 startLoc) =
      .ev (.ok (startVal start) st2) := by
    have h := sc_expr_local p o (F - 3) (by omega) st2 1 Ty.u64
      ⟨1, startVal start, .const⟩ hStartLookup
    simpa [startLoc, s] using h
  have hDeclJ_of : ∀ (v : Val) (st' : State),
      runTask p o (F - 3) (.stmt stJ whileRet) = .ex (.returned v st') →
      runTask p o (F - 2) (.stmt st2 declJ) = .ex (.returned v st') := by
    intro v st' hwr
    have hb : runTask p o (F - 3)
        (.stmt { st2 with
          env := ⟨4, startVal start, .var⟩ :: st2.env } whileRet) =
        .ex (.returned v st') := by
      have heq : ({ st2 with
          env := ⟨4, startVal start, .var⟩ :: st2.env } : State) = stJ := by
        simp [stJ, tlState, st2, tlNEnv, tlEnv, tlBaseEnv, startVal,
          selfVal, docVal, nVal, jVal]
      rw [heq]
      exact hwr
    have h := sc_stmt_decl p o (F - 2) (by omega) st2 .var 4 Ty.u64
      startLoc whileRet (startVal start) st2 (.ex (.returned v st')) hStartInit hb
    simpa [declJ] using h
  have hDeclN_of : ∀ (v : Val) (st' : State),
      runTask p o (F - 2) (.stmt st2 declJ) = .ex (.returned v st') →
      runTask p o (F - 1) (.stmt st1 declN) = .ex (.returned v st') := by
    intro v st' hdeclJ
    have hb : runTask p o (F - 2)
        (.stmt { st1 with
          env := ⟨3, nVal n, .const⟩ :: st1.env } declJ) =
        .ex (.returned v st') := by
      have heq : ({ st1 with
          env := ⟨3, nVal n, .const⟩ :: st1.env } : State) = st2 := by
        simp [st2, st1, tlNEnv, tlDEnv, nVal, docVal, startVal, selfVal]
      rw [heq]
      exact hdeclJ
    have h := sc_stmt_decl p o (F - 1) (by omega) st1 .const 3 Ty.u64 nE
      declJ (nVal n) st1 (.ex (.returned v st'))
      (by
        have h' : runTask p o (F - 1 - 1) (.expr st1 nE) =
            .ev (.ok (nVal n) st1) := by
          simpa [show F - 1 - 1 = F - 2 by omega, nVal] using hNInit
        exact h') hb
    simpa [declN] using h
  have hDeclD_of : ∀ (v : Val) (st' : State),
      runTask p o (F - 1) (.stmt st1 declN) = .ex (.returned v st') →
      runTask p o F (.stmt st0 declD) = .ex (.returned v st') := by
    intro v st' hdeclN
    have hb : runTask p o (F - 1)
        (.stmt { st0 with
          env := ⟨2, docVal, .const⟩ :: st0.env } declN) =
        .ex (.returned v st') := by
      have heq : ({ st0 with
          env := ⟨2, docVal, .const⟩ :: st0.env } : State) = st1 := by
        simp [st1, st0, tlDEnv, tlEntryState, tlEntryEnv, docVal, startVal,
          selfVal, initialState]
      rw [heq]
      exact hdeclN
    have h := sc_stmt_decl p o F (by omega) st0 .const 2 docTy docE
      declN docVal st0 (.ex (.returned v st')) hDocInit hb
    simpa [declD] using h
  -- loop over the document tail
  have hWhileStep : runTask p o (F - 4) (.stmt stJ whileS) =
      runTask p o (F - 5) (.loop stJ condJ none whileBody) := by
    have h := sc_stmt_while p o (F - 4) (by omega) stJ condJ none whileBody
    simpa [whileS, s, show F - 4 - 1 = F - 5 by omega] using h
  have hextra_nil : tlExtraOk ([] : Env) := by
    intro b hb
    simp at hb
  have hLoopMatch : match tailCloseModel pbytes n start with
      | some q => ∃ extra',
          runTask p o (F - 5)
              (.loop stJ condJ none whileBody) =
            .ex (.returned (.scalar (.int false 64 q))
              (tlState pbytes n i0 start q extra'))
      | none => ∃ j' extra',
          runTask p o (F - 5)
              (.loop stJ condJ none whileBody) =
            .ex (.normal (tlState pbytes n i0 start j' extra')) ∧
          tlExtraOk extra' := by
    by_cases hstartlt : start < n
    · have h := runTlLoop_le p o pbytes n i0 start hn
        (n - start) start (n - start + 1) (by omega) (by omega)
        [] hextra_nil (F - 5) (by omega)
      simpa [tailCloseModel, stJ] using h
    · have hge : n ≤ start := by omega
      have hfm1 : 1 ≤ n - start + 1 := by omega
      have h := runTlLoop_ge p o pbytes n i0 start start hge [] hextra_nil
        (n - start + 1) hfm1 (F - 5) (by omega)
      simpa [tailCloseModel, stJ] using h
  cases hm : tailCloseModel pbytes n start with
  | none =>
      have hl := hLoopMatch
      rw [hm] at hl
      rcases hl with ⟨j', extra', hloopRun, hextra'⟩
      let stN : State := tlState pbytes n i0 start j' extra'
      have hWhileS : runTask p o (F - 4) (.stmt stJ whileS) =
          .ex (.normal stN) := by
        have h := hWhileStep
        rw [hloopRun] at h
        simpa [stN] using h
      have hHeapN : stN.heap = parserDocHeap pbytes n i0 := by
        simp [stN, tlState]
      have hDefN : stN.defers = [] := by
        simp [stN, tlState, initialState]
      have hLook0N : Env.lookup stN.env 0 = some ⟨0, selfVal, .const⟩ := by
        have h := tlEnv_lookup0 start n j' extra' hextra'
        simpa [stN, tlState, selfVal] using h
      have hFailRun := runTlFailRet p o hlayout hfunc hglob pbytes n i0 hi
        stN hHeapN hDefN hLook0N (F - 4) (by omega)
      let stFail : State := { stN with heap := tailCloseFailHeap pbytes n i0 }
      have hWhileRet : runTask p o (F - 3) (.stmt stJ whileRet) =
          .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
        have h := sc_stmt_seq p o (F - 3) (by omega) stJ whileS failRet
          stN (.ex (.returned (.err scanErrorTy refusedCode) stFail))
          (by
            have h' : runTask p o (F - 3 - 1) (.stmt stJ whileS) =
                .ex (.normal stN) := by
              simpa [show F - 3 - 1 = F - 4 by omega] using hWhileS
            exact h')
          (by
            have h' : runTask p o (F - 3 - 1) (.stmt stN failRet) =
                .ex (.returned (.err scanErrorTy refusedCode) stFail) := by
              simpa [show F - 3 - 1 = F - 4 by omega, stFail] using hFailRun
            exact h')
        simpa [whileRet, s] using h
      have hFinal := hDeclD_of _ stFail (hDeclN_of _ stFail (hDeclJ_of _ stFail hWhileRet))
      refine ⟨stFail, ?_, ?_, ?_, ?_⟩
      · simpa [st0] using hFinal
      · simp [stFail, hHeapN]
      · simp [stFail, hDefN]
      · simp [stFail, stN, tlState, initialState]
  | some q =>
      have hl := hLoopMatch
      rw [hm] at hl
      rcases hl with ⟨extra', hloopRun⟩
      let stQ : State := tlState pbytes n i0 start q extra'
      have hWhileS : runTask p o (F - 4) (.stmt stJ whileS) =
          .ex (.returned (.scalar (.int false 64 q)) stQ) := by
        have h := hWhileStep
        rw [hloopRun] at h
        simpa [stQ] using h
      have hWhileRet : runTask p o (F - 3) (.stmt stJ whileRet) =
          .ex (.returned (.scalar (.int false 64 q)) stQ) := by
        have h := sc_stmt_seq_returned p o (F - 3) (by omega) stJ whileS
          failRet (.scalar (.int false 64 q)) stQ
          (by
            have h' : runTask p o (F - 3 - 1) (.stmt stJ whileS) =
                .ex (.returned (.scalar (.int false 64 q)) stQ) := by
              simpa [show F - 3 - 1 = F - 4 by omega] using hWhileS
            exact h')
        simpa [whileRet] using h
      have hFinal := hDeclD_of _ stQ (hDeclN_of _ stQ (hDeclJ_of _ stQ hWhileRet))
      refine ⟨stQ, ?_, ?_, ?_, ?_⟩
      · simpa [st0] using hFinal
      · simp [stQ, tlState]
      · simp [stQ, tlState, initialState]
      · simp [stQ, tlState, initialState]

theorem tailClose_program_wf : tailCloseProgram.wf = true := by
  decide

theorem tailClose_program_denotation
    (pbytes : Nat → UInt8) (n start i0 : Nat)
    (hn : n + 2 < 2 ^ 64) (hs : start < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∃ v st, call tailCloseProgram ExternOracle.never (tailCloseFuel n) 1
        [.singlePtr parserPtr parserTy, .scalar (.int false 64 start)]
        (parserDocStartState pbytes n i0) = .ok v st ∧
      (match tailCloseModel pbytes n start with
       | some j =>
           v = .ok tailCloseRetTy (.scalar (.int false 64 j)) ∧
           st = { initialState with heap := parserDocHeap pbytes n i0 }
       | none =>
           v = .err tailCloseRetTy refusedCode ∧
           st = { initialState with heap := tailCloseFailHeap pbytes n i0 }) := by
  let p : Program := tailCloseProgram
  let o : ExternOracle := ExternOracle.never
  let F : Nat := tailCloseFuel n
  let stCall : State := parserDocStartState pbytes n i0
  let startArg : Val := .scalar (.int false 64 start)
  let selfArg : Val := selfVal
  let entry : State :=
    { stCall with env := Env.ofParams tailCloseFunc.params [selfArg, startArg], defers := [] }
  have hfunc1 : tailCloseProgram.func? 1 = some tailCloseFunc := by
    simp [tailCloseProgram, failFunc, tailCloseFunc, Program.func?]
  have hfunc0 : tailCloseProgram.func? 0 = some failFunc := by
    simp [tailCloseProgram, failFunc, Program.func?]
  have hlayout : tailCloseProgram.layout = parserErrorLayout := rfl
  have hglob : tailCloseProgram.globals = tailCloseGlobals := rfl
  have hbig : n + 512 ≤ F := by
    have h := le_skipWsFuel n 512 (by decide)
    simpa [F, tailCloseFuel, skipWsFuel] using h
  have hbodyMatch := runTlBody p o hlayout hfunc0 hglob pbytes n i0 start
    hn hs hi (F - 2) (by omega)
  have hentryEq : entry = tlEntryState pbytes n i0 start := by
    simp [entry, stCall, parserDocStartState, tlEntryState, tlEntryEnv,
      startVal, startArg, selfArg, selfVal, tailCloseFunc, Env.ofParams,
      initialState]
  cases hm : tailCloseModel pbytes n start with
  | none =>
      have hb := hbodyMatch
      rw [hm] at hb
      rcases hb with ⟨stBody, hrun, hheap, hdef, hnext⟩
      have hbody' : runTask p o (F - 2)
          (.stmt entry tailCloseFunc.body) =
          .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
        have hbdy : tailCloseFunc.body = declD := tailCloseFunc_body_eq
        have he : entry = tlEntryState pbytes n i0 start := hentryEq.symm
        rw [hbdy, he]
        simpa [p, o, tlEntryState] using hrun
      have hblock : runTask p o (F - 1)
          (.stmt entry (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
          .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
        have h := sc_stmt_block_returned p o (F - 1) (by omega) entry
          tailCloseFunc.span tailCloseFunc.body
          (.err scanErrorTy refusedCode) stBody
          (by
            have h' : runTask p o (F - 1 - 1)
                (.stmt { entry with defers := [] } tailCloseFunc.body) =
                .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
              simpa [show F - 1 - 1 = F - 2 by omega, entry]
                using hbody'
            exact h')
          hdef
        have hstEq : ({ stBody with defers := [] } : State) = stBody := by
          cases stBody with
          | mk env heap defers nextAlloc => simp_all
        simpa [entry, hentryEq, hstEq] using h
      have hlen : ([selfArg, startArg] : List Val).length =
          tailCloseFunc.params.length := rfl
      let stBody' : State := { stBody with env := stCall.env, defers := stCall.defers }
      have hnotret : (.err scanErrorTy refusedCode : Val).hasTy
          tailCloseFunc.ret = false := by
        change tyEqD scanErrorTy tailCloseRetTy = false
        decide
      have hnotok : (.err scanErrorTy refusedCode : Val).hasTy Ty.u64 = false := by
        change tyEqD scanErrorTy Ty.u64 = false
        decide
      have hcontains : scanErrorCodes.contains refusedCode = true := by decide
      have hcallRun := sc_call_errorUnion_err p o F (by omega) 1
        [selfArg, startArg] stCall tailCloseFunc scanErrorCodes Ty.u64
        scanErrorTy refusedCode stBody hfunc1 hlen rfl hnotret hnotok
        hcontains
        (by
          have h' : runTask p o (F - 1)
              (.stmt { stCall with
                env := Env.ofParams tailCloseFunc.params [selfArg, startArg],
                defers := [] }
                (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
              .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
            simpa [entry] using hblock
          exact h')
      have hstate : stBody' =
          { initialState with heap := tailCloseFailHeap pbytes n i0 } := by
        simp [stBody', stCall, parserDocStartState, initialState, hheap, hnext]
      have hcall : call tailCloseProgram ExternOracle.never (tailCloseFuel n) 1
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 start)]
          (parserDocStartState pbytes n i0) =
          .ok (.err tailCloseRetTy refusedCode)
            { initialState with heap := tailCloseFailHeap pbytes n i0 } := by
        simp only [call]
        have hcallTask : runTask tailCloseProgram ExternOracle.never
            (tailCloseFuel n)
            (.call 1 [.singlePtr parserPtr parserTy,
              .scalar (.int false 64 start)]
              (parserDocStartState pbytes n i0)) =
            .run (.ok (.err tailCloseRetTy refusedCode) stBody') := by
          simpa [p, o, F, stCall, selfArg, startArg, selfVal, tailCloseFunc,
            stBody'] using hcallRun
        rw [hcallTask, hstate]
        rfl
      refine ⟨.err tailCloseRetTy refusedCode,
        { initialState with heap := tailCloseFailHeap pbytes n i0 }, ?_, rfl, ?_⟩
      · simpa [selfArg, startArg] using hcall
      · simp [selfArg, startArg]
  | some q =>
      have hb := hbodyMatch
      rw [hm] at hb
      rcases hb with ⟨stBody, hrun, hheap, hdef, hnext⟩
      have hbody' : runTask p o (F - 2)
          (.stmt entry tailCloseFunc.body) =
          .ex (.returned (.scalar (.int false 64 q)) stBody) := by
        have hbdy : tailCloseFunc.body = declD := tailCloseFunc_body_eq
        have he : entry = tlEntryState pbytes n i0 start := hentryEq.symm
        rw [hbdy, he]
        simpa [p, o, tlEntryState] using hrun
      have hblock : runTask p o (F - 1)
          (.stmt entry (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
          .ex (.returned (.scalar (.int false 64 q)) stBody) := by
        have h := sc_stmt_block_returned p o (F - 1) (by omega) entry
          tailCloseFunc.span tailCloseFunc.body
          (.scalar (.int false 64 q)) stBody
          (by
            have h' : runTask p o (F - 1 - 1)
                (.stmt { entry with defers := [] } tailCloseFunc.body) =
                .ex (.returned (.scalar (.int false 64 q)) stBody) := by
              simpa [show F - 1 - 1 = F - 2 by omega, entry]
                using hbody'
            exact h')
          hdef
        have hstEq : ({ stBody with defers := [] } : State) = stBody := by
          cases stBody with
          | mk env heap defers nextAlloc => simp_all
        simpa [entry, hentryEq, hstEq] using h
      have hlen : ([selfArg, startArg] : List Val).length =
          tailCloseFunc.params.length := rfl
      let stBody' : State := { stBody with env := stCall.env, defers := stCall.defers }
      have hvok : (.scalar (.int false 64 q) : Val).hasTy Ty.u64 = true := by
        simp [Val.hasTy, Val.ty?, ty_beq_self]
      have hnotret : (.scalar (.int false 64 q) : Val).hasTy
          (.errorUnion scanErrorCodes Ty.u64) = false := by
        change tyEqD Ty.u64 (.errorUnion scanErrorCodes Ty.u64) = false
        decide
      have hcallRun := sc_call_errorUnion_ok p o F (by omega) 1
        [selfArg, startArg] stCall tailCloseFunc scanErrorCodes Ty.u64
        (.scalar (.int false 64 q)) stBody hfunc1 hlen rfl hvok hnotret
        (by
          have h' : runTask p o (F - 1)
              (.stmt { stCall with
                env := Env.ofParams tailCloseFunc.params [selfArg, startArg],
                defers := [] }
                (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
              .ex (.returned (.scalar (.int false 64 q)) stBody) := by
            simpa [entry] using hblock
          exact h')
      have hstate : stBody' =
          { initialState with heap := parserDocHeap pbytes n i0 } := by
        simp [stBody', stCall, parserDocStartState, initialState, hheap, hnext]
      have hcall : call tailCloseProgram ExternOracle.never (tailCloseFuel n) 1
          [.singlePtr parserPtr parserTy, .scalar (.int false 64 start)]
          (parserDocStartState pbytes n i0) =
          .ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { initialState with heap := parserDocHeap pbytes n i0 } := by
        simp only [call]
        have hcallTask : runTask tailCloseProgram ExternOracle.never
            (tailCloseFuel n)
            (.call 1 [.singlePtr parserPtr parserTy,
              .scalar (.int false 64 start)]
              (parserDocStartState pbytes n i0)) =
            .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q))) stBody') := by
          simpa [p, o, F, stCall, selfArg, startArg, selfVal, tailCloseFunc,
            stBody'] using hcallRun
        rw [hcallTask, hstate]
        rfl
      refine ⟨.ok tailCloseRetTy (.scalar (.int false 64 q)),
        { initialState with heap := parserDocHeap pbytes n i0 }, ?_, rfl, ?_⟩
      · simpa [selfArg, startArg] using hcall
      · simp

/-- A call to the tail-close function of any program with the same layout,
globals, and `fail`/`tailClose` function identities denotes the tail scan and
restores the caller's environment and defer stack. -/
theorem tailCloseFunc_call_denotation
    (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc0 : p.func? 0 = some failFunc)
    (hfunc1 : p.func? 1 = some tailCloseFunc)
    (hglob : p.globals = tailCloseGlobals)
    (pbytes : Nat → UInt8) (n i0 start : Nat)
    (hn : n + 2 < 2 ^ 64) (hs : start < 2 ^ 64) (hi : i0 < 2 ^ 64)
    (st : State) (hheap : st.heap = parserDocHeap pbytes n i0)
    (hnext : st.nextAlloc = 0)
    (F : Nat) (hF : n + 400 ≤ F) :
    match tailCloseModel pbytes n start with
    | some q =>
        runTask p o F
            (.call 1 [.singlePtr parserPtr parserTy,
              .scalar (.int false 64 start)] st) =
          .run (.ok (.ok tailCloseRetTy (.scalar (.int false 64 q)))
            { st with heap := parserDocHeap pbytes n i0 })
    | none =>
        runTask p o F
            (.call 1 [.singlePtr parserPtr parserTy,
              .scalar (.int false 64 start)] st) =
          .run (.ok (.err tailCloseRetTy refusedCode)
            { st with heap := tailCloseFailHeap pbytes n i0 }) := by
  let startArg : Val := .scalar (.int false 64 start)
  let paramEnv : Env := Env.ofParams tailCloseFunc.params [selfVal, startArg]
  let entry : State := { st with env := paramEnv, defers := [] }
  have hentryEq : entry = tlEntryState pbytes n i0 start := by
    cases st with
    | mk env heap defers nextAlloc =>
        simp_all [entry, paramEnv, tlEntryState, tlEntryEnv, tailCloseFunc,
          Env.ofParams, selfVal, startArg, startVal, initialState]
  have hbodyMatch := runTlBody p o hlayout hfunc0 hglob pbytes n i0 start
    hn hs hi (F - 2) (by omega)
  have hlen : ([selfVal, startArg] : List Val).length =
      tailCloseFunc.params.length := rfl
  cases hm : tailCloseModel pbytes n start with
  | none =>
      have hb := hbodyMatch
      rw [hm] at hb
      rcases hb with ⟨stBody, hrun, hheapBody, hdef, hnextBody⟩
      have hbody' : runTask p o (F - 2)
          (.stmt entry tailCloseFunc.body) =
          .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
        have hbdy : tailCloseFunc.body = declD := tailCloseFunc_body_eq
        rw [hbdy, hentryEq]
        simpa using hrun
      have hblock : runTask p o (F - 1)
          (.stmt entry (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
          .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
        have h := sc_stmt_block_returned p o (F - 1) (by omega) entry
          tailCloseFunc.span tailCloseFunc.body
          (.err scanErrorTy refusedCode) stBody
          (by
            have h' : runTask p o (F - 1 - 1)
                (.stmt { entry with defers := [] } tailCloseFunc.body) =
                .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
              simpa [show F - 1 - 1 = F - 2 by omega, entry]
                using hbody'
            exact h')
          hdef
        have hstEq : ({ stBody with defers := [] } : State) = stBody := by
          cases stBody with
          | mk env heap defers nextAlloc => simp_all
        simpa [entry, hstEq] using h
      have hnotret : (.err scanErrorTy refusedCode : Val).hasTy
          tailCloseFunc.ret = false := by
        change tyEqD scanErrorTy tailCloseRetTy = false
        decide
      have hnotok : (.err scanErrorTy refusedCode : Val).hasTy Ty.u64 = false := by
        change tyEqD scanErrorTy Ty.u64 = false
        decide
      have hcontains : scanErrorCodes.contains refusedCode = true := by decide
      have hcallRun := sc_call_errorUnion_err p o F (by omega) 1
        [selfVal, startArg] st tailCloseFunc scanErrorCodes Ty.u64
        scanErrorTy refusedCode stBody hfunc1 hlen rfl hnotret hnotok
        hcontains
        (by
          have h' : runTask p o (F - 1)
              (.stmt { st with
                env := Env.ofParams tailCloseFunc.params [selfVal, startArg],
                defers := [] }
                (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
              .ex (.returned (.err scanErrorTy refusedCode) stBody) := by
            simpa [entry] using hblock
          exact h')
      have hstate : { stBody with env := st.env, defers := st.defers } =
          { st with heap := tailCloseFailHeap pbytes n i0 } := by
        cases st with
        | mk env heap defers nextAlloc =>
            simp_all
      simpa [startArg, hstate, tailCloseFunc, selfVal] using hcallRun
  | some q =>
      have hb := hbodyMatch
      rw [hm] at hb
      rcases hb with ⟨stBody, hrun, hheapBody, hdef, hnextBody⟩
      have hbody' : runTask p o (F - 2)
          (.stmt entry tailCloseFunc.body) =
          .ex (.returned (.scalar (.int false 64 q)) stBody) := by
        have hbdy : tailCloseFunc.body = declD := tailCloseFunc_body_eq
        rw [hbdy, hentryEq]
        simpa using hrun
      have hblock : runTask p o (F - 1)
          (.stmt entry (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
          .ex (.returned (.scalar (.int false 64 q)) stBody) := by
        have h := sc_stmt_block_returned p o (F - 1) (by omega) entry
          tailCloseFunc.span tailCloseFunc.body
          (.scalar (.int false 64 q)) stBody
          (by
            have h' : runTask p o (F - 1 - 1)
                (.stmt { entry with defers := [] } tailCloseFunc.body) =
                .ex (.returned (.scalar (.int false 64 q)) stBody) := by
              simpa [show F - 1 - 1 = F - 2 by omega, entry]
                using hbody'
            exact h')
          hdef
        have hstEq : ({ stBody with defers := [] } : State) = stBody := by
          cases stBody with
          | mk env heap defers nextAlloc => simp_all
        simpa [entry, hstEq] using h
      have hvok : (.scalar (.int false 64 q) : Val).hasTy Ty.u64 = true := by
        simp [Val.hasTy, Val.ty?, ty_beq_self]
      have hnotret : (.scalar (.int false 64 q) : Val).hasTy
          (.errorUnion scanErrorCodes Ty.u64) = false := by
        change tyEqD Ty.u64 (.errorUnion scanErrorCodes Ty.u64) = false
        decide
      have hcallRun := sc_call_errorUnion_ok p o F (by omega) 1
        [selfVal, startArg] st tailCloseFunc scanErrorCodes Ty.u64
        (.scalar (.int false 64 q)) stBody hfunc1 hlen rfl hvok hnotret
        (by
          have h' : runTask p o (F - 1)
              (.stmt { st with
                env := Env.ofParams tailCloseFunc.params [selfVal, startArg],
                defers := [] }
                (Stmt.block tailCloseFunc.span tailCloseFunc.body)) =
              .ex (.returned (.scalar (.int false 64 q)) stBody) := by
            simpa [entry] using hblock
          exact h')
      have hstate : { stBody with env := st.env, defers := st.defers } =
          { st with heap := parserDocHeap pbytes n i0 } := by
        cases st with
        | mk env heap defers nextAlloc =>
            simp_all
      simpa [startArg, hstate, tailCloseFunc, selfVal] using hcallRun

end Zjson.Theory.ZigSubset.SourceClosure
