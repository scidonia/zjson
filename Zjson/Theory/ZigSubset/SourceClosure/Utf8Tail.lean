/-
Source denotation of the shipped `sink.utf8TailComplete` slice
(`python/src/zigolean_sink.zig:186-206`): the final-character completeness
check scans at most three trailing continuation bytes and compares the final
byte against the source lead-byte ranges.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

/-- One continuation-byte scan iteration; fuel 3 is exact because the source
guard is `cont < 3`. -/
def utf8TailLoopAux (pbytes : Nat → UInt8) : Nat → Nat → Nat → Nat × Nat
  | 0, i, cont => (i, cont)
  | k + 1, i, cont =>
      if i > 0 ∧ ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3 then
        utf8TailLoopAux pbytes k (i - 1) (cont + 1)
      else (i, cont)

def utf8TailScan (pbytes : Nat → UInt8) (n : Nat) : Nat :=
  if n = 0 then 0 else (utf8TailLoopAux pbytes 3 (n - 1) 0).1

/-- `none` is the source `else return false` case. -/
def utf8TailNeed (c : UInt8) : Option Nat :=
  if c.toNat < 0x80 then some 1
  else if 0xC2 ≤ c.toNat ∧ c.toNat ≤ 0xDF then some 2
  else if 0xE0 ≤ c.toNat ∧ c.toNat ≤ 0xEF then some 3
  else if 0xF0 ≤ c.toNat ∧ c.toNat ≤ 0xF4 then some 4
  else none

def utf8TailCompleteModel (pbytes : Nat → UInt8) (n : Nat) : Bool :=
  if n = 0 then true
  else
    let i := utf8TailScan pbytes n
    match utf8TailNeed (pbytes i) with
    | none => false
    | some need => decide (n - i = need)

/-- The initialized `n`-byte document allocation at allocation 0. -/
def utf8TailAlloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n
    bytes := fun j => if j < n then pbytes j else 0
    init := fun j => decide (j < n) }

def utf8TailPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def utf8TailStartHeap (pbytes : Nat → UInt8) (n : Nat) : Heap :=
  Heap.empty.setAlloc 0 (utf8TailAlloc pbytes n)

def utf8TailStartState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { initialState with heap := utf8TailStartHeap pbytes n }

def utf8TailPVal : Val := .manyPtr utf8TailPtr Ty.u8
def utf8TailNVal (n : Nat) : Val := .scalar (.int false 64 n)

/-! ## Private proof helpers -/

private abbrev s100 : Span := ⟨0, 100⟩

/-! ### Environments and states -/

private def utfParams (n : Nat) : Env :=
  [⟨0, utf8TailPVal, .const⟩, ⟨1, utf8TailNVal n, .const⟩]

private def utfLoopEnv (n i cont : Nat) : Env :=
  ⟨3, .scalar (.int false 64 cont), .var⟩ ::
    ⟨2, .scalar (.int false 64 i), .var⟩ :: utfParams n

private def utfCVal (c : Nat) : Val := .scalar (.int false 8 c)
private def utfNeedVal (m : Nat) : Val := .scalar (.int false 64 m)

private def utfEnv4 (n i cont c : Nat) : Env :=
  ⟨4, utfCVal c, .const⟩ :: utfLoopEnv n i cont

private def utfEnv5 (n i cont c need : Nat) : Env :=
  ⟨5, utfNeedVal need, .var⟩ :: utfEnv4 n i cont c

private def utfState (pbytes : Nat → UInt8) (n : Nat) (env : Env) : State :=
  { initialState with heap := utf8TailStartHeap pbytes n, env := env }

private def utfEntryState (pbytes : Nat → UInt8) (n : Nat) : State :=
  utfState pbytes n (utfParams n)


private theorem utfParams_lookup1 (n : Nat) :
    Env.lookup (utfParams n) 1 = some ⟨1, utf8TailNVal n, .const⟩ := by
  simp [utfParams, Env.lookup]

private theorem utfLoopEnv_lookup0 (n i cont : Nat) :
    Env.lookup (utfLoopEnv n i cont) 0 =
      some ⟨0, utf8TailPVal, .const⟩ := by
  simp [utfLoopEnv, utfParams, Env.lookup]


private theorem utfLoopEnv_lookup2 (n i cont : Nat) :
    Env.lookup (utfLoopEnv n i cont) 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
  simp [utfLoopEnv, utfParams, Env.lookup]

private theorem utfLoopEnv_lookup3 (n i cont : Nat) :
    Env.lookup (utfLoopEnv n i cont) 3 =
      some ⟨3, .scalar (.int false 64 cont), .var⟩ := by
  simp [utfLoopEnv, utfParams, Env.lookup]



private theorem utfEnv5_lookup1 (n i cont c m : Nat) :
    Env.lookup (utfEnv5 n i cont c m) 1 =
      some ⟨1, utf8TailNVal n, .const⟩ := by
  simp [utfEnv5, utfEnv4, utfLoopEnv, utfParams, utfCVal, utfNeedVal, Env.lookup]

private theorem utfEnv5_lookup2 (n i cont c m : Nat) :
    Env.lookup (utfEnv5 n i cont c m) 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
  simp [utfEnv5, utfEnv4, utfLoopEnv, utfParams, utfCVal, utfNeedVal, Env.lookup]


private theorem utfEnv5_lookup4 (n i cont c m : Nat) :
    Env.lookup (utfEnv5 n i cont c m) 4 =
      some ⟨4, utfCVal c, .const⟩ := by
  simp [utfEnv5, utfEnv4, utfNeedVal, Env.lookup]

private theorem utfEnv5_lookup5 (n i cont c m : Nat) :
    Env.lookup (utfEnv5 n i cont c m) 5 =
      some ⟨5, utfNeedVal m, .var⟩ := by
  simp [utfEnv5, Env.lookup]

private theorem utfLoopEnv_assign2 (n i cont j : Nat) :
    Env.assign? (utfLoopEnv n i cont) 2 (.scalar (.int false 64 j)) =
      .ok (utfLoopEnv n j cont) := by
  simp [utfLoopEnv, utfParams, Env.assign?]

private theorem utfLoopEnv_assign3 (n i cont j : Nat) :
    Env.assign? (utfLoopEnv n i cont) 3 (.scalar (.int false 64 j)) =
      .ok (utfLoopEnv n i j) := by
  simp [utfLoopEnv, utfParams, Env.assign?]

private theorem utfEnv5_assign5 (n i cont c need j : Nat) :
    Env.assign? (utfEnv5 n i cont c need) 5 (.scalar (.int false 64 j)) =
      .ok (utfEnv5 n i cont c j) := by
  simp [utfEnv5, utfEnv4, utfNeedVal, Env.assign?]

/-! ### Named program pieces -/

private def utfPExpr : Expr := .local s100 0 (.manyPtr true Ty.u8)
private def utfNExpr : Expr := .local s100 1 Ty.u64
private def utfIExpr : Expr := .local s100 2 Ty.u64
private def utfContExpr : Expr := .local s100 3 Ty.u64
private def utfCExpr : Expr := .local s100 4 Ty.u8
private def utfNeedExpr : Expr := .local s100 5 Ty.u64
private def utfSkip : Stmt := .skip s100
private def utfRetTrue : Stmt := .ret s100 (.boolLit s100 true)
private def utfRetFalse : Stmt := .ret s100 (.boolLit s100 false)

private def utfIdxI : Expr :=
  .index s100 Ty.u8 utfPExpr (.cast s100 .intCast Ty.usize utfIExpr)
private def utfCond0 : Expr :=
  .binop s100 .bool .eq utfNExpr (.intLit s100 Ty.u64 0)
private def utfInitI : Expr :=
  .binop s100 Ty.u64 .sub utfNExpr (.intLit s100 Ty.u64 1)
private def utfGtI : Expr :=
  .binop s100 .bool .gt utfIExpr (.intLit s100 Ty.u64 0)
private def utfBitAndC0 : Expr :=
  .binop s100 Ty.u8 .bitAnd utfIdxI (.intLit s100 Ty.u8 0xC0)
private def utfEq80 : Expr :=
  .binop s100 .bool .eq utfBitAndC0 (.intLit s100 Ty.u8 0x80)
private def utfCondWhileL : Expr :=
  .binop s100 .bool .and utfGtI utfEq80
private def utfLtCont3 : Expr :=
  .binop s100 .bool .lt utfContExpr (.intLit s100 Ty.u64 3)
private def utfCondWhile : Expr :=
  .binop s100 .bool .and utfCondWhileL utfLtCont3
private def utfDecI : Expr :=
  .binop s100 Ty.u64 .sub utfIExpr (.intLit s100 Ty.u64 1)
private def utfIncCont : Expr :=
  .binop s100 Ty.u64 .add utfContExpr (.intLit s100 Ty.u64 1)
private def utfWhileBody : Stmt :=
  .seq s100 (.assign s100 2 utfDecI)
    (.seq s100 (.assign s100 3 utfIncCont) utfSkip)
private def utfCond1 : Expr :=
  .binop s100 .bool .lt utfCExpr (.intLit s100 Ty.u8 0x80)
private def utfCond2L : Expr :=
  .binop s100 .bool .ge utfCExpr (.intLit s100 Ty.u8 0xC2)
private def utfCond2R : Expr :=
  .binop s100 .bool .le utfCExpr (.intLit s100 Ty.u8 0xDF)
private def utfCond2 : Expr := .binop s100 .bool .and utfCond2L utfCond2R
private def utfCond3L : Expr :=
  .binop s100 .bool .ge utfCExpr (.intLit s100 Ty.u8 0xE0)
private def utfCond3R : Expr :=
  .binop s100 .bool .le utfCExpr (.intLit s100 Ty.u8 0xEF)
private def utfCond3 : Expr := .binop s100 .bool .and utfCond3L utfCond3R
private def utfCond4L : Expr :=
  .binop s100 .bool .ge utfCExpr (.intLit s100 Ty.u8 0xF0)
private def utfCond4R : Expr :=
  .binop s100 .bool .le utfCExpr (.intLit s100 Ty.u8 0xF4)
private def utfCond4 : Expr := .binop s100 .bool .and utfCond4L utfCond4R
private def utfNeed1 : Stmt := .assign s100 5 (.intLit s100 Ty.u64 1)
private def utfNeed2 : Stmt := .assign s100 5 (.intLit s100 Ty.u64 2)
private def utfNeed3 : Stmt := .assign s100 5 (.intLit s100 Ty.u64 3)
private def utfNeed4 : Stmt := .assign s100 5 (.intLit s100 Ty.u64 4)
private def utfNeedTree4 : Stmt :=
  .ite s100 utfCond4 utfNeed4 utfRetFalse
private def utfNeedTree3 : Stmt :=
  .ite s100 utfCond3 utfNeed3 utfNeedTree4
private def utfNeedTree2 : Stmt :=
  .ite s100 utfCond2 utfNeed2 utfNeedTree3
private def utfNeedTree : Stmt :=
  .ite s100 utfCond1 utfNeed1 utfNeedTree2
private def utfSubNI : Expr :=
  .binop s100 Ty.u64 .sub utfNExpr utfIExpr
private def utfRetEqExpr : Expr :=
  .binop s100 .bool .eq utfSubNI utfNeedExpr
private def utfRetEq : Stmt := .ret s100 utfRetEqExpr
private def utfRestNeed : Stmt :=
  .decl s100 .var 5 Ty.u64 (.intLit s100 Ty.u64 0)
    (.seq s100 utfNeedTree utfRetEq)
private def utfRestC : Stmt :=
  .decl s100 .const 4 Ty.u8 utfIdxI utfRestNeed
private def utfWhileStmt : Stmt :=
  .while s100 utfCondWhile none utfWhileBody
private def utfRestWhile : Stmt :=
  .seq s100 utfWhileStmt utfRestC
private def utfRestCont : Stmt :=
  .decl s100 .var 3 Ty.u64 (.intLit s100 Ty.u64 0) utfRestWhile
private def utfRestI : Stmt :=
  .decl s100 .var 2 Ty.u64 utfInitI utfRestCont
private def utfIte0 : Stmt :=
  .ite s100 utfCond0 utfRetTrue utfSkip
private def utfBody : Stmt :=
  .seq s100 utfIte0 utfRestI

private theorem utfBody_eq : utf8TailCompleteFunc.body = utfBody := rfl

/-! ### Arithmetic and cast evaluation -/

private theorem ofIntAt_u64 (n : Nat) (hn : n < 2 ^ 64) :
    Val.ofIntAt? Ty.u64 n = some (.scalar (.int false 64 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64, hn]

private theorem ofIntAt_u8 (n : Nat) (hn : n < 2 ^ 8) :
    Val.ofIntAt? Ty.u8 n = some (.scalar (.int false 8 n)) := by
  simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8, hn]

private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true := by
      change Val.eq (Val.scalar (.int false w x))
        (Val.scalar (.int false w x)) = true
      exact Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse :
        (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem evalBin_eq_int (w x y : Nat) :
    evalBin .eq (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x = y)))) := by
  simp [evalBin, val_int_eq_decide]

private theorem evalBin_lt_int (w x y : Nat) :
    evalBin .lt (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x < y)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_le_int (w x y : Nat) :
    evalBin .le (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x ≤ y)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_gt_int (w x y : Nat) :
    evalBin .gt (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (y < x)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_ge_int (w x y : Nat) :
    evalBin .ge (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (y ≤ x)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_bitAnd_int (w x y : Nat) :
    evalBin .bitAnd (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.int false w (x &&& y))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_and_bool (a b : Bool) :
    evalBin .and (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a && b))) := by
  simp [evalBin, Val.asBool?]

private theorem evalBin_sub_u64 (m n : Nat) (hm : m < 2 ^ 64) (hle : n ≤ m) :
    evalBin .sub (.scalar (.int false 64 m)) (.scalar (.int false 64 n)) =
      .ok (.scalar (.int false 64 (m - n))) := by
  have hlt : m - n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le m n) hm
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, hle, hlt]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalCast_intCast_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi]

private theorem decide_and_eq (a b : Prop) [Decidable a] [Decidable b] :
    (decide a && decide b) = decide (a ∧ b) := by
  by_cases ha : a
  · have da : decide a = true := decide_eq_true ha
    by_cases hb : b
    · have db : decide b = true := decide_eq_true hb
      have dab : decide (a ∧ b) = true := decide_eq_true ⟨ha, hb⟩
      simp [da, db, dab]
    · have db : decide b = false := decide_eq_false hb
      have dab : decide (a ∧ b) = false :=
        decide_eq_false (fun h => hb h.2)
      simp [da, db, dab]
  · have da : decide a = false := decide_eq_false ha
    have dab : decide (a ∧ b) = false :=
      decide_eq_false (fun h => ha h.1)
    simp [da, dab]

private theorem decide_and3_eq (a b c : Prop)
    [Decidable a] [Decidable b] [Decidable c] :
    ((decide a && decide b) && decide c) = decide (a ∧ b ∧ c) := by
  by_cases ha : a
  · have da : decide a = true := decide_eq_true ha
    by_cases hb : b
    · have db : decide b = true := decide_eq_true hb
      by_cases hc : c
      · have dc : decide c = true := decide_eq_true hc
        have d : decide (a ∧ b ∧ c) = true := decide_eq_true ⟨ha, hb, hc⟩
        simp [da, db, dc, d]
      · have dc : decide c = false := decide_eq_false hc
        have d : decide (a ∧ b ∧ c) = false :=
          decide_eq_false (fun h => hc h.2.2)
        simp [da, db, dc, d]
    · have db : decide b = false := decide_eq_false hb
      have d : decide (a ∧ b ∧ c) = false :=
        decide_eq_false (fun h => hb h.2.1)
      simp [da, db, d]
  · have da : decide a = false := decide_eq_false ha
    have d : decide (a ∧ b ∧ c) = false :=
      decide_eq_false (fun h => ha h.1)
    simp [da, d]

/-! ### Pointer reads -/

private theorem utfHeap_lookup (pbytes : Nat → UInt8) (n : Nat) :
    (utf8TailStartHeap pbytes n).lookup 0 = some (utf8TailAlloc pbytes n) := by
  simp [utf8TailStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem utfReadVal_u8_index (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) :
    PtrOps.readVal? utf8TailPtr Ty.u8 (utf8TailStartHeap pbytes n) i =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hlook := utfHeap_lookup pbytes n
  have hptrBytes : utf8TailPtr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hun : Ptr.uninit? (utf8TailAlloc pbytes n) i 1 = none := by
    have hlt : i < n := hi
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, utf8TailAlloc, hlt]
  have hfault : Ptr.readFault? utf8TailPtr (utf8TailStartHeap pbytes n) i = none := by
    unfold Ptr.readFault?
    simp only [utf8TailPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one, Nat.zero_add]
    have hb : decide (i + 1 ≤ (utf8TailAlloc pbytes n).extent) = true := by
      have hle : i + 1 ≤ n := by omega
      simp [utf8TailAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (utf8TailAlloc pbytes n) i 1 = (pbytes i).toNat := by
    have hlt : i < n := hi
    simp [Ptr.bytesNat, utf8TailAlloc, hlt]
  have hread : Ptr.read? utf8TailPtr (utf8TailStartHeap pbytes n) i =
      .ok (pbytes i).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, utf8TailPtr, hbytes]
  have hval : Val.ofIntAt? Ty.u8 (pbytes i).toNat =
      some (.scalar (.int false 8 (pbytes i).toNat)) := by
    have hlt := (pbytes i).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem evalIndex_utfPtr (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) :
    evalIndex (utf8TailStartHeap pbytes n) utf8TailPVal
        (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hrv := utfReadVal_u8_index pbytes n i hi
  simp [evalIndex, Val.asNat?, utf8TailPVal, hrv, liftAccessExcept]

/-! ### Expression run wrappers -/

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (a : Expr) (va v : Val)
    (ha : runTask p o fuel (.expr st a) = .ev (.ok va st))
    (hc : evalCast k ty va = .ok v) :
    runTask p o (fuel + 1) (.expr st (.cast s k ty a)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha, hc]

private theorem runTask_expr_index (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty)
    (base idx : Expr) (vb vi v : Val)
    (hb : runTask p o fuel (.expr st base) = .ev (.ok vb st))
    (hi : runTask p o fuel (.expr st idx) = .ev (.ok vi st))
    (hev : evalIndex st.heap vb vi = .ok v) :
    runTask p o (fuel + 1) (.expr st (.index s ty base idx)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, hb, hi, hev]

private theorem runTask_expr_boolLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (b : Bool) :
    runTask p o (fuel + 1) (.expr st (.boolLit s b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  rw [runTask.eq_def]

private theorem runExprAt_local (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (x : LocalId) (ty : Ty) (b : Binding)
    (hF : 1 ≤ F) (h : Env.lookup st.env x = some b) :
    runTask p o F (.expr st (.local s100 x ty)) =
      .ev (.ok b.val st) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  exact runTask_expr_local p o K st s100 x ty b h

private theorem runExprAt_intLit (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (ty : Ty) (n : Nat) (v : Val)
    (hF : 1 ≤ F) (hv : Val.ofIntAt? ty n = some v) :
    runTask p o F (.expr st (.intLit s100 ty n)) =
      .ev (.ok v st) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  exact runTask_expr_intLit p o K st s100 ty n v hv

private theorem runExprAt_boolLit (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (b : Bool) (hF : 1 ≤ F) :
    runTask p o F (.expr st (.boolLit s100 b)) =
      .ev (.ok (.scalar (.bool b)) st) := by
  obtain ⟨K, rfl⟩ : ∃ K, F = K + 1 := ⟨F - 1, by omega⟩
  exact runTask_expr_boolLit p o K st s100 b

private theorem runExprAt_binop (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (ty : Ty) (op : BinOp) (a b : Expr)
    (va vb r : Val)
    (hF : 1 ≤ F)
    (ha : runTask p o (F - 1) (.expr st a) = .ev (.ok va st))
    (hb : runTask p o (F - 1) (.expr st b) = .ev (.ok vb st))
    (hr : evalBin op va vb = .ok r) :
    runTask p o F (.expr st (.binop s100 ty op a b)) = .ev (.ok r st) := by
  have h := runTask_expr_binop p o (F - 1) st s100 ty op a b va vb r ha hb hr
  rwa [show F - 1 + 1 = F by omega] at h


/-! ### Specific expression evaluations -/

private theorem runUtfIdxExpr (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (pbytes : Nat → UInt8) (n i : Nat)
    (hF : 3 ≤ F)
    (hheap : st.heap = utf8TailStartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, utf8TailPVal, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    runTask p o F (.expr st utfIdxI) =
      .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
  have hbase : runTask p o (F - 1) (.expr st utfPExpr) =
      .ev (.ok utf8TailPVal st) :=
    runExprAt_local p o (F - 1) st 0 (.manyPtr true Ty.u8)
      ⟨0, utf8TailPVal, .const⟩ (by omega) h0
  have hloc : runTask p o (F - 2) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 2) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hcast : runTask p o (F - 1)
      (.expr st (.cast s100 .intCast Ty.usize utfIExpr)) =
      .ev (.ok (.scalar (.int false 64 i)) st) := by
    have h := runTask_expr_cast p o (F - 2) st s100 .intCast Ty.usize utfIExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) hloc
      (evalCast_intCast_u64_usize i hi64)
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have hev : evalIndex st.heap utf8TailPVal (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
    rw [hheap]
    exact evalIndex_utfPtr pbytes n i hin
  have hindex := runTask_expr_index p o (F - 1) st s100 Ty.u8 utfPExpr
    (.cast s100 .intCast Ty.usize utfIExpr)
    utf8TailPVal (.scalar (.int false 64 i))
    (.scalar (.int false 8 (pbytes i).toNat)) hbase hcast hev
  rwa [show F - 1 + 1 = F by omega] at hindex

private theorem runUtfCond0 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (n : Nat) (hF : 2 ≤ F)
    (h1 : Env.lookup st.env 1 = some ⟨1, utf8TailNVal n, .const⟩) :
    runTask p o F (.expr st utfCond0) =
      .ev (.ok (.scalar (.bool (decide (n = 0)))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfNExpr) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    runExprAt_local p o (F - 1) st 1 Ty.u64
      ⟨1, utf8TailNVal n, .const⟩ (by omega) h1
  have hzero : runTask p o (F - 1) (.expr st (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 0 _
      (by omega) (ofIntAt_u64 0 (by decide))
  have hbin := runExprAt_binop p o F st .bool .eq utfNExpr
    (.intLit s100 Ty.u64 0)
    (.scalar (.int false 64 n)) (.scalar (.int false 64 0))
    (.scalar (.bool (decide (n = 0)))) (by omega) hloc hzero
    (evalBin_eq_int 64 n 0)
  simpa [utfCond0, utfNExpr, utf8TailNVal] using hbin

private theorem runUtfInitI (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (n : Nat) (hF : 2 ≤ F)
    (h1 : Env.lookup st.env 1 = some ⟨1, utf8TailNVal n, .const⟩)
    (hn : n < 2 ^ 64) (hle : 1 ≤ n) :
    runTask p o F (.expr st utfInitI) =
      .ev (.ok (.scalar (.int false 64 (n - 1))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfNExpr) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    runExprAt_local p o (F - 1) st 1 Ty.u64
      ⟨1, utf8TailNVal n, .const⟩ (by omega) h1
  have hone : runTask p o (F - 1) (.expr st (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 1 _
      (by omega) (ofIntAt_u64 1 (by decide))
  have hbin := runExprAt_binop p o F st Ty.u64 .sub utfNExpr
    (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 n)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (n - 1))) (by omega) hloc hone
    (evalBin_sub_u64 n 1 hn hle)
  simpa [utfInitI, utfNExpr, utf8TailNVal] using hbin

private theorem runUtfDecI (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (i : Nat) (hF : 2 ≤ F)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hle : 1 ≤ i) :
    runTask p o F (.expr st utfDecI) =
      .ev (.ok (.scalar (.int false 64 (i - 1))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 1) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hone : runTask p o (F - 1) (.expr st (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 1 _
      (by omega) (ofIntAt_u64 1 (by decide))
  have hbin := runExprAt_binop p o F st Ty.u64 .sub utfIExpr
    (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (i - 1))) (by omega) hloc hone
    (evalBin_sub_u64 i 1 hi64 hle)
  simpa [utfDecI, utfIExpr] using hbin

private theorem runUtfIncCont (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (cont : Nat) (hF : 2 ≤ F)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 cont), .var⟩)
    (hsafe : cont + 1 < 2 ^ 64) :
    runTask p o F (.expr st utfIncCont) =
      .ev (.ok (.scalar (.int false 64 (cont + 1))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfContExpr) =
      .ev (.ok (.scalar (.int false 64 cont)) st) :=
    runExprAt_local p o (F - 1) st 3 Ty.u64
      ⟨3, .scalar (.int false 64 cont), .var⟩ (by omega) h3
  have hone : runTask p o (F - 1) (.expr st (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 1 _
      (by omega) (ofIntAt_u64 1 (by decide))
  have hbin := runExprAt_binop p o F st Ty.u64 .add utfContExpr
    (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 cont)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (cont + 1))) (by omega) hloc hone
    (evalBin_add_u64 cont 1 hsafe)
  simpa [utfIncCont, utfContExpr] using hbin

private theorem runUtfCond1 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 2 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩) :
    runTask p o F (.expr st utfCond1) =
      .ev (.ok (.scalar (.bool (decide (c < 0x80)))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfCExpr) =
      .ev (.ok (utfCVal c) st) :=
    runExprAt_local p o (F - 1) st 4 Ty.u8
      ⟨4, utfCVal c, .const⟩ (by omega) h4
  have hlit : runTask p o (F - 1) (.expr st (.intLit s100 Ty.u8 0x80)) =
      .ev (.ok (.scalar (.int false 8 0x80)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u8 0x80 _
      (by omega) (ofIntAt_u8 0x80 (by decide))
  have hbin := runExprAt_binop p o F st .bool .lt utfCExpr
    (.intLit s100 Ty.u8 0x80)
    (utfCVal c) (.scalar (.int false 8 0x80))
    (.scalar (.bool (decide (c < 0x80)))) (by omega) hloc hlit
    (evalBin_lt_int 8 c 0x80)
  simpa [utfCond1, utfCExpr, utfCVal] using hbin

private theorem runUtfCond2 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩) :
    runTask p o F (.expr st utfCond2) =
      .ev (.ok (.scalar (.bool (decide (0xC2 ≤ c ∧ c ≤ 0xDF)))) st) := by
  have hloc : runTask p o (F - 2) (.expr st utfCExpr) =
      .ev (.ok (utfCVal c) st) :=
    runExprAt_local p o (F - 2) st 4 Ty.u8
      ⟨4, utfCVal c, .const⟩ (by omega) h4
  have hlitL : runTask p o (F - 2) (.expr st (.intLit s100 Ty.u8 0xC2)) =
      .ev (.ok (.scalar (.int false 8 0xC2)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xC2 _
      (by omega) (ofIntAt_u8 0xC2 (by decide))
  have hlitR : runTask p o (F - 2) (.expr st (.intLit s100 Ty.u8 0xDF)) =
      .ev (.ok (.scalar (.int false 8 0xDF)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xDF _
      (by omega) (ofIntAt_u8 0xDF (by decide))
  have hge : runTask p o (F - 1) (.expr st utfCond2L) =
      .ev (.ok (.scalar (.bool (decide (0xC2 ≤ c)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .ge utfCExpr
      (.intLit s100 Ty.u8 0xC2)
      (utfCVal c) (.scalar (.int false 8 0xC2))
      (.scalar (.bool (decide (0xC2 ≤ c)))) (by omega) hloc hlitL
      (evalBin_ge_int 8 c 0xC2)
    simpa [utfCond2L, utfCExpr, utfCVal] using h
  have hle : runTask p o (F - 1) (.expr st utfCond2R) =
      .ev (.ok (.scalar (.bool (decide (c ≤ 0xDF)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .le utfCExpr
      (.intLit s100 Ty.u8 0xDF)
      (utfCVal c) (.scalar (.int false 8 0xDF))
      (.scalar (.bool (decide (c ≤ 0xDF)))) (by omega) hloc hlitR
      (evalBin_le_int 8 c 0xDF)
    simpa [utfCond2R, utfCExpr, utfCVal] using h
  have hand := runExprAt_binop p o F st .bool .and utfCond2L utfCond2R
    (.scalar (.bool (decide (0xC2 ≤ c))))
    (.scalar (.bool (decide (c ≤ 0xDF))))
    (.scalar (.bool (decide (0xC2 ≤ c) && decide (c ≤ 0xDF))))
    (by omega) hge hle (evalBin_and_bool _ _)
  have hdec : decide (0xC2 ≤ c ∧ c ≤ 0xDF) =
      (decide (0xC2 ≤ c) && decide (c ≤ 0xDF)) :=
    (decide_and_eq _ _).symm
  rw [hdec]
  simpa only [utfCond2] using hand

private theorem runUtfCond3 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩) :
    runTask p o F (.expr st utfCond3) =
      .ev (.ok (.scalar (.bool (decide (0xE0 ≤ c ∧ c ≤ 0xEF)))) st) := by
  have hloc : runTask p o (F - 2) (.expr st utfCExpr) =
      .ev (.ok (utfCVal c) st) :=
    runExprAt_local p o (F - 2) st 4 Ty.u8
      ⟨4, utfCVal c, .const⟩ (by omega) h4
  have hlitL : runTask p o (F - 2) (.expr st (.intLit s100 Ty.u8 0xE0)) =
      .ev (.ok (.scalar (.int false 8 0xE0)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xE0 _
      (by omega) (ofIntAt_u8 0xE0 (by decide))
  have hlitR : runTask p o (F - 2) (.expr st (.intLit s100 Ty.u8 0xEF)) =
      .ev (.ok (.scalar (.int false 8 0xEF)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xEF _
      (by omega) (ofIntAt_u8 0xEF (by decide))
  have hge : runTask p o (F - 1) (.expr st utfCond3L) =
      .ev (.ok (.scalar (.bool (decide (0xE0 ≤ c)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .ge utfCExpr
      (.intLit s100 Ty.u8 0xE0)
      (utfCVal c) (.scalar (.int false 8 0xE0))
      (.scalar (.bool (decide (0xE0 ≤ c)))) (by omega) hloc hlitL
      (evalBin_ge_int 8 c 0xE0)
    simpa [utfCond3L, utfCExpr, utfCVal] using h
  have hle : runTask p o (F - 1) (.expr st utfCond3R) =
      .ev (.ok (.scalar (.bool (decide (c ≤ 0xEF)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .le utfCExpr
      (.intLit s100 Ty.u8 0xEF)
      (utfCVal c) (.scalar (.int false 8 0xEF))
      (.scalar (.bool (decide (c ≤ 0xEF)))) (by omega) hloc hlitR
      (evalBin_le_int 8 c 0xEF)
    simpa [utfCond3R, utfCExpr, utfCVal] using h
  have hand := runExprAt_binop p o F st .bool .and utfCond3L utfCond3R
    (.scalar (.bool (decide (0xE0 ≤ c))))
    (.scalar (.bool (decide (c ≤ 0xEF))))
    (.scalar (.bool (decide (0xE0 ≤ c) && decide (c ≤ 0xEF))))
    (by omega) hge hle (evalBin_and_bool _ _)
  have hdec : decide (0xE0 ≤ c ∧ c ≤ 0xEF) =
      (decide (0xE0 ≤ c) && decide (c ≤ 0xEF)) :=
    (decide_and_eq _ _).symm
  rw [hdec]
  simpa only [utfCond3] using hand

private theorem runUtfCond4 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩) :
    runTask p o F (.expr st utfCond4) =
      .ev (.ok (.scalar (.bool (decide (0xF0 ≤ c ∧ c ≤ 0xF4)))) st) := by
  have hloc : runTask p o (F - 2) (.expr st utfCExpr) =
      .ev (.ok (utfCVal c) st) :=
    runExprAt_local p o (F - 2) st 4 Ty.u8
      ⟨4, utfCVal c, .const⟩ (by omega) h4
  have hlitL : runTask p o (F - 2) (.expr st (.intLit s100 Ty.u8 0xF0)) =
      .ev (.ok (.scalar (.int false 8 0xF0)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xF0 _
      (by omega) (ofIntAt_u8 0xF0 (by decide))
  have hlitR : runTask p o (F - 2) (.expr st (.intLit s100 Ty.u8 0xF4)) =
      .ev (.ok (.scalar (.int false 8 0xF4)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xF4 _
      (by omega) (ofIntAt_u8 0xF4 (by decide))
  have hge : runTask p o (F - 1) (.expr st utfCond4L) =
      .ev (.ok (.scalar (.bool (decide (0xF0 ≤ c)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .ge utfCExpr
      (.intLit s100 Ty.u8 0xF0)
      (utfCVal c) (.scalar (.int false 8 0xF0))
      (.scalar (.bool (decide (0xF0 ≤ c)))) (by omega) hloc hlitL
      (evalBin_ge_int 8 c 0xF0)
    simpa [utfCond4L, utfCExpr, utfCVal] using h
  have hle : runTask p o (F - 1) (.expr st utfCond4R) =
      .ev (.ok (.scalar (.bool (decide (c ≤ 0xF4)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .le utfCExpr
      (.intLit s100 Ty.u8 0xF4)
      (utfCVal c) (.scalar (.int false 8 0xF4))
      (.scalar (.bool (decide (c ≤ 0xF4)))) (by omega) hloc hlitR
      (evalBin_le_int 8 c 0xF4)
    simpa [utfCond4R, utfCExpr, utfCVal] using h
  have hand := runExprAt_binop p o F st .bool .and utfCond4L utfCond4R
    (.scalar (.bool (decide (0xF0 ≤ c))))
    (.scalar (.bool (decide (c ≤ 0xF4))))
    (.scalar (.bool (decide (0xF0 ≤ c) && decide (c ≤ 0xF4))))
    (by omega) hge hle (evalBin_and_bool _ _)
  have hdec : decide (0xF0 ≤ c ∧ c ≤ 0xF4) =
      (decide (0xF0 ≤ c) && decide (c ≤ 0xF4)) :=
    (decide_and_eq _ _).symm
  rw [hdec]
  simpa only [utfCond4] using hand

private theorem runUtfCondWhile (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (pbytes : Nat → UInt8) (n i cont : Nat)
    (hF : 7 ≤ F)
    (hheap : st.heap = utf8TailStartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, utf8TailPVal, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 cont), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    runTask p o F (.expr st utfCondWhile) =
      .ev (.ok (.scalar (.bool
        (decide (0 < i ∧
          ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3)))) st) := by
  have hidx : runTask p o (F - 4) (.expr st utfIdxI) =
      .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) :=
    runUtfIdxExpr p o (F - 4) st pbytes n i (by omega) hheap h0 h2 hi64 hin
  have hlitC0 : runTask p o (F - 4)
      (.expr st (.intLit s100 Ty.u8 0xC0)) =
      .ev (.ok (.scalar (.int false 8 0xC0)) st) :=
    runExprAt_intLit p o (F - 4) st Ty.u8 0xC0 _
      (by omega) (ofIntAt_u8 0xC0 (by decide))
  have hbit : runTask p o (F - 3) (.expr st utfBitAndC0) =
      .ev (.ok (.scalar (.int false 8
        ((pbytes i).toNat &&& 0xC0))) st) := by
    have h := runExprAt_binop p o (F - 3) st Ty.u8 .bitAnd utfIdxI
      (.intLit s100 Ty.u8 0xC0)
      (.scalar (.int false 8 (pbytes i).toNat))
      (.scalar (.int false 8 0xC0))
      (.scalar (.int false 8 ((pbytes i).toNat &&& 0xC0)))
      (by omega) hidx hlitC0
      (evalBin_bitAnd_int 8 (pbytes i).toNat 0xC0)
    simpa [utfBitAndC0] using h
  have hlit80 : runTask p o (F - 3)
      (.expr st (.intLit s100 Ty.u8 0x80)) =
      .ev (.ok (.scalar (.int false 8 0x80)) st) :=
    runExprAt_intLit p o (F - 3) st Ty.u8 0x80 _
      (by omega) (ofIntAt_u8 0x80 (by decide))
  have heq : runTask p o (F - 2) (.expr st utfEq80) =
      .ev (.ok (.scalar (.bool
        (decide (((pbytes i).toNat &&& 0xC0) = 0x80)))) st) := by
    have h := runExprAt_binop p o (F - 2) st .bool .eq utfBitAndC0
      (.intLit s100 Ty.u8 0x80)
      (.scalar (.int false 8 ((pbytes i).toNat &&& 0xC0)))
      (.scalar (.int false 8 0x80))
      (.scalar (.bool (decide (((pbytes i).toNat &&& 0xC0) = 0x80))))
      (by omega) hbit hlit80
      (evalBin_eq_int 8 ((pbytes i).toNat &&& 0xC0) 0x80)
    simpa [utfEq80] using h
  have hgt : runTask p o (F - 2) (.expr st utfGtI) =
      .ev (.ok (.scalar (.bool (decide (0 < i)))) st) := by
    have hlocI : runTask p o (F - 3) (.expr st utfIExpr) =
        .ev (.ok (.scalar (.int false 64 i)) st) :=
      runExprAt_local p o (F - 3) st 2 Ty.u64
        ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
    have hlit0 : runTask p o (F - 3)
        (.expr st (.intLit s100 Ty.u64 0)) =
        .ev (.ok (.scalar (.int false 64 0)) st) :=
      runExprAt_intLit p o (F - 3) st Ty.u64 0 _
        (by omega) (ofIntAt_u64 0 (by decide))
    have h := runExprAt_binop p o (F - 2) st .bool .gt utfIExpr
      (.intLit s100 Ty.u64 0)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 0))
      (.scalar (.bool (decide (0 < i)))) (by omega) hlocI hlit0
      (evalBin_gt_int 64 i 0)
    simpa [utfGtI, utfIExpr] using h
  have hleft : runTask p o (F - 1) (.expr st utfCondWhileL) =
      .ev (.ok (.scalar (.bool
        (decide (0 < i) &&
          decide (((pbytes i).toNat &&& 0xC0) = 0x80)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .and utfGtI utfEq80
      (.scalar (.bool (decide (0 < i))))
      (.scalar (.bool (decide (((pbytes i).toNat &&& 0xC0) = 0x80))))
      (.scalar (.bool (decide (0 < i) &&
        decide (((pbytes i).toNat &&& 0xC0) = 0x80))))
      (by omega) hgt heq (evalBin_and_bool _ _)
    simpa [utfCondWhileL] using h
  have hltCont : runTask p o (F - 1) (.expr st utfLtCont3) =
      .ev (.ok (.scalar (.bool (decide (cont < 3)))) st) := by
    have hlocC : runTask p o (F - 2) (.expr st utfContExpr) =
        .ev (.ok (.scalar (.int false 64 cont)) st) :=
      runExprAt_local p o (F - 2) st 3 Ty.u64
        ⟨3, .scalar (.int false 64 cont), .var⟩ (by omega) h3
    have hlit3 : runTask p o (F - 2)
        (.expr st (.intLit s100 Ty.u64 3)) =
        .ev (.ok (.scalar (.int false 64 3)) st) :=
      runExprAt_intLit p o (F - 2) st Ty.u64 3 _
        (by omega) (ofIntAt_u64 3 (by decide))
    have h := runExprAt_binop p o (F - 1) st .bool .lt utfContExpr
      (.intLit s100 Ty.u64 3)
      (.scalar (.int false 64 cont)) (.scalar (.int false 64 3))
      (.scalar (.bool (decide (cont < 3)))) (by omega) hlocC hlit3
      (evalBin_lt_int 64 cont 3)
    simpa [utfLtCont3, utfContExpr] using h
  have hand := runExprAt_binop p o F st .bool .and utfCondWhileL
    utfLtCont3
    (.scalar (.bool (decide (0 < i) &&
      decide (((pbytes i).toNat &&& 0xC0) = 0x80))))
    (.scalar (.bool (decide (cont < 3))))
    (.scalar (.bool ((decide (0 < i) &&
      decide (((pbytes i).toNat &&& 0xC0) = 0x80)) &&
      decide (cont < 3)))) (by omega) hleft hltCont
    (evalBin_and_bool _ _)
  have hdec : ((decide (0 < i) &&
      decide (((pbytes i).toNat &&& 0xC0) = 0x80)) &&
      decide (cont < 3)) =
      decide (0 < i ∧
        ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3) := by
    rw [decide_and3_eq]
  simpa [utfCondWhile, hdec] using hand

/-! ### Statement run wrappers -/

private theorem runUtf_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem runUtf_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runUtf_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem runUtf_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem runUtf_stmt_assign (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

private theorem runUtf_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runUtf_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runUtf_stmt_ret (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) = .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

private theorem runUtf_stmt_while (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr)
    (cont : Option Expr) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.while s cond cont body)) =
      runTask p o fuel (.loop st cond cont body) := by
  rw [runTask.eq_def]

private theorem runUtf_loop_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st)) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.normal st) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond]

private theorem runUtf_loop_normal (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.normal st')) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      runTask p o fuel (.loop st' cond none body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

private theorem runUtfSkip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 1 ≤ fuel) :
    runTask p o fuel (.stmt st utfSkip) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  exact runUtf_stmt_skip p o F st s100

private theorem runUtfRetTrue (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st utfRetTrue) =
      .ex (.returned (.scalar (.bool true)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 1 ≤ F := by omega
  have hexpr : runTask p o F (.expr st (.boolLit s100 true)) =
      .ev (.ok (.scalar (.bool true)) st) :=
    runExprAt_boolLit p o F st true hF
  have hret := runUtf_stmt_ret p o F st s100 (.boolLit s100 true)
    (.scalar (.bool true)) st hexpr
  simpa [utfRetTrue] using hret

private theorem runUtfRetFalse (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st utfRetFalse) =
      .ex (.returned (.scalar (.bool false)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 1 ≤ F := by omega
  have hexpr : runTask p o F (.expr st (.boolLit s100 false)) =
      .ev (.ok (.scalar (.bool false)) st) :=
    runExprAt_boolLit p o F st false hF
  have hret := runUtf_stmt_ret p o F st s100 (.boolLit s100 false)
    (.scalar (.bool false)) st hexpr
  simpa [utfRetFalse] using hret

/-! ### While loop -/

private theorem runUtfWhileBody (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont : Nat)
    (hn : n < 2 ^ 64) (hi : i < n) (hi0 : 0 < i) (hcont3 : cont < 3)
    (hF : 10 ≤ F) :
    runTask p o F
      (.stmt (utfState pbytes n (utfLoopEnv n i cont)) utfWhileBody) =
      .ex (.normal
        (utfState pbytes n (utfLoopEnv n (i - 1) (cont + 1)))) := by
  let st0 : State := utfState pbytes n (utfLoopEnv n i cont)
  let st1 : State := utfState pbytes n (utfLoopEnv n (i - 1) cont)
  let st2 : State := utfState pbytes n (utfLoopEnv n (i - 1) (cont + 1))
  have hi64 : i < 2 ^ 64 := by omega
  have hle1 : 1 ≤ i := by omega
  have hsafe : cont + 1 < 2 ^ 64 := by omega
  have h4max : i - 1 < 2 ^ 64 := by omega
  have h2look : Env.lookup st0.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st0, utfState] using utfLoopEnv_lookup2 n i cont
  have hdec := runUtfDecI p o (F - 2) st0 i (by omega) h2look hi64 hle1
  have hassign2 : Env.assign? st0.env 2 (.scalar (.int false 64 (i - 1))) =
      .ok (utfLoopEnv n (i - 1) cont) := by
    simpa [st0, utfState] using utfLoopEnv_assign2 n i cont (i - 1)
  have hass2 := runUtf_stmt_assign p o (F - 2) st0 s100 2 utfDecI
    (.scalar (.int false 64 (i - 1))) st0
    (utfLoopEnv n (i - 1) cont) hdec hassign2
  rw [show F - 2 + 1 = F - 1 by omega] at hass2
  have hass2' : runTask p o (F - 1)
      (.stmt st0 (.assign s100 2 utfDecI)) = .ex (.normal st1) := by
    have heq : ({ st0 with env := utfLoopEnv n (i - 1) cont } : State) = st1 := rfl
    rw [heq] at hass2
    exact hass2
  have h3look : Env.lookup st1.env 3 =
      some ⟨3, .scalar (.int false 64 cont), .var⟩ := by
    simpa [st1, utfState] using utfLoopEnv_lookup3 n (i - 1) cont
  have hinc := runUtfIncCont p o (F - 3) st1 cont (by omega) h3look hsafe
  have hassign3 :
      Env.assign? st1.env 3 (.scalar (.int false 64 (cont + 1))) =
      .ok (utfLoopEnv n (i - 1) (cont + 1)) := by
    simpa [st1, utfState] using utfLoopEnv_assign3 n (i - 1) cont (cont + 1)
  have hass3 := runUtf_stmt_assign p o (F - 3) st1 s100 3 utfIncCont
    (.scalar (.int false 64 (cont + 1))) st1
    (utfLoopEnv n (i - 1) (cont + 1)) hinc hassign3
  rw [show F - 3 + 1 = F - 2 by omega] at hass3
  have hass3' : runTask p o (F - 2)
      (.stmt st1 (.assign s100 3 utfIncCont)) = .ex (.normal st2) := by
    have heq : ({ st1 with env := utfLoopEnv n (i - 1) (cont + 1) } : State) =
        st2 := rfl
    rw [heq] at hass3
    exact hass3
  have hskip := runUtfSkip p o (F - 2) st2 (by omega)
  have hinner := runUtf_stmt_seq p o (F - 2) st1 s100
    (.assign s100 3 utfIncCont) utfSkip st2 (.ex (.normal st2))
    hass3' hskip
  rw [show F - 2 + 1 = F - 1 by omega] at hinner
  have houter := runUtf_stmt_seq p o (F - 1) st0 s100
    (.assign s100 2 utfDecI)
    (.seq s100 (.assign s100 3 utfIncCont) utfSkip)
    st1 (.ex (.normal st2)) hass2' hinner
  rw [show F - 1 + 1 = F by omega] at houter
  simpa [utfWhileBody, st0, st2] using houter

private theorem utfLoopAux_lt (pbytes : Nat → UInt8) :
    ∀ (k i cont n : Nat), i < n →
      (utf8TailLoopAux pbytes k i cont).1 < n
  | 0, i, cont, n, hi => hi
  | k + 1, i, cont, n, hi => by
      unfold utf8TailLoopAux
      split
      · rename_i h
        have hi0 := h.1
        exact utfLoopAux_lt pbytes k (i - 1) (cont + 1) n (by omega)
      · exact hi

private theorem runUtfLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hn : n < 2 ^ 64) :
    ∀ (k cont i : Nat), k = 3 - cont → cont ≤ 3 → i < n →
      ∀ (fuel : Nat), 105 + k ≤ fuel →
      runTask p o fuel
        (.loop (utfState pbytes n (utfLoopEnv n i cont))
          utfCondWhile none utfWhileBody) =
        .ex (.normal (utfState pbytes n
          (utfLoopEnv n
            (utf8TailLoopAux pbytes k i cont).1
            (utf8TailLoopAux pbytes k i cont).2))) := by
  intro k
  induction k with
  | zero =>
      intro cont i hk hcont hi fuel hfuel
      have hc3 : cont = 3 := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      let st : State := utfState pbytes n (utfLoopEnv n i cont)
      have hi64 : i < 2 ^ 64 := by omega
      have h2look : Env.lookup st.env 2 =
          some ⟨2, .scalar (.int false 64 i), .var⟩ := by
        simpa [st, utfState] using utfLoopEnv_lookup2 n i cont
      have h3look : Env.lookup st.env 3 =
          some ⟨3, .scalar (.int false 64 cont), .var⟩ := by
        simpa [st, utfState] using utfLoopEnv_lookup3 n i cont
      have h0look : Env.lookup st.env 0 =
          some ⟨0, utf8TailPVal, .const⟩ := by
        simpa [st, utfState] using utfLoopEnv_lookup0 n i cont
      have hcondRaw := runUtfCondWhile p o F st pbytes n i cont
        (by omega) (by rfl) h0look h2look h3look hi64 hi
      have hnot : ¬ (0 < i ∧
          ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3) := by
        intro hp
        have hlt := hp.2.2
        omega
      have hcondFalse : runTask p o F (.expr st utfCondWhile) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [decide_eq_false hnot] using hcondRaw
      have hloop := runUtf_loop_false p o F st utfCondWhile utfWhileBody
        hcondFalse
      have hmodel : utf8TailLoopAux pbytes 0 i cont = (i, cont) := rfl
      rw [hmodel]
      simpa [st] using hloop
  | succ j ih =>
      intro cont i hk hcont hi fuel hfuel
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hFbig : 105 + j ≤ F := by omega
      have hF10 : 10 ≤ F := by omega
      let st : State := utfState pbytes n (utfLoopEnv n i cont)
      have hi64 : i < 2 ^ 64 := by omega
      have h2look : Env.lookup st.env 2 =
          some ⟨2, .scalar (.int false 64 i), .var⟩ := by
        simpa [st, utfState] using utfLoopEnv_lookup2 n i cont
      have h3look : Env.lookup st.env 3 =
          some ⟨3, .scalar (.int false 64 cont), .var⟩ := by
        simpa [st, utfState] using utfLoopEnv_lookup3 n i cont
      have h0look : Env.lookup st.env 0 =
          some ⟨0, utf8TailPVal, .const⟩ := by
        simpa [st, utfState] using utfLoopEnv_lookup0 n i cont
      have hcondRaw := runUtfCondWhile p o F st pbytes n i cont
        (by omega) (by rfl) h0look h2look h3look hi64 hi
      by_cases hguard : i > 0 ∧
          ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3
      · have hprop : 0 < i ∧
            ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3 :=
          ⟨by omega, hguard.2.1, hguard.2.2⟩
        have hcondTrue : runTask p o F (.expr st utfCondWhile) =
            .ev (.ok (.scalar (.bool true)) st) := by
          simpa [decide_eq_true hprop] using hcondRaw
        have hi0 : 0 < i := by omega
        have hcont3 : cont < 3 := hguard.2.2
        have hbody := runUtfWhileBody p o F pbytes n i cont hn hi hi0 hcont3
          hF10
        have hbody' : runTask p o F (.stmt st utfWhileBody) =
            .ex (.normal
              (utfState pbytes n (utfLoopEnv n (i - 1) (cont + 1)))) := by
          simpa [st] using hbody
        have hstep := runUtf_loop_normal p o F st utfCondWhile utfWhileBody
          (utfState pbytes n (utfLoopEnv n (i - 1) (cont + 1)))
          hcondTrue hbody'
        have hk' : j = 3 - (cont + 1) := by omega
        have hcont' : cont + 1 ≤ 3 := by omega
        have hi' : i - 1 < n := by omega
        have hrec := ih (cont + 1) (i - 1) hk' hcont' hi' F hFbig
        have hmodel : utf8TailLoopAux pbytes (j + 1) i cont =
            utf8TailLoopAux pbytes j (i - 1) (cont + 1) := by
          simp only [utf8TailLoopAux, if_pos hguard]
        rw [hstep]
        rw [hmodel]
        exact hrec
      · have hnot : ¬ (0 < i ∧
            ((pbytes i).toNat &&& 0xC0) = 0x80 ∧ cont < 3) := by
          intro hp
          have hi0gt : i > 0 := by omega
          exact hguard ⟨hi0gt, hp.2.1, hp.2.2⟩
        have hcondFalse : runTask p o F (.expr st utfCondWhile) =
            .ev (.ok (.scalar (.bool false)) st) := by
          simpa [decide_eq_false hnot] using hcondRaw
        have hloop := runUtf_loop_false p o F st utfCondWhile utfWhileBody
          hcondFalse
        have hmodel : utf8TailLoopAux pbytes (j + 1) i cont = (i, cont) := by
          simp only [utf8TailLoopAux, if_neg hguard]
        rw [hmodel]
        simpa [st] using hloop

private theorem runUtfCond1_true (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 2 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : c < 0x80) :
    runTask p o F (.expr st utfCond1) =
      .ev (.ok (.scalar (.bool true)) st) := by
  have hraw := runUtfCond1 p o F st c hF h4
  simpa [decide_eq_true h] using hraw

private theorem runUtfCond1_false (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 2 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : ¬ c < 0x80) :
    runTask p o F (.expr st utfCond1) =
      .ev (.ok (.scalar (.bool false)) st) := by
  have hraw := runUtfCond1 p o F st c hF h4
  simpa [decide_eq_false h] using hraw

private theorem runUtfCond2_true (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : 0xC2 ≤ c ∧ c ≤ 0xDF) :
    runTask p o F (.expr st utfCond2) =
      .ev (.ok (.scalar (.bool true)) st) := by
  have hraw := runUtfCond2 p o F st c hF h4
  simpa [decide_eq_true h] using hraw

private theorem runUtfCond2_false (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF)) :
    runTask p o F (.expr st utfCond2) =
      .ev (.ok (.scalar (.bool false)) st) := by
  have hraw := runUtfCond2 p o F st c hF h4
  simpa [decide_eq_false h] using hraw

private theorem runUtfCond3_true (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : 0xE0 ≤ c ∧ c ≤ 0xEF) :
    runTask p o F (.expr st utfCond3) =
      .ev (.ok (.scalar (.bool true)) st) := by
  have hraw := runUtfCond3 p o F st c hF h4
  simpa [decide_eq_true h] using hraw

private theorem runUtfCond3_false (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : ¬ (0xE0 ≤ c ∧ c ≤ 0xEF)) :
    runTask p o F (.expr st utfCond3) =
      .ev (.ok (.scalar (.bool false)) st) := by
  have hraw := runUtfCond3 p o F st c hF h4
  simpa [decide_eq_false h] using hraw

private theorem runUtfCond4_true (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : 0xF0 ≤ c ∧ c ≤ 0xF4) :
    runTask p o F (.expr st utfCond4) =
      .ev (.ok (.scalar (.bool true)) st) := by
  have hraw := runUtfCond4 p o F st c hF h4
  simpa [decide_eq_true h] using hraw

private theorem runUtfCond4_false (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat) (hF : 3 ≤ F)
    (h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩)
    (h : ¬ (0xF0 ≤ c ∧ c ≤ 0xF4)) :
    runTask p o F (.expr st utfCond4) =
      .ev (.ok (.scalar (.bool false)) st) := by
  have hraw := runUtfCond4 p o F st c hF h4
  simpa [decide_eq_false h] using hraw

private theorem runUtfAssignNeed (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c m j : Nat)
    (hF : 2 ≤ F) (hj : j < 2 ^ 64) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c m))
        (.assign s100 5 (.intLit s100 Ty.u64 j))) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c j))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c m)
  have hrhs : runTask p o (F - 1) (.expr st (.intLit s100 Ty.u64 j)) =
      .ev (.ok (utfNeedVal j) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 j _
      (by omega) (ofIntAt_u64 j hj)
  have hassign : Env.assign? st.env 5 (utfNeedVal j) =
      .ok (utfEnv5 n i cont c j) := by
    simpa [st, utfState, utfNeedVal] using utfEnv5_assign5 n i cont c m j
  have h := runUtf_stmt_assign p o (F - 1) st s100 5
    (.intLit s100 Ty.u64 j) (utfNeedVal j) st (utfEnv5 n i cont c j)
    hrhs hassign
  rw [show F - 1 + 1 = F by omega] at h
  simpa [st, utfState] using h

private theorem runUtfNeedTree_need1 (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c m : Nat)
    (hF : 20 ≤ F) (h1 : c < 0x80) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c m)) utfNeedTree) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 1))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c m)
  have h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩ := by
    simpa [st, utfState] using utfEnv5_lookup4 n i cont c m
  have hcond := runUtfCond1_true p o (F - 1) st c (by omega) h4 h1
  have hbr : runTask p o (F - 1) (.stmt st utfNeed1) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 1))) := by
    have h := runUtfAssignNeed p o (F - 1) pbytes n i cont c m 1
      (by omega) (by decide)
    simpa [utfNeed1] using h
  have hite := runUtf_stmt_ite_true p o (F - 1) st s100 utfCond1
    utfNeed1 utfNeedTree2
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 1)))) hcond hbr
  rw [show F - 1 + 1 = F by omega] at hite
  simpa [utfNeedTree, utfNeed1, utfNeedTree2, st] using hite

private theorem runUtfNeedTree_need2 (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c m : Nat)
    (hF : 20 ≤ F) (h1 : ¬ c < 0x80)
    (h2 : 0xC2 ≤ c ∧ c ≤ 0xDF) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c m)) utfNeedTree) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 2))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c m)
  have h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩ := by
    simpa [st, utfState] using utfEnv5_lookup4 n i cont c m
  have hcond1 := runUtfCond1_false p o (F - 1) st c (by omega) h4 h1
  have hcond2 := runUtfCond2_true p o (F - 2) st c (by omega) h4 h2
  have hbr2 : runTask p o (F - 2) (.stmt st utfNeed2) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 2))) := by
    have h := runUtfAssignNeed p o (F - 2) pbytes n i cont c m 2
      (by omega) (by decide)
    simpa [utfNeed2] using h
  have hite2 := runUtf_stmt_ite_true p o (F - 2) st s100 utfCond2
    utfNeed2 utfNeedTree3
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 2)))) hcond2 hbr2
  rw [show F - 2 + 1 = F - 1 by omega] at hite2
  have hite := runUtf_stmt_ite_false p o (F - 1) st s100 utfCond1
    utfNeed1 utfNeedTree2
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 2)))) hcond1 hite2
  rw [show F - 1 + 1 = F by omega] at hite
  simpa [utfNeedTree, utfNeedTree2, st] using hite

private theorem runUtfNeedTree_need3 (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c m : Nat)
    (hF : 20 ≤ F) (h1 : ¬ c < 0x80)
    (h2 : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF))
    (h3 : 0xE0 ≤ c ∧ c ≤ 0xEF) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c m)) utfNeedTree) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 3))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c m)
  have h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩ := by
    simpa [st, utfState] using utfEnv5_lookup4 n i cont c m
  have hcond1 := runUtfCond1_false p o (F - 1) st c (by omega) h4 h1
  have hcond2 := runUtfCond2_false p o (F - 2) st c (by omega) h4 h2
  have hcond3 := runUtfCond3_true p o (F - 3) st c (by omega) h4 h3
  have hbr3 : runTask p o (F - 3) (.stmt st utfNeed3) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 3))) := by
    have h := runUtfAssignNeed p o (F - 3) pbytes n i cont c m 3
      (by omega) (by decide)
    simpa [utfNeed3] using h
  have hite3 := runUtf_stmt_ite_true p o (F - 3) st s100 utfCond3
    utfNeed3 utfNeedTree4
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 3)))) hcond3 hbr3
  rw [show F - 3 + 1 = F - 2 by omega] at hite3
  have hite2 := runUtf_stmt_ite_false p o (F - 2) st s100 utfCond2
    utfNeed2 utfNeedTree3
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 3)))) hcond2 hite3
  rw [show F - 2 + 1 = F - 1 by omega] at hite2
  have hite := runUtf_stmt_ite_false p o (F - 1) st s100 utfCond1
    utfNeed1 utfNeedTree2
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 3)))) hcond1 hite2
  rw [show F - 1 + 1 = F by omega] at hite
  simpa [utfNeedTree, utfNeedTree2, utfNeedTree3, st] using hite

private theorem runUtfNeedTree_need4 (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c m : Nat)
    (hF : 20 ≤ F) (h1 : ¬ c < 0x80)
    (h2 : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF))
    (h3 : ¬ (0xE0 ≤ c ∧ c ≤ 0xEF))
    (h4p : 0xF0 ≤ c ∧ c ≤ 0xF4) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c m)) utfNeedTree) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 4))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c m)
  have h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩ := by
    simpa [st, utfState] using utfEnv5_lookup4 n i cont c m
  have hcond1 := runUtfCond1_false p o (F - 1) st c (by omega) h4 h1
  have hcond2 := runUtfCond2_false p o (F - 2) st c (by omega) h4 h2
  have hcond3 := runUtfCond3_false p o (F - 3) st c (by omega) h4 h3
  have hcond4 := runUtfCond4_true p o (F - 4) st c (by omega) h4 h4p
  have hbr4 : runTask p o (F - 4) (.stmt st utfNeed4) =
      .ex (.normal (utfState pbytes n (utfEnv5 n i cont c 4))) := by
    have h := runUtfAssignNeed p o (F - 4) pbytes n i cont c m 4
      (by omega) (by decide)
    simpa [utfNeed4] using h
  have hite4 := runUtf_stmt_ite_true p o (F - 4) st s100 utfCond4
    utfNeed4 utfRetFalse
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 4)))) hcond4 hbr4
  rw [show F - 4 + 1 = F - 3 by omega] at hite4
  have hite3 := runUtf_stmt_ite_false p o (F - 3) st s100 utfCond3
    utfNeed3 utfNeedTree4
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 4)))) hcond3 hite4
  rw [show F - 3 + 1 = F - 2 by omega] at hite3
  have hite2 := runUtf_stmt_ite_false p o (F - 2) st s100 utfCond2
    utfNeed2 utfNeedTree3
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 4)))) hcond2 hite3
  rw [show F - 2 + 1 = F - 1 by omega] at hite2
  have hite := runUtf_stmt_ite_false p o (F - 1) st s100 utfCond1
    utfNeed1 utfNeedTree2
    (.ex (.normal (utfState pbytes n (utfEnv5 n i cont c 4)))) hcond1 hite2
  rw [show F - 1 + 1 = F by omega] at hite
  simpa [utfNeedTree, utfNeedTree2, utfNeedTree3, utfNeedTree4, st] using hite

private theorem runUtfNeedTree_none (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c m : Nat)
    (hF : 20 ≤ F) (h1 : ¬ c < 0x80)
    (h2 : ¬ (0xC2 ≤ c ∧ c ≤ 0xDF))
    (h3 : ¬ (0xE0 ≤ c ∧ c ≤ 0xEF))
    (h4p : ¬ (0xF0 ≤ c ∧ c ≤ 0xF4)) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c m)) utfNeedTree) =
      .ex (.returned (.scalar (.bool false))
        (utfState pbytes n (utfEnv5 n i cont c m))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c m)
  have h4 : Env.lookup st.env 4 = some ⟨4, utfCVal c, .const⟩ := by
    simpa [st, utfState] using utfEnv5_lookup4 n i cont c m
  have hcond1 := runUtfCond1_false p o (F - 1) st c (by omega) h4 h1
  have hcond2 := runUtfCond2_false p o (F - 2) st c (by omega) h4 h2
  have hcond3 := runUtfCond3_false p o (F - 3) st c (by omega) h4 h3
  have hcond4 := runUtfCond4_false p o (F - 4) st c (by omega) h4 h4p
  have hret := runUtfRetFalse p o (F - 4) st (by omega)
  have hite4 := runUtf_stmt_ite_false p o (F - 4) st s100 utfCond4
    utfNeed4 utfRetFalse
    (.ex (.returned (.scalar (.bool false)) st)) hcond4 hret
  rw [show F - 4 + 1 = F - 3 by omega] at hite4
  have hite3 := runUtf_stmt_ite_false p o (F - 3) st s100 utfCond3
    utfNeed3 utfNeedTree4
    (.ex (.returned (.scalar (.bool false)) st)) hcond3 hite4
  rw [show F - 3 + 1 = F - 2 by omega] at hite3
  have hite2 := runUtf_stmt_ite_false p o (F - 2) st s100 utfCond2
    utfNeed2 utfNeedTree3
    (.ex (.returned (.scalar (.bool false)) st)) hcond2 hite3
  rw [show F - 2 + 1 = F - 1 by omega] at hite2
  have hite := runUtf_stmt_ite_false p o (F - 1) st s100 utfCond1
    utfNeed1 utfNeedTree2
    (.ex (.returned (.scalar (.bool false)) st)) hcond1 hite2
  rw [show F - 1 + 1 = F by omega] at hite
  simpa [utfNeedTree, utfNeedTree2, utfNeedTree3, utfNeedTree4, st] using hite

private def utfNeedNat (c : Nat) : Option Nat :=
  if c < 0x80 then some 1
  else if 0xC2 ≤ c ∧ c ≤ 0xDF then some 2
  else if 0xE0 ≤ c ∧ c ≤ 0xEF then some 3
  else if 0xF0 ≤ c ∧ c ≤ 0xF4 then some 4
  else none

private theorem utf8TailNeed_toNat (b : UInt8) :
    utf8TailNeed b = utfNeedNat b.toNat := by
  unfold utf8TailNeed utfNeedNat
  rfl

private theorem runUtfRetEqExpr (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (n i need : Nat) (hF : 3 ≤ F)
    (h1 : Env.lookup st.env 1 = some ⟨1, utf8TailNVal n, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 64 need), .var⟩)
    (hn : n < 2 ^ 64) (hle : i ≤ n) :
    runTask p o F (.expr st utfRetEqExpr) =
      .ev (.ok (.scalar (.bool (decide (n - i = need)))) st) := by
  have hlocN : runTask p o (F - 2) (.expr st utfNExpr) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    runExprAt_local p o (F - 2) st 1 Ty.u64
      ⟨1, utf8TailNVal n, .const⟩ (by omega) h1
  have hlocI : runTask p o (F - 2) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 2) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hsub : runTask p o (F - 1) (.expr st utfSubNI) =
      .ev (.ok (.scalar (.int false 64 (n - i))) st) := by
    have h := runExprAt_binop p o (F - 1) st Ty.u64 .sub utfNExpr
      utfIExpr
      (.scalar (.int false 64 n)) (.scalar (.int false 64 i))
      (.scalar (.int false 64 (n - i))) (by omega) hlocN hlocI
      (evalBin_sub_u64 n i hn hle)
    simpa [utfSubNI, utfNExpr, utfIExpr, utf8TailNVal] using h
  have hneed : runTask p o (F - 1) (.expr st utfNeedExpr) =
      .ev (.ok (.scalar (.int false 64 need)) st) :=
    runExprAt_local p o (F - 1) st 5 Ty.u64
      ⟨5, .scalar (.int false 64 need), .var⟩ (by omega) h5
  have heq := runExprAt_binop p o F st .bool .eq utfSubNI utfNeedExpr
    (.scalar (.int false 64 (n - i))) (.scalar (.int false 64 need))
    (.scalar (.bool (decide (n - i = need)))) (by omega) hsub hneed
    (evalBin_eq_int 64 (n - i) need)
  simpa [utfRetEqExpr, utfSubNI, utfNeedExpr] using heq

private theorem runUtfRetEqStmt (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n i cont c need : Nat)
    (hn : n < 2 ^ 64) (hle : i ≤ n) (hF : 4 ≤ F) :
    runTask p o F
      (.stmt (utfState pbytes n (utfEnv5 n i cont c need)) utfRetEq) =
      .ex (.returned (.scalar (.bool (decide (n - i = need))))
        (utfState pbytes n (utfEnv5 n i cont c need))) := by
  let st : State := utfState pbytes n (utfEnv5 n i cont c need)
  have h1 : Env.lookup st.env 1 = some ⟨1, utf8TailNVal n, .const⟩ := by
    simpa [st, utfState] using utfEnv5_lookup1 n i cont c need
  have h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st, utfState] using utfEnv5_lookup2 n i cont c need
  have h5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 64 need), .var⟩ := by
    simpa [st, utfState, utfNeedVal] using utfEnv5_lookup5 n i cont c need
  have hexpr := runUtfRetEqExpr p o (F - 1) st n i need
    (by omega) h1 h2 h5 hn hle
  have hret := runUtf_stmt_ret p o (F - 1) st s100 utfRetEqExpr
    (.scalar (.bool (decide (n - i = need)))) st hexpr
  rw [show F - 1 + 1 = F by omega] at hret
  simpa [utfRetEq, st] using hret

private theorem runUtfRestNeed (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i cont c : Nat)
    (hn : n < 2 ^ 64) (hi : i < n) (hc : c = (pbytes i).toNat) :
    ∃ v st', st'.defers = [] ∧
      runTask p o 505
        (.stmt (utfState pbytes n (utfEnv4 n i cont c)) utfRestNeed) =
        .ex (.returned v st') ∧
      v = .scalar (.bool
        (match utf8TailNeed (pbytes i) with
         | none => false
         | some need => decide (n - i = need))) := by
  let st4 : State := utfState pbytes n (utfEnv4 n i cont c)
  let st50 : State := utfState pbytes n (utfEnv5 n i cont c 0)
  have hinit : runTask p o 504
      (.expr st4 (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st4) :=
    runExprAt_intLit p o 504 st4 Ty.u64 0 _
      (by omega) (ofIntAt_u64 0 (by decide))
  have hle : i ≤ n := by omega
  have hseqExists : ∃ v st', st'.defers = [] ∧
      runTask p o 504
        (.stmt st50 (.seq s100 utfNeedTree utfRetEq)) =
        .ex (.returned v st') ∧
      v = .scalar (.bool
        (match utf8TailNeed (pbytes i) with
         | none => false
         | some need => decide (n - i = need))) := by
    by_cases h1 : c < 0x80
    · have hnt := runUtfNeedTree_need1 p o 503 pbytes n i cont c 0
        (by omega) h1
      have hret := runUtfRetEqStmt p o 503 pbytes n i cont c 1
        hn hle (by omega)
      have hseq := runUtf_stmt_seq p o 503 st50 s100 utfNeedTree
        utfRetEq (utfState pbytes n (utfEnv5 n i cont c 1))
        (.ex (.returned (.scalar (.bool (decide (n - i = 1))))
          (utfState pbytes n (utfEnv5 n i cont c 1)))) hnt hret
      have hneed : utfNeedNat c = some 1 := by
        unfold utfNeedNat
        rw [if_pos h1]
      have hneed' : utf8TailNeed (pbytes i) = some 1 := by
        rw [utf8TailNeed_toNat, ← hc]
        exact hneed
      refine ⟨.scalar (.bool (decide (n - i = 1))),
        utfState pbytes n (utfEnv5 n i cont c 1),
        by simp [utfState, initialState], hseq, ?_⟩
      simp [hneed']
    · by_cases h2 : 0xC2 ≤ c ∧ c ≤ 0xDF
      · have hnt := runUtfNeedTree_need2 p o 503 pbytes n i cont c 0
          (by omega) h1 h2
        have hret := runUtfRetEqStmt p o 503 pbytes n i cont c 2
          hn hle (by omega)
        have hseq := runUtf_stmt_seq p o 503 st50 s100 utfNeedTree
          utfRetEq (utfState pbytes n (utfEnv5 n i cont c 2))
          (.ex (.returned (.scalar (.bool (decide (n - i = 2))))
            (utfState pbytes n (utfEnv5 n i cont c 2)))) hnt hret
        have hneed : utfNeedNat c = some 2 := by
          unfold utfNeedNat
          rw [if_neg h1, if_pos h2]
        have hneed' : utf8TailNeed (pbytes i) = some 2 := by
          rw [utf8TailNeed_toNat, ← hc]
          exact hneed
        refine ⟨.scalar (.bool (decide (n - i = 2))),
          utfState pbytes n (utfEnv5 n i cont c 2),
          by simp [utfState, initialState], hseq, ?_⟩
        simp [hneed']
      · by_cases h3 : 0xE0 ≤ c ∧ c ≤ 0xEF
        · have hnt := runUtfNeedTree_need3 p o 503 pbytes n i cont c 0
            (by omega) h1 h2 h3
          have hret := runUtfRetEqStmt p o 503 pbytes n i cont c 3
            hn hle (by omega)
          have hseq := runUtf_stmt_seq p o 503 st50 s100 utfNeedTree
            utfRetEq (utfState pbytes n (utfEnv5 n i cont c 3))
            (.ex (.returned (.scalar (.bool (decide (n - i = 3))))
              (utfState pbytes n (utfEnv5 n i cont c 3)))) hnt hret
          have hneed : utfNeedNat c = some 3 := by
            unfold utfNeedNat
            rw [if_neg h1, if_neg h2, if_pos h3]
          have hneed' : utf8TailNeed (pbytes i) = some 3 := by
            rw [utf8TailNeed_toNat, ← hc]
            exact hneed
          refine ⟨.scalar (.bool (decide (n - i = 3))),
            utfState pbytes n (utfEnv5 n i cont c 3),
            by simp [utfState, initialState], hseq, ?_⟩
          simp [hneed']
        · by_cases h4 : 0xF0 ≤ c ∧ c ≤ 0xF4
          · have hnt := runUtfNeedTree_need4 p o 503 pbytes n i cont c 0
              (by omega) h1 h2 h3 h4
            have hret := runUtfRetEqStmt p o 503 pbytes n i cont c 4
              hn hle (by omega)
            have hseq := runUtf_stmt_seq p o 503 st50 s100 utfNeedTree
              utfRetEq (utfState pbytes n (utfEnv5 n i cont c 4))
              (.ex (.returned (.scalar (.bool (decide (n - i = 4))))
                (utfState pbytes n (utfEnv5 n i cont c 4)))) hnt hret
            have hneed : utfNeedNat c = some 4 := by
              unfold utfNeedNat
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            have hneed' : utf8TailNeed (pbytes i) = some 4 := by
              rw [utf8TailNeed_toNat, ← hc]
              exact hneed
            refine ⟨.scalar (.bool (decide (n - i = 4))),
              utfState pbytes n (utfEnv5 n i cont c 4),
              by simp [utfState, initialState], hseq, ?_⟩
            simp [hneed']
          · have hnt := runUtfNeedTree_none p o 503 pbytes n i cont c 0
              (by omega) h1 h2 h3 h4
            have hseq := runUtf_stmt_seq_returned p o 503 st50 s100
              utfNeedTree utfRetEq (.scalar (.bool false)) st50 hnt
            have hneed : utfNeedNat c = none := by
              unfold utfNeedNat
              rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
            have hneed' : utf8TailNeed (pbytes i) = none := by
              rw [utf8TailNeed_toNat, ← hc]
              exact hneed
            refine ⟨.scalar (.bool false), st50,
              by simp [st50, utfState, initialState], hseq, ?_⟩
            simp [hneed']
  obtain ⟨v, st', hdef, hseq, hv⟩ := hseqExists
  have hbody : runTask p o 504
      (.stmt { st4 with env := ⟨5, .scalar (.int false 64 0), .var⟩ :: st4.env }
        (.seq s100 utfNeedTree utfRetEq)) =
      .ex (.returned v st') := by
    have heq : ({ st4 with
        env := ⟨5, .scalar (.int false 64 0), .var⟩ :: st4.env } : State) =
        st50 := rfl
    rw [heq]
    exact hseq
  have hdecl := runUtf_stmt_decl p o 504 st4 s100 .var 5 Ty.u64
    (.intLit s100 Ty.u64 0) (.seq s100 utfNeedTree utfRetEq)
    (.scalar (.int false 64 0)) st4 (.ex (.returned v st')) hinit hbody
  refine ⟨v, st', hdef, ?_, hv⟩
  simpa [utfRestNeed, st4] using hdecl

private theorem runUtfRestC (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i cont : Nat)
    (hn : n < 2 ^ 64) (hi : i < n) :
    ∃ v st', st'.defers = [] ∧
      runTask p o 506
        (.stmt (utfState pbytes n (utfLoopEnv n i cont)) utfRestC) =
        .ex (.returned v st') ∧
      v = .scalar (.bool
        (match utf8TailNeed (pbytes i) with
         | none => false
         | some need => decide (n - i = need))) := by
  let st0 : State := utfState pbytes n (utfLoopEnv n i cont)
  let c : Nat := (pbytes i).toNat
  have hi64 : i < 2 ^ 64 := by omega
  have h0 : Env.lookup st0.env 0 = some ⟨0, utf8TailPVal, .const⟩ := by
    simpa [st0, utfState] using utfLoopEnv_lookup0 n i cont
  have h2 : Env.lookup st0.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st0, utfState] using utfLoopEnv_lookup2 n i cont
  have hidx := runUtfIdxExpr p o 505 st0 pbytes n i (by omega) (by rfl)
    h0 h2 hi64 hi
  have hidx' : runTask p o 505 (.expr st0 utfIdxI) =
      .ev (.ok (utfCVal c) st0) := by
    simpa [utfCVal, c] using hidx
  obtain ⟨v, st', hdef, hrest, hv⟩ :=
    runUtfRestNeed p o pbytes n i cont c hn hi (by rfl)
  have hbody : runTask p o 505
      (.stmt { st0 with env := ⟨4, utfCVal c, .const⟩ :: st0.env }
        utfRestNeed) =
      .ex (.returned v st') := by
    have heq : ({ st0 with
        env := ⟨4, utfCVal c, .const⟩ :: st0.env } : State) =
        utfState pbytes n (utfEnv4 n i cont c) := rfl
    rw [heq]
    exact hrest
  have hdecl := runUtf_stmt_decl p o 505 st0 s100 .const 4 Ty.u8
    utfIdxI utfRestNeed (utfCVal c) st0 (.ex (.returned v st'))
    hidx' hbody
  refine ⟨v, st', hdef, ?_, hv⟩
  simpa [utfRestC, st0] using hdecl

private theorem runUtfBody (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hn : n < 2 ^ 64) :
    ∃ v st', st'.defers = [] ∧
      runTask p o 510 (.stmt (utfEntryState pbytes n) utfBody) =
        .ex (.returned v st') ∧
      v = .scalar (.bool (utf8TailCompleteModel pbytes n)) := by
  let stE : State := utfEntryState pbytes n
  have hlook1 : Env.lookup stE.env 1 =
      some ⟨1, utf8TailNVal n, .const⟩ := by
    simpa [stE, utfEntryState, utfState] using utfParams_lookup1 n
  have hcond0raw := runUtfCond0 p o 508 stE n (by omega) hlook1
  by_cases hz : n = 0
  · have hdec : decide (n = 0) = true := decide_eq_true hz
    have hcondTrue : runTask p o 508 (.expr stE utfCond0) =
        .ev (.ok (.scalar (.bool true)) stE) := by
      simpa [hdec] using hcond0raw
    have hretTrue := runUtfRetTrue p o 508 stE (by omega)
    have hite := runUtf_stmt_ite_true p o 508 stE s100 utfCond0
      utfRetTrue utfSkip
      (.ex (.returned (.scalar (.bool true)) stE)) hcondTrue hretTrue
    have hseq := runUtf_stmt_seq_returned p o 509 stE s100
      utfIte0 utfRestI (.scalar (.bool true)) stE hite
    have hmodel : utf8TailCompleteModel pbytes n = true := by
      unfold utf8TailCompleteModel
      rw [if_pos hz]
    refine ⟨.scalar (.bool true), stE,
      by simp [stE, utfEntryState, utfState, initialState], ?_, ?_⟩
    · simpa [utfBody] using hseq
    · rw [hmodel]
  · have hdec : decide (n = 0) = false := decide_eq_false hz
    have hcondFalse : runTask p o 508 (.expr stE utfCond0) =
        .ev (.ok (.scalar (.bool false)) stE) := by
      simpa [hdec] using hcond0raw
    have hskip := runUtfSkip p o 508 stE (by omega)
    have hite := runUtf_stmt_ite_false p o 508 stE s100 utfCond0
      utfRetTrue utfSkip (.ex (.normal stE)) hcondFalse hskip
    have hn1 : 1 ≤ n := by omega
    have hinitI := runUtfInitI p o 508 stE n (by omega) hlook1 hn hn1
    let st2 : State :=
      { stE with env :=
        ⟨2, .scalar (.int false 64 (n - 1)), .var⟩ :: stE.env }
    let st3 : State := utfState pbytes n (utfLoopEnv n (n - 1) 0)
    have hst3eq : ({ st2 with
        env := ⟨3, .scalar (.int false 64 0), .var⟩ :: st2.env } : State) =
        st3 := by
      rfl
    have hiloop : n - 1 < n := by omega
    have hloop := runUtfLoop p o pbytes n hn 3 0 (n - 1) rfl
      (by decide) hiloop 505 (by omega)
    let i0 : Nat := (utf8TailLoopAux pbytes 3 (n - 1) 0).1
    let cont0 : Nat := (utf8TailLoopAux pbytes 3 (n - 1) 0).2
    have hi0lt : i0 < n := utfLoopAux_lt pbytes 3 (n - 1) 0 n hiloop
    have hwhile : runTask p o 506 (.stmt st3 utfWhileStmt) =
        .ex (.normal (utfState pbytes n (utfLoopEnv n i0 cont0))) := by
      have hw := runUtf_stmt_while p o 505 st3 s100 utfCondWhile
        none utfWhileBody
      have hloop' : runTask p o 505
          (.loop (utfState pbytes n (utfLoopEnv n (n - 1) 0))
            utfCondWhile none utfWhileBody) =
          .ex (.normal (utfState pbytes n (utfLoopEnv n i0 cont0))) := by
        simpa [i0, cont0] using hloop
      have hw' : runTask p o 506 (.stmt st3 utfWhileStmt) =
          runTask p o 505
            (.loop (utfState pbytes n (utfLoopEnv n (n - 1) 0))
              utfCondWhile none utfWhileBody) := by
        simpa [utfWhileStmt, st3] using hw
      exact hw'.trans hloop'
    obtain ⟨v, st', hdef, hrestC, hv⟩ :=
      runUtfRestC p o pbytes n i0 cont0 hn hi0lt
    have hrestWhile : runTask p o 507 (.stmt st3 utfRestWhile) =
        .ex (.returned v st') := by
      have hs := runUtf_stmt_seq p o 506 st3 s100 utfWhileStmt
        utfRestC (utfState pbytes n (utfLoopEnv n i0 cont0))
        (.ex (.returned v st')) hwhile hrestC
      simpa [utfRestWhile] using hs
    have hinit0_3 : runTask p o 507
        (.expr st2 (.intLit s100 Ty.u64 0)) =
        .ev (.ok (.scalar (.int false 64 0)) st2) :=
      runExprAt_intLit p o 507 st2 Ty.u64 0 _
        (by omega) (ofIntAt_u64 0 (by decide))
    have hbody3 : runTask p o 507
        (.stmt { st2 with
          env := ⟨3, .scalar (.int false 64 0), .var⟩ :: st2.env }
          utfRestWhile) = .ex (.returned v st') := by
      rw [hst3eq]
      exact hrestWhile
    have hdecl3 := runUtf_stmt_decl p o 507 st2 s100 .var 3 Ty.u64
      (.intLit s100 Ty.u64 0) utfRestWhile
      (.scalar (.int false 64 0)) st2 (.ex (.returned v st'))
      hinit0_3 hbody3
    have hbody2 : runTask p o 508
        (.stmt { stE with
          env := ⟨2, .scalar (.int false 64 (n - 1)), .var⟩ :: stE.env }
          utfRestCont) = .ex (.returned v st') := by
      have heq : ({ stE with
          env := ⟨2, .scalar (.int false 64 (n - 1)), .var⟩ :: stE.env } :
          State) = st2 := rfl
      rw [heq]
      simpa [utfRestCont] using hdecl3
    have hdecl2 := runUtf_stmt_decl p o 508 stE s100 .var 2 Ty.u64
      utfInitI utfRestCont (.scalar (.int false 64 (n - 1))) stE
      (.ex (.returned v st')) hinitI hbody2
    have hbodySeq := runUtf_stmt_seq p o 509 stE s100 utfIte0
      utfRestI stE (.ex (.returned v st')) hite hdecl2
    have hscan : utf8TailScan pbytes n = i0 := by
      unfold utf8TailScan
      rw [if_neg hz]
    have hmodel : utf8TailCompleteModel pbytes n =
        match utf8TailNeed (pbytes i0) with
        | none => false
        | some need => decide (n - i0 = need) := by
      unfold utf8TailCompleteModel
      rw [if_neg hz]
      dsimp only
      rw [hscan]
    refine ⟨v, st', hdef, ?_, ?_⟩
    · simpa [utfBody, utfIte0] using hbodySeq
    · rw [hv, hmodel]

theorem utf8TailComplete_program_wf :
    utf8TailCompleteProgram.wf = true := by
  decide

theorem utf8TailComplete_program_denotation
    (pbytes : Nat → UInt8) (n : Nat) (hn : n < 2 ^ 64) :
    ∃ v st,
      call utf8TailCompleteProgram ExternOracle.never 512 0
          [utf8TailPVal, utf8TailNVal n]
          (utf8TailStartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (utf8TailCompleteModel pbytes n)) := by
  let p : Program := utf8TailCompleteProgram
  let o : ExternOracle := ExternOracle.never
  let f : Func := utf8TailCompleteFunc
  let stCall : State := utf8TailStartState pbytes n
  obtain ⟨v, st', hdef, hbody, hv⟩ := runUtfBody p o pbytes n hn
  let stBlockStart : State :=
    { stCall with
      env := Env.ofParams f.params [utf8TailPVal, utf8TailNVal n],
      defers := [] }
  have hfunc : utf8TailCompleteProgram.func? 0 = some f := by
    simp [utf8TailCompleteProgram, f, utf8TailCompleteFunc, Program.func?]
  have hparams : Env.ofParams f.params [utf8TailPVal, utf8TailNVal n] =
      utfParams n := by
    simp [f, utf8TailCompleteFunc, utfParams, Env.ofParams,
      utf8TailPVal, utf8TailNVal]
  have hstBlockStart : stBlockStart = utfEntryState pbytes n := by
    simp [stBlockStart, stCall, utfEntryState, utfState,
      utf8TailStartState, hparams, initialState]
  have hbodyStmt : runTask p o 510 (.stmt stBlockStart f.body) =
      .ex (.returned v st') := by
    have hf : f.body = utfBody := utfBody_eq
    rw [hstBlockStart, hf]
    exact hbody
  have hbodyBlock : runTask p o 511
      (.stmt stBlockStart (.block f.span f.body)) =
      .ex (.returned v { st' with defers := stBlockStart.defers }) := by
    have h := runTask_stmt_block_returned p o 509 stBlockStart f.span f.body
      v st'
      (by
        have heq : ({ stBlockStart with defers := [] } : State) =
            stBlockStart := rfl
        rw [heq]
        exact hbodyStmt)
      hdef
    exact h
  have hlen : ([utf8TailPVal, utf8TailNVal n] : List Val).length =
      f.params.length := by
    simp [f, utf8TailCompleteFunc]
  have hty : v.hasTy f.ret = true := by
    rw [hv]
    simp [f, utf8TailCompleteFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned p o 511 0
    [utf8TailPVal, utf8TailNVal n] stCall f v
    { st' with defers := stBlockStart.defers } hfunc hlen hbodyBlock hty
  let finalSt : State :=
    { st' with env := stCall.env, defers := stCall.defers }
  have hcall' : runTask utf8TailCompleteProgram ExternOracle.never 512
      (.call 0 [utf8TailPVal, utf8TailNVal n]
        (utf8TailStartState pbytes n)) = .run (.ok v finalSt) := by
    have h := hcall
    have hstate : ({ { st' with defers := stBlockStart.defers } with
        env := stCall.env, defers := stCall.defers } : State) = finalSt := rfl
    rw [hstate] at h
    simpa [p, o, stCall] using h
  refine ⟨v, finalSt, ?_, hv⟩
  simp only [call]
  rw [hcall']
  rfl

theorem witness_utf8TailComplete_empty :
    utf8TailCompleteModel (fun _ => 0xFF) 0 = true := by
  decide

theorem witness_utf8TailComplete_ascii :
    utf8TailCompleteModel (fun _ => 0x61) 1 = true := by
  decide

theorem witness_utf8TailComplete_three_byte :
    utf8TailCompleteModel
      (fun i => if i = 0 then 0xE2 else if i = 1 then 0x82 else 0xAC) 3 = true := by
  decide

theorem witness_utf8TailComplete_stray :
    utf8TailCompleteModel (fun _ => 0x80) 1 = false := by
  decide

theorem witness_utf8TailComplete_overlong_lead :
    utf8TailCompleteModel (fun _ => 0xC0) 1 = false := by
  decide

theorem witness_utf8TailComplete_program_ascii :
    ∃ v st, call utf8TailCompleteProgram ExternOracle.never 512 0
        [utf8TailPVal, utf8TailNVal 1]
        (utf8TailStartState (fun _ => 0x61) 1) = .ok v st ∧
      v = .scalar (.bool true) := by
  obtain ⟨v, st, hcall, hv⟩ :=
    utf8TailComplete_program_denotation (fun _ => 0x61) 1 (by decide)
  refine ⟨v, st, hcall, ?_⟩
  rw [hv]
  simp [witness_utf8TailComplete_ascii]

end Zjson.Theory.ZigSubset.SourceClosure
