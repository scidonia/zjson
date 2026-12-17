/-
Source denotation of the shipped `shortUtf8` slice
(`python/src/zigolean_fused_ext.zig:1411-1455`): strict UTF-8 validity over an
initialized document buffer, lowering the lead-byte switch statement, the ASCII
continue path, the bounded continuation-byte loop, and the final length check.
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

/-- The continuation-byte summary of a UTF-8 lead byte: how many bytes the
sequence consumes and the inclusive range of its first continuation byte. -/
structure ShortUtf8Lead where
  need : Nat
  lo : UInt8
  hi : UInt8
deriving Repr, DecidableEq

/-- Lead-byte classification, mirroring the source switch arm order. -/
def shortUtf8Lead (c : UInt8) : Option ShortUtf8Lead :=
  if 0xC2 <= c.toNat ∧ c.toNat <= 0xDF then some ⟨2, 0x80, 0xBF⟩
  else if c.toNat = 0xE0 then some ⟨3, 0xA0, 0xBF⟩
  else if 0xE1 <= c.toNat ∧ c.toNat <= 0xEC then some ⟨3, 0x80, 0xBF⟩
  else if c.toNat = 0xED then some ⟨3, 0x80, 0x9F⟩
  else if 0xEE <= c.toNat ∧ c.toNat <= 0xEF then some ⟨3, 0x80, 0xBF⟩
  else if c.toNat = 0xF0 then some ⟨4, 0x90, 0xBF⟩
  else if 0xF1 <= c.toNat ∧ c.toNat <= 0xF3 then some ⟨4, 0x80, 0xBF⟩
  else if c.toNat = 0xF4 then some ⟨4, 0x80, 0x8F⟩
  else none

/-- The trailing continuation-byte check over the `need - 2` bytes after the
first continuation byte, with `k` counting from index 2. -/
def shortUtf8Cont (pbytes : Nat → UInt8) (i need : Nat) : Bool :=
  (List.range (need - 2)).all
    (fun k => (((pbytes (i + 2 + k)).toNat &&& 0xC0) = 0x80))

/-- Fuel-indexed outer scan: each step consumes one fuel unit and advances `i`
by one ASCII byte or one validated sequence. -/
def shortUtf8LoopAux (pbytes : Nat → UInt8) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, i =>
      if i < n then
        let c := pbytes i
        if c.toNat < 0x80 then
          shortUtf8LoopAux pbytes n k (i + 1)
        else
          match shortUtf8Lead c with
          | none => false
          | some lead =>
              if i + lead.need > n then false
              else if (pbytes (i + 1)).toNat < lead.lo.toNat ∨
                  lead.hi.toNat < (pbytes (i + 1)).toNat then false
              else if !(shortUtf8Cont pbytes i lead.need) then false
              else shortUtf8LoopAux pbytes n k (i + lead.need)
      else true

/-- Strict UTF-8 validity of the first `n` bytes. -/
def shortUtf8Model (pbytes : Nat → UInt8) (n : Nat) : Bool :=
  shortUtf8LoopAux pbytes n (n + 1) 0

/-- The initialized `n`-byte document allocation at allocation 0. -/
def shortUtf8Alloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n
    bytes := fun j => if j < n then pbytes j else 0
    init := fun j => decide (j < n) }

def shortUtf8Ptr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def shortUtf8StartHeap (pbytes : Nat → UInt8) (n : Nat) : Heap :=
  Heap.empty.setAlloc 0 (shortUtf8Alloc pbytes n)

def shortUtf8StartState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { initialState with heap := shortUtf8StartHeap pbytes n }

def shortUtf8PVal : Val := .manyPtr shortUtf8Ptr Ty.u8
def shortUtf8NVal (n : Nat) : Val := .scalar (.int false 64 n)

/-! ## Private proof helpers -/

private abbrev s100 : Span := ⟨0, 100⟩

private def utfParams (n : Nat) : Env :=
  [⟨0, shortUtf8PVal, .const⟩, ⟨1, shortUtf8NVal n, .const⟩]

private def utfEnv (n : Nat) (extra : Env) (i : Nat) : Env :=
  extra ++ ⟨2, .scalar (.int false 64 i), .var⟩ :: utfParams n

private def utfState (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) : State :=
  { initialState with heap := shortUtf8StartHeap pbytes n, env := utfEnv n extra i }

private def utfEntryState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { shortUtf8StartState pbytes n with env := utfParams n, defers := [] }

private def utfExtraOk (extra : Env) : Prop :=
  Env.lookup extra 0 = none ∧ Env.lookup extra 1 = none ∧
    Env.lookup extra 2 = none

private def utfCVal (c : Nat) : Val := .scalar (.int false 8 c)
private def utfU64Val (v : Nat) : Val := .scalar (.int false 64 v)

/-! ### Named program pieces -/

private def utfPExpr : Expr := .local s100 0 (.manyPtr true Ty.u8)
private def utfNExpr : Expr := .local s100 1 Ty.u64
private def utfIExpr : Expr := .local s100 2 Ty.u64
private def utfCExpr : Expr := .local s100 3 Ty.u8
private def utfNeedExpr : Expr := .local s100 4 Ty.u64
private def utfLoExpr : Expr := .local s100 5 Ty.u8
private def utfHiExpr : Expr := .local s100 6 Ty.u8
private def utfSecondExpr : Expr := .local s100 7 Ty.u8
private def utfKExpr : Expr := .local s100 8 Ty.u64
private def utfSkip : Stmt := .skip s100
private def utfRetTrue : Stmt := .ret s100 (.boolLit s100 true)
private def utfRetFalse : Stmt := .ret s100 (.boolLit s100 false)
private def utfIdxI : Expr :=
  .index s100 Ty.u8 utfPExpr (.cast s100 .intCast Ty.usize utfIExpr)
private def utfCondWhile : Expr := .binop s100 .bool .lt utfIExpr utfNExpr
private def utfAddI1 : Expr :=
  .binop s100 Ty.u64 .add utfIExpr (.intLit s100 Ty.u64 1)
private def utfContIf : Stmt := .seq s100 (.assign s100 2 utfAddI1) (.cont s100)
private def utfCondC : Expr :=
  .binop s100 .bool .lt utfCExpr (.intLit s100 Ty.u8 0x80)
private def utfAssignNeed (v : Nat) : Stmt :=
  .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 v)) utfSkip
private def utfAssignLo (v : Nat) : Stmt :=
  .seq s100 (.assign s100 5 (.intLit s100 Ty.u8 v)) utfSkip
private def utfAssignHi (v : Nat) : Stmt :=
  .seq s100 (.assign s100 6 (.intLit s100 Ty.u8 v)) utfSkip
private def utfArmBlockE0 : Stmt :=
  .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 3)) (utfAssignLo 0xA0)
private def utfArmBlockED : Stmt :=
  .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 3)) (utfAssignHi 0x9F)
private def utfArmBlockF0 : Stmt :=
  .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 4)) (utfAssignLo 0x90)
private def utfArmBlockF4 : Stmt :=
  .seq s100 (.assign s100 4 (.intLit s100 Ty.u64 4)) (utfAssignHi 0x8F)
private def utfSwitchArms : List (Pat × Stmt) :=
  [(.intRange 0xC2 0xDF, utfAssignNeed 2),
   (.intExact 0xE0, utfArmBlockE0),
   (.intRange 0xE1 0xEC, utfAssignNeed 3),
   (.intExact 0xED, utfArmBlockED),
   (.intRange 0xEE 0xEF, utfAssignNeed 3),
   (.intExact 0xF0, utfArmBlockF0),
   (.intRange 0xF1 0xF3, utfAssignNeed 4),
   (.intExact 0xF4, utfArmBlockF4)]
private def utfSwitchStmt : Stmt :=
  .switchStmt s100 utfCExpr utfSwitchArms (some utfRetFalse)
private def utfAddINeed : Expr :=
  .binop s100 Ty.u64 .add utfIExpr utfNeedExpr
private def utfCondLen : Expr := .binop s100 .bool .gt utfAddINeed utfNExpr
private def utfIdxSecond : Expr :=
  .index s100 Ty.u8 utfPExpr
    (.cast s100 .intCast Ty.usize
      (.binop s100 Ty.u64 .add utfIExpr (.intLit s100 Ty.u64 1)))
private def utfCondSecond : Expr :=
  .binop s100 .bool .or
    (.binop s100 .bool .lt utfSecondExpr utfLoExpr)
    (.binop s100 .bool .gt utfSecondExpr utfHiExpr)
private def utfContK : Stmt :=
  .seq s100
    (.assign s100 8
      (.binop s100 Ty.u64 .add utfKExpr (.intLit s100 Ty.u64 1)))
    utfSkip
private def utfIdxIK : Expr :=
  .index s100 Ty.u8 utfPExpr
    (.cast s100 .intCast Ty.usize
      (.binop s100 Ty.u64 .add utfIExpr utfKExpr))
private def utfCondInner : Expr :=
  .binop s100 .bool .ne
    (.binop s100 Ty.u8 .bitAnd utfIdxIK (.intLit s100 Ty.u8 0xC0))
    (.intLit s100 Ty.u8 0x80)
private def utfInnerIf : Stmt :=
  .seq s100 (.ite s100 utfCondInner utfRetFalse utfSkip) utfSkip
private def utfCondK : Expr := .binop s100 .bool .lt utfKExpr utfNeedExpr
private def utfWhileK : Stmt :=
  .while s100 utfCondK none (.seq s100 utfInnerIf utfContK)
private def utfAssignINeed : Stmt :=
  .seq s100 (.assign s100 2 utfAddINeed) utfSkip
private def utfAfterK : Stmt := .seq s100 utfWhileK utfAssignINeed
private def utfVarK : Stmt :=
  .decl s100 .var 8 Ty.u64 (.intLit s100 Ty.u64 2) utfAfterK
private def utfIfSecond : Stmt :=
  .seq s100 (.ite s100 utfCondSecond utfRetFalse utfSkip) utfVarK
private def utfConstSecond : Stmt :=
  .decl s100 .const 7 Ty.u8 utfIdxSecond utfIfSecond
private def utfIfLen : Stmt :=
  .seq s100 (.ite s100 utfCondLen utfRetFalse utfSkip) utfConstSecond
private def utfSwitchSeq : Stmt := .seq s100 utfSwitchStmt utfIfLen
private def utfVarHi : Stmt :=
  .decl s100 .var 6 Ty.u8 (.intLit s100 Ty.u8 0xBF) utfSwitchSeq
private def utfVarLo : Stmt :=
  .decl s100 .var 5 Ty.u8 (.intLit s100 Ty.u8 0x80) utfVarHi
private def utfVarNeed : Stmt :=
  .decl s100 .var 4 Ty.u64 (.intLit s100 Ty.u64 0) utfVarLo
private def utfIfC : Stmt :=
  .seq s100 (.ite s100 utfCondC utfContIf utfSkip) utfVarNeed
private def utfConstC : Stmt :=
  .decl s100 .const 3 Ty.u8 utfIdxI utfIfC
private def utfWhileOuter : Stmt :=
  .seq s100 (.while s100 utfCondWhile none utfConstC) utfRetTrue
private def utfBody : Stmt :=
  .decl s100 .var 2 Ty.u64 (.intLit s100 Ty.u64 0) utfWhileOuter

private theorem utfBody_eq : shortUtf8Func.body = utfBody := rfl

/-! ### Environment and heap facts -/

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

private theorem utfExtraOk_cons {id : LocalId} {v : Val} {m : Mutability}
    {extra : Env} (h : utfExtraOk extra)
    (h0 : id ≠ 0) (h1 : id ≠ 1) (h2 : id ≠ 2) :
    utfExtraOk (⟨id, v, m⟩ :: extra) := by
  obtain ⟨h0', h1', h2'⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [Env.lookup, *]

private theorem utfEnv_lookup0 (n : Nat) (extra : Env) (i : Nat)
    (h : utfExtraOk extra) :
    Env.lookup (utfEnv n extra i) 0 =
      some ⟨0, shortUtf8PVal, .const⟩ := by
  obtain ⟨h0, _, _⟩ := h
  simp [utfEnv, lookup_append, h0, utfParams, Env.lookup]

private theorem utfEnv_lookup1 (n : Nat) (extra : Env) (i : Nat)
    (h : utfExtraOk extra) :
    Env.lookup (utfEnv n extra i) 1 =
      some ⟨1, shortUtf8NVal n, .const⟩ := by
  obtain ⟨_, h1, _⟩ := h
  simp [utfEnv, lookup_append, h1, utfParams, Env.lookup]

private theorem utfEnv_lookup2 (n : Nat) (extra : Env) (i : Nat)
    (h : utfExtraOk extra) :
    Env.lookup (utfEnv n extra i) 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
  obtain ⟨_, _, h2⟩ := h
  simp [utfEnv, lookup_append, h2, utfParams, Env.lookup]

private theorem env_assign_append (a b : Env) (x : LocalId) (v : Val)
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

private theorem utfEnv_assign2 (n : Nat) (extra : Env) (i j : Nat)
    (h : utfExtraOk extra) :
    Env.assign? (utfEnv n extra i) 2 (.scalar (.int false 64 j)) =
      .ok (utfEnv n extra j) := by
  obtain ⟨_, _, h2⟩ := h
  have hbased :
      Env.assign? (utfEnv n extra i) 2 (.scalar (.int false 64 j)) =
        match Env.assign?
            (⟨2, .scalar (.int false 64 i), .var⟩ :: utfParams n) 2
            (.scalar (.int false 64 j)) with
        | .ok b' => .ok (extra ++ b')
        | .error e => .error e := by
    unfold utfEnv
    exact env_assign_append extra
      (⟨2, .scalar (.int false 64 i), .var⟩ :: utfParams n) 2
      (.scalar (.int false 64 j)) h2
  rw [hbased]
  simp [utfEnv, utfParams, Env.assign?]

private theorem utfHeap_lookup (pbytes : Nat → UInt8) (n : Nat) :
    (shortUtf8StartHeap pbytes n).lookup 0 =
      some (shortUtf8Alloc pbytes n) := by
  simp [shortUtf8StartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem utfReadVal_u8_index (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) :
    PtrOps.readVal? shortUtf8Ptr Ty.u8 (shortUtf8StartHeap pbytes n) i =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hlook := utfHeap_lookup pbytes n
  have hptrBytes : shortUtf8Ptr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hun : Ptr.uninit? (shortUtf8Alloc pbytes n) i 1 = none := by
    have hlt : i < n := hi
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, shortUtf8Alloc, hlt]
  have hfault : Ptr.readFault? shortUtf8Ptr (shortUtf8StartHeap pbytes n) i = none := by
    unfold Ptr.readFault?
    simp only [shortUtf8Ptr, hlook, Core.Ty.bytes_u8, Nat.mul_one, Nat.zero_add]
    have hb : decide (i + 1 ≤ (shortUtf8Alloc pbytes n).extent) = true := by
      have hle : i + 1 ≤ n := by omega
      simp [shortUtf8Alloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (shortUtf8Alloc pbytes n) i 1 = (pbytes i).toNat := by
    have hlt : i < n := hi
    simp [Ptr.bytesNat, shortUtf8Alloc, hlt]
  have hread : Ptr.read? shortUtf8Ptr (shortUtf8StartHeap pbytes n) i =
      .ok (pbytes i).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, shortUtf8Ptr, hbytes]
  have hval : Val.ofIntAt? Ty.u8 (pbytes i).toNat =
      some (.scalar (.int false 8 (pbytes i).toNat)) := by
    have hlt := (pbytes i).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem evalIndex_utfPtr (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) :
    evalIndex (shortUtf8StartHeap pbytes n) shortUtf8PVal
        (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hrv := utfReadVal_u8_index pbytes n i hi
  simp [evalIndex, Val.asNat?, shortUtf8PVal, hrv, liftAccessExcept]

/-! ### Expression evaluation facts -/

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

private theorem val_int_ne_decide (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
  have h : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [h, val_int_eq_decide]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : decide (x = y) = false := decide_eq_false hxy
    have hdn : decide (x ≠ y) = true := decide_eq_true hxy
    rw [hd, hdn]; rfl

private theorem evalBin_ne_int (w x y : Nat) :
    evalBin .ne (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x ≠ y)))) := by
  simp [evalBin, val_int_ne_decide]

private theorem evalBin_lt_int (w x y : Nat) :
    evalBin .lt (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (x < y)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_gt_int (w x y : Nat) :
    evalBin .gt (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.bool (decide (y < x)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_bitAnd_int (w x y : Nat) :
    evalBin .bitAnd (.scalar (.int false w x)) (.scalar (.int false w y)) =
      .ok (.scalar (.int false w (x &&& y))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_or_bool (a b : Bool) :
    evalBin .or (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a || b))) := by
  simp [evalBin, Val.asBool?]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalCast_intCast_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi]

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

private theorem runExprAt_cast (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (k : CastKind) (ty : Ty) (a : Expr)
    (va v : Val) (hF : 2 ≤ F)
    (ha : runTask p o (F - 1) (.expr st a) = .ev (.ok va st))
    (hc : evalCast k ty va = .ok v) :
    runTask p o F (.expr st (.cast s100 k ty a)) =
      .ev (.ok v st) := by
  have h := runTask_expr_cast p o (F - 1) st s100 k ty a va v ha hc
  rwa [show F - 1 + 1 = F by omega] at h

private theorem runExprAt_index (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (ty : Ty) (base idx : Expr)
    (vb vi v : Val) (hF : 2 ≤ F)
    (hb : runTask p o (F - 1) (.expr st base) = .ev (.ok vb st))
    (hi : runTask p o (F - 1) (.expr st idx) = .ev (.ok vi st))
    (hev : evalIndex st.heap vb vi = .ok v) :
    runTask p o F (.expr st (.index s100 ty base idx)) =
      .ev (.ok v st) := by
  have h := runTask_expr_index p o (F - 1) st s100 ty base idx vb vi v
    hb hi hev
  rwa [show F - 1 + 1 = F by omega] at h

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

/-! ### Statement unfolding helpers -/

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

private theorem runUtf_stmt_seq_continued (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.continued st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.continued st1) := by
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

private theorem runUtf_stmt_cont (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.cont s)) =
      .ex (.continued st) := by
  rw [runTask.eq_def]

private theorem runUtf_stmt_switch (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (scrut : Expr)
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

private theorem runUtf_loop_continued (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.continued st')) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      runTask p o fuel (.loop st' cond none body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

private theorem runUtf_loop_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (v : Val) (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.returned v st')) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.returned v st') := by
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

/-! ### Explicit iteration environment prefixes -/

private def utfE4 (rest : Env) (c need lo hi : Nat) : Env :=
  ⟨6, .scalar (.int false 8 hi), .var⟩ ::
  ⟨5, .scalar (.int false 8 lo), .var⟩ ::
  ⟨4, .scalar (.int false 64 need), .var⟩ ::
  ⟨3, .scalar (.int false 8 c), .const⟩ :: rest

private def utfKExtra (rest : Env) (c second : Nat)
    (lead : ShortUtf8Lead) (k : Nat) : Env :=
  ⟨8, .scalar (.int false 64 k), .var⟩ ::
  ⟨7, .scalar (.int false 8 second), .const⟩ ::
  utfE4 rest c lead.need lead.lo.toNat lead.hi.toNat

private theorem utfE4_extraOk (rest : Env) (c need lo hi : Nat)
    (h : utfExtraOk rest) : utfExtraOk (utfE4 rest c need lo hi) := by
  obtain ⟨h0, h1, h2⟩ := h
  simp [utfExtraOk, utfE4, Env.lookup, h0, h1, h2]

private theorem utfK_extraOk (rest : Env) (c second : Nat)
    (lead : ShortUtf8Lead) (k : Nat) (h : utfExtraOk rest) :
    utfExtraOk (utfKExtra rest c second lead k) := by
  obtain ⟨h0, h1, h2⟩ := utfE4_extraOk rest c lead.need lead.lo.toNat
    lead.hi.toNat h
  simp [utfExtraOk, utfKExtra, Env.lookup, h0, h1, h2]

private theorem utfE4_lookup3 (n i : Nat) (rest : Env) (c need lo hi : Nat) :
    Env.lookup (utfEnv n (utfE4 rest c need lo hi) i) 3 =
      some ⟨3, .scalar (.int false 8 c), .const⟩ := by
  simp [utfEnv, utfE4, Env.lookup]

private theorem utfE4_lookup4 (n i : Nat) (rest : Env) (c need lo hi : Nat) :
    Env.lookup (utfEnv n (utfE4 rest c need lo hi) i) 4 =
      some ⟨4, .scalar (.int false 64 need), .var⟩ := by
  simp [utfEnv, utfE4, Env.lookup]

private theorem utfE4_assign4 (n i : Nat) (rest : Env) (c need0 lo hi need' : Nat) :
    Env.assign? (utfEnv n (utfE4 rest c need0 lo hi) i) 4
        (.scalar (.int false 64 need')) =
      .ok (utfEnv n (utfE4 rest c need' lo hi) i) := by
  simp [utfEnv, utfE4, Env.assign?]

private theorem utfE4_assign5 (n i : Nat) (rest : Env) (c need lo0 hi lo' : Nat) :
    Env.assign? (utfEnv n (utfE4 rest c need lo0 hi) i) 5
        (.scalar (.int false 8 lo')) =
      .ok (utfEnv n (utfE4 rest c need lo' hi) i) := by
  simp [utfEnv, utfE4, Env.assign?]

private theorem utfE4_assign6 (n i : Nat) (rest : Env) (c need lo hi0 hi' : Nat) :
    Env.assign? (utfEnv n (utfE4 rest c need lo hi0) i) 6
        (.scalar (.int false 8 hi')) =
      .ok (utfEnv n (utfE4 rest c need lo hi') i) := by
  simp [utfEnv, utfE4, Env.assign?]

private theorem utfK_lookup8 (n i : Nat) (rest : Env) (c second : Nat)
    (lead : ShortUtf8Lead) (k : Nat) :
    Env.lookup (utfEnv n (utfKExtra rest c second lead k) i) 8 =
      some ⟨8, .scalar (.int false 64 k), .var⟩ := by
  simp [utfEnv, utfKExtra, utfE4, Env.lookup]

private theorem utfK_lookup4 (n i : Nat) (rest : Env) (c second : Nat)
    (lead : ShortUtf8Lead) (k : Nat) :
    Env.lookup (utfEnv n (utfKExtra rest c second lead k) i) 4 =
      some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
  simp [utfEnv, utfKExtra, utfE4, Env.lookup]

private theorem utfK_assign8 (n i : Nat) (rest : Env) (c second : Nat)
    (lead : ShortUtf8Lead) (k k' : Nat) :
    Env.assign? (utfEnv n (utfKExtra rest c second lead k) i) 8
        (.scalar (.int false 64 k')) =
      .ok (utfEnv n (utfKExtra rest c second lead k') i) := by
  simp [utfEnv, utfKExtra, utfE4, Env.assign?]

private theorem utfE4_7_lookup5 (n i : Nat) (rest : Env) (c need lo hi second : Nat) :
    Env.lookup (utfEnv n
      (⟨7, .scalar (.int false 8 second), .const⟩ ::
        utfE4 rest c need lo hi) i) 5 =
      some ⟨5, .scalar (.int false 8 lo), .var⟩ := by
  simp [utfEnv, utfE4, Env.lookup]

private theorem utfE4_7_lookup6 (n i : Nat) (rest : Env) (c need lo hi second : Nat) :
    Env.lookup (utfEnv n
      (⟨7, .scalar (.int false 8 second), .const⟩ ::
        utfE4 rest c need lo hi) i) 6 =
      some ⟨6, .scalar (.int false 8 hi), .var⟩ := by
  simp [utfEnv, utfE4, Env.lookup]

private theorem utfE4_7_lookup7 (n i : Nat) (rest : Env) (c need lo hi second : Nat) :
    Env.lookup (utfEnv n
      (⟨7, .scalar (.int false 8 second), .const⟩ ::
        utfE4 rest c need lo hi) i) 7 =
      some ⟨7, .scalar (.int false 8 second), .const⟩ := by
  simp [utfEnv, utfE4, Env.lookup]


/-! ### Specific expression evaluations -/

private theorem runUtfIdxI (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (pbytes : Nat → UInt8) (n i : Nat)
    (hF : 4 ≤ F)
    (hheap : st.heap = shortUtf8StartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, shortUtf8PVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    runTask p o F (.expr st utfIdxI) =
      .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
  have hbase : runTask p o (F - 1) (.expr st utfPExpr) =
      .ev (.ok shortUtf8PVal st) :=
    runExprAt_local p o (F - 1) st 0 (.manyPtr true Ty.u8)
      ⟨0, shortUtf8PVal, .const⟩ (by omega) h0
  have hloc : runTask p o (F - 2) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 2) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hcast : runTask p o (F - 1)
      (.expr st (.cast s100 .intCast Ty.usize utfIExpr)) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_cast p o (F - 1) st .intCast Ty.usize utfIExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i))
      (by omega) hloc (evalCast_intCast_u64_usize i hi64)
  have hev : evalIndex st.heap shortUtf8PVal (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
    rw [hheap]
    exact evalIndex_utfPtr pbytes n i hin
  have hindex := runExprAt_index p o F st Ty.u8 utfPExpr
    (.cast s100 .intCast Ty.usize utfIExpr)
    shortUtf8PVal (.scalar (.int false 64 i))
    (.scalar (.int false 8 (pbytes i).toNat)) (by omega) hbase hcast hev
  simpa [utfIdxI, utfPExpr, utfIExpr] using hindex

private theorem runUtfIdxIK (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (pbytes : Nat → UInt8) (n i k : Nat)
    (hF : 8 ≤ F)
    (hheap : st.heap = shortUtf8StartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, shortUtf8PVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (h8 : Env.lookup st.env 8 = some ⟨8, .scalar (.int false 64 k), .var⟩)
    (hsum : i + k < 2 ^ 64) (hin : i + k < n) :
    runTask p o F (.expr st utfIdxIK) =
      .ev (.ok (.scalar (.int false 8 (pbytes (i + k)).toNat)) st) := by
  have hbase : runTask p o (F - 1) (.expr st utfPExpr) =
      .ev (.ok shortUtf8PVal st) :=
    runExprAt_local p o (F - 1) st 0 (.manyPtr true Ty.u8)
      ⟨0, shortUtf8PVal, .const⟩ (by omega) h0
  have hlocI : runTask p o (F - 3) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 3) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hlocK : runTask p o (F - 3) (.expr st utfKExpr) =
      .ev (.ok (.scalar (.int false 64 k)) st) :=
    runExprAt_local p o (F - 3) st 8 Ty.u64
      ⟨8, .scalar (.int false 64 k), .var⟩ (by omega) h8
  have hadd : runTask p o (F - 2)
      (.expr st (.binop s100 Ty.u64 .add utfIExpr utfKExpr)) =
      .ev (.ok (.scalar (.int false 64 (i + k))) st) := by
    have h := runExprAt_binop p o (F - 2) st Ty.u64 .add utfIExpr utfKExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 k))
      (.scalar (.int false 64 (i + k))) (by omega) hlocI hlocK
      (evalBin_add_u64 i k hsum)
    simpa using h
  have hcast : runTask p o (F - 1)
      (.expr st (.cast s100 .intCast Ty.usize
        (.binop s100 Ty.u64 .add utfIExpr utfKExpr))) =
      .ev (.ok (.scalar (.int false 64 (i + k))) st) := by
    have h := runExprAt_cast p o (F - 1) st .intCast Ty.usize
      (.binop s100 Ty.u64 .add utfIExpr utfKExpr)
      (.scalar (.int false 64 (i + k))) (.scalar (.int false 64 (i + k)))
      (by omega) hadd (evalCast_intCast_u64_usize (i + k) hsum)
    simpa using h
  have hev : evalIndex st.heap shortUtf8PVal (.scalar (.int false 64 (i + k))) =
      .ok (.scalar (.int false 8 (pbytes (i + k)).toNat)) := by
    rw [hheap]
    exact evalIndex_utfPtr pbytes n (i + k) hin
  have hindex := runExprAt_index p o F st Ty.u8 utfPExpr
    (.cast s100 .intCast Ty.usize
      (.binop s100 Ty.u64 .add utfIExpr utfKExpr))
    shortUtf8PVal (.scalar (.int false 64 (i + k)))
    (.scalar (.int false 8 (pbytes (i + k)).toNat)) (by omega) hbase hcast hev
  simpa [utfIdxIK, utfPExpr, utfIExpr, utfKExpr] using hindex

private theorem runUtfIdxSecond (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (pbytes : Nat → UInt8) (n i : Nat)
    (hF : 8 ≤ F)
    (hheap : st.heap = shortUtf8StartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, shortUtf8PVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsum : i + 1 < 2 ^ 64) (hin : i + 1 < n) :
    runTask p o F (.expr st utfIdxSecond) =
      .ev (.ok (.scalar (.int false 8 (pbytes (i + 1)).toNat)) st) := by
  have hbase : runTask p o (F - 1) (.expr st utfPExpr) =
      .ev (.ok shortUtf8PVal st) :=
    runExprAt_local p o (F - 1) st 0 (.manyPtr true Ty.u8)
      ⟨0, shortUtf8PVal, .const⟩ (by omega) h0
  have hlocI : runTask p o (F - 3) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 3) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hone : runTask p o (F - 3)
      (.expr st (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    runExprAt_intLit p o (F - 3) st Ty.u64 1 _
      (by omega) (ofIntAt_u64 1 (by decide))
  have hadd : runTask p o (F - 2)
      (.expr st (.binop s100 Ty.u64 .add utfIExpr
        (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) := by
    have h := runExprAt_binop p o (F - 2) st Ty.u64 .add utfIExpr
      (.intLit s100 Ty.u64 1)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (i + 1))) (by omega) hlocI hone
      (evalBin_add_u64 i 1 (by omega))
    simpa using h
  have hcast : runTask p o (F - 1)
      (.expr st (.cast s100 .intCast Ty.usize
        (.binop s100 Ty.u64 .add utfIExpr (.intLit s100 Ty.u64 1)))) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) := by
    have h := runExprAt_cast p o (F - 1) st .intCast Ty.usize
      (.binop s100 Ty.u64 .add utfIExpr (.intLit s100 Ty.u64 1))
      (.scalar (.int false 64 (i + 1))) (.scalar (.int false 64 (i + 1)))
      (by omega) hadd (evalCast_intCast_u64_usize (i + 1) hsum)
    simpa using h
  have hev : evalIndex st.heap shortUtf8PVal
      (.scalar (.int false 64 (i + 1))) =
      .ok (.scalar (.int false 8 (pbytes (i + 1)).toNat)) := by
    rw [hheap]
    exact evalIndex_utfPtr pbytes n (i + 1) hin
  have hindex := runExprAt_index p o F st Ty.u8 utfPExpr
    (.cast s100 .intCast Ty.usize
      (.binop s100 Ty.u64 .add utfIExpr (.intLit s100 Ty.u64 1)))
    shortUtf8PVal (.scalar (.int false 64 (i + 1)))
    (.scalar (.int false 8 (pbytes (i + 1)).toNat)) (by omega)
    hbase hcast hev
  simpa [utfIdxSecond, utfPExpr, utfIExpr] using hindex

private theorem runUtfAddI1 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (i : Nat)
    (hF : 3 ≤ F)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 1 < 2 ^ 64) :
    runTask p o F (.expr st utfAddI1) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 1) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hone : runTask p o (F - 1)
      (.expr st (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 1 _
      (by omega) (ofIntAt_u64 1 (by decide))
  have h := runExprAt_binop p o F st Ty.u64 .add utfIExpr
    (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (i + 1))) (by omega) hloc hone
    (evalBin_add_u64 i 1 hsafe)
  simpa [utfAddI1, utfIExpr] using h

private theorem runUtfAddINeed (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (i need : Nat)
    (hF : 3 ≤ F)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (h4 : Env.lookup st.env 4 = some ⟨4, .scalar (.int false 64 need), .var⟩)
    (hsafe : i + need < 2 ^ 64) :
    runTask p o F (.expr st utfAddINeed) =
      .ev (.ok (.scalar (.int false 64 (i + need))) st) := by
  have hlocI : runTask p o (F - 1) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 1) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hlocN : runTask p o (F - 1) (.expr st utfNeedExpr) =
      .ev (.ok (.scalar (.int false 64 need)) st) :=
    runExprAt_local p o (F - 1) st 4 Ty.u64
      ⟨4, .scalar (.int false 64 need), .var⟩ (by omega) h4
  have h := runExprAt_binop p o F st Ty.u64 .add utfIExpr utfNeedExpr
    (.scalar (.int false 64 i)) (.scalar (.int false 64 need))
    (.scalar (.int false 64 (i + need))) (by omega) hlocI hlocN
    (evalBin_add_u64 i need hsafe)
  simpa [utfAddINeed, utfIExpr, utfNeedExpr] using h

private theorem runUtfAddK1 (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (k : Nat)
    (hF : 3 ≤ F)
    (h8 : Env.lookup st.env 8 = some ⟨8, .scalar (.int false 64 k), .var⟩)
    (hsafe : k + 1 < 2 ^ 64) :
    runTask p o F
      (.expr st (.binop s100 Ty.u64 .add utfKExpr (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (k + 1))) st) := by
  have hlocK : runTask p o (F - 1) (.expr st utfKExpr) =
      .ev (.ok (.scalar (.int false 64 k)) st) :=
    runExprAt_local p o (F - 1) st 8 Ty.u64
      ⟨8, .scalar (.int false 64 k), .var⟩ (by omega) h8
  have hone : runTask p o (F - 1)
      (.expr st (.intLit s100 Ty.u64 1)) =
      .ev (.ok (.scalar (.int false 64 1)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u64 1 _
      (by omega) (ofIntAt_u64 1 (by decide))
  have h := runExprAt_binop p o F st Ty.u64 .add utfKExpr
    (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 k)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (k + 1))) (by omega) hlocK hone
    (evalBin_add_u64 k 1 hsafe)
  simpa [utfKExpr] using h

private theorem runUtfCondWhile (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (n i : Nat)
    (hF : 3 ≤ F)
    (h1 : Env.lookup st.env 1 = some ⟨1, shortUtf8NVal n, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩) :
    runTask p o F (.expr st utfCondWhile) =
      .ev (.ok (.scalar (.bool (decide (i < n)))) st) := by
  have hlocI : runTask p o (F - 1) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 1) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hlocN : runTask p o (F - 1) (.expr st utfNExpr) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    runExprAt_local p o (F - 1) st 1 Ty.u64
      ⟨1, shortUtf8NVal n, .const⟩ (by omega) h1
  have h := runExprAt_binop p o F st .bool .lt utfIExpr utfNExpr
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) (by omega) hlocI hlocN
    (evalBin_lt_int 64 i n)
  simpa [utfCondWhile, utfIExpr, utfNExpr, shortUtf8NVal] using h

private theorem runUtfCondC (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (c : Nat)
    (hF : 3 ≤ F)
    (h3 : Env.lookup st.env 3 = some ⟨3, utfCVal c, .const⟩) :
    runTask p o F (.expr st utfCondC) =
      .ev (.ok (.scalar (.bool (decide (c < 0x80)))) st) := by
  have hloc : runTask p o (F - 1) (.expr st utfCExpr) =
      .ev (.ok (utfCVal c) st) :=
    runExprAt_local p o (F - 1) st 3 Ty.u8
      ⟨3, utfCVal c, .const⟩ (by omega) h3
  have hlit : runTask p o (F - 1)
      (.expr st (.intLit s100 Ty.u8 0x80)) =
      .ev (.ok (.scalar (.int false 8 0x80)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u8 0x80 _
      (by omega) (ofIntAt_u8 0x80 (by decide))
  have h := runExprAt_binop p o F st .bool .lt utfCExpr
    (.intLit s100 Ty.u8 0x80)
    (utfCVal c) (.scalar (.int false 8 0x80))
    (.scalar (.bool (decide (c < 0x80)))) (by omega) hloc hlit
    (evalBin_lt_int 8 c 0x80)
  simpa [utfCondC, utfCExpr, utfCVal] using h

private theorem runUtfCondLen (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (n i need : Nat)
    (hF : 5 ≤ F)
    (h1 : Env.lookup st.env 1 = some ⟨1, shortUtf8NVal n, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (h4 : Env.lookup st.env 4 = some ⟨4, .scalar (.int false 64 need), .var⟩)
    (hsafe : i + need < 2 ^ 64) :
    runTask p o F (.expr st utfCondLen) =
      .ev (.ok (.scalar (.bool (decide (n < i + need)))) st) := by
  have hlocI : runTask p o (F - 2) (.expr st utfIExpr) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runExprAt_local p o (F - 2) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 i), .var⟩ (by omega) h2
  have hlocN : runTask p o (F - 2) (.expr st utfNeedExpr) =
      .ev (.ok (.scalar (.int false 64 need)) st) :=
    runExprAt_local p o (F - 2) st 4 Ty.u64
      ⟨4, .scalar (.int false 64 need), .var⟩ (by omega) h4
  have hadd : runTask p o (F - 1) (.expr st utfAddINeed) =
      .ev (.ok (.scalar (.int false 64 (i + need))) st) := by
    have h := runExprAt_binop p o (F - 1) st Ty.u64 .add utfIExpr utfNeedExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 need))
      (.scalar (.int false 64 (i + need))) (by omega) hlocI hlocN
      (evalBin_add_u64 i need hsafe)
    simpa [utfAddINeed] using h
  have hlocN2 : runTask p o (F - 1) (.expr st utfNExpr) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    runExprAt_local p o (F - 1) st 1 Ty.u64
      ⟨1, shortUtf8NVal n, .const⟩ (by omega) h1
  have h := runExprAt_binop p o F st .bool .gt utfAddINeed utfNExpr
    (.scalar (.int false 64 (i + need))) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (n < i + need)))) (by omega) hadd hlocN2
    (evalBin_gt_int 64 (i + need) n)
  simpa [utfCondLen, utfNExpr, shortUtf8NVal] using h

private theorem runUtfCondSecond (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (second lo hi : Nat)
    (hF : 5 ≤ F)
    (h7 : Env.lookup st.env 7 = some ⟨7, utfCVal second, .const⟩)
    (h5 : Env.lookup st.env 5 = some ⟨5, utfCVal lo, .var⟩)
    (h6 : Env.lookup st.env 6 = some ⟨6, utfCVal hi, .var⟩) :
    runTask p o F (.expr st utfCondSecond) =
      .ev (.ok (.scalar (.bool
        (decide (second < lo) || decide (hi < second)))) st) := by
  have hlocS : runTask p o (F - 2) (.expr st utfSecondExpr) =
      .ev (.ok (utfCVal second) st) :=
    runExprAt_local p o (F - 2) st 7 Ty.u8
      ⟨7, utfCVal second, .const⟩ (by omega) h7
  have hlocL : runTask p o (F - 2) (.expr st utfLoExpr) =
      .ev (.ok (utfCVal lo) st) :=
    runExprAt_local p o (F - 2) st 5 Ty.u8
      ⟨5, utfCVal lo, .var⟩ (by omega) h5
  have hlocH : runTask p o (F - 2) (.expr st utfHiExpr) =
      .ev (.ok (utfCVal hi) st) :=
    runExprAt_local p o (F - 2) st 6 Ty.u8
      ⟨6, utfCVal hi, .var⟩ (by omega) h6
  have hlt : runTask p o (F - 1)
      (.expr st (.binop s100 .bool .lt utfSecondExpr utfLoExpr)) =
      .ev (.ok (.scalar (.bool (decide (second < lo)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .lt utfSecondExpr utfLoExpr
      (utfCVal second) (utfCVal lo)
      (.scalar (.bool (decide (second < lo)))) (by omega) hlocS hlocL
      (evalBin_lt_int 8 second lo)
    simpa [utfCVal] using h
  have hgt : runTask p o (F - 1)
      (.expr st (.binop s100 .bool .gt utfSecondExpr utfHiExpr)) =
      .ev (.ok (.scalar (.bool (decide (hi < second)))) st) := by
    have h := runExprAt_binop p o (F - 1) st .bool .gt utfSecondExpr utfHiExpr
      (utfCVal second) (utfCVal hi)
      (.scalar (.bool (decide (hi < second)))) (by omega) hlocS hlocH
      (evalBin_gt_int 8 second hi)
    simpa [utfCVal] using h
  have hor := runExprAt_binop p o F st .bool .or
    (.binop s100 .bool .lt utfSecondExpr utfLoExpr)
    (.binop s100 .bool .gt utfSecondExpr utfHiExpr)
    (.scalar (.bool (decide (second < lo))))
    (.scalar (.bool (decide (hi < second))))
    (.scalar (.bool (decide (second < lo) || decide (hi < second))))
    (by omega) hlt hgt (evalBin_or_bool _ _)
  simpa [utfCondSecond] using hor

private theorem runUtfCondInner (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (pbytes : Nat → UInt8) (n i k : Nat)
    (hF : 10 ≤ F)
    (hheap : st.heap = shortUtf8StartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, shortUtf8PVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (h8 : Env.lookup st.env 8 = some ⟨8, .scalar (.int false 64 k), .var⟩)
    (hsum : i + k < 2 ^ 64) (hin : i + k < n) :
    runTask p o F (.expr st utfCondInner) =
      .ev (.ok (.scalar (.bool
        (decide (((pbytes (i + k)).toNat &&& 0xC0) ≠ 0x80)))) st) := by
  have hidx : runTask p o (F - 2) (.expr st utfIdxIK) =
      .ev (.ok (.scalar (.int false 8 (pbytes (i + k)).toNat)) st) :=
    runUtfIdxIK p o (F - 2) st pbytes n i k (by omega) hheap h0 h2 h8
      hsum hin
  have hlitC0 : runTask p o (F - 2)
      (.expr st (.intLit s100 Ty.u8 0xC0)) =
      .ev (.ok (.scalar (.int false 8 0xC0)) st) :=
    runExprAt_intLit p o (F - 2) st Ty.u8 0xC0 _
      (by omega) (ofIntAt_u8 0xC0 (by decide))
  have hbit : runTask p o (F - 1)
      (.expr st (.binop s100 Ty.u8 .bitAnd utfIdxIK
        (.intLit s100 Ty.u8 0xC0))) =
      .ev (.ok (.scalar (.int false 8
        ((pbytes (i + k)).toNat &&& 0xC0))) st) := by
    have h := runExprAt_binop p o (F - 1) st Ty.u8 .bitAnd utfIdxIK
      (.intLit s100 Ty.u8 0xC0)
      (.scalar (.int false 8 (pbytes (i + k)).toNat))
      (.scalar (.int false 8 0xC0))
      (.scalar (.int false 8 ((pbytes (i + k)).toNat &&& 0xC0)))
      (by omega) hidx hlitC0
      (evalBin_bitAnd_int 8 (pbytes (i + k)).toNat 0xC0)
    simpa using h
  have hlit80 : runTask p o (F - 1)
      (.expr st (.intLit s100 Ty.u8 0x80)) =
      .ev (.ok (.scalar (.int false 8 0x80)) st) :=
    runExprAt_intLit p o (F - 1) st Ty.u8 0x80 _
      (by omega) (ofIntAt_u8 0x80 (by decide))
  have h := runExprAt_binop p o F st .bool .ne
    (.binop s100 Ty.u8 .bitAnd utfIdxIK (.intLit s100 Ty.u8 0xC0))
    (.intLit s100 Ty.u8 0x80)
    (.scalar (.int false 8 ((pbytes (i + k)).toNat &&& 0xC0)))
    (.scalar (.int false 8 0x80))
    (.scalar (.bool (decide
      (((pbytes (i + k)).toNat &&& 0xC0) ≠ 0x80)))) (by omega) hbit hlit80
    (evalBin_ne_int 8 ((pbytes (i + k)).toNat &&& 0xC0) 0x80)
  simpa [utfCondInner] using h

/-! ### Assignment and switch-arm execution -/

private theorem runUtfAssign4Expr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c need0 lo hi v i : Nat) (hF : 4 ≤ fuel) (hv : v < 2 ^ 64) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c need0 lo hi) i)
        (.assign s100 4 (.intLit s100 Ty.u64 v))) =
    .ex (.normal (utfState pbytes n (utfE4 rest c v lo hi) i)) := by
  let st := utfState pbytes n (utfE4 rest c need0 lo hi) i
  have hrhs : runTask p o (fuel - 1)
      (.expr st (.intLit s100 Ty.u64 v)) =
      .ev (.ok (utfU64Val v) st) :=
    runExprAt_intLit p o (fuel - 1) st Ty.u64 v (utfU64Val v)
      (by omega) (ofIntAt_u64 v hv)
  have hassign := runUtf_stmt_assign p o (fuel - 1) st s100 4
    (.intLit s100 Ty.u64 v) (utfU64Val v) st
    (utfEnv n (utfE4 rest c v lo hi) i) hrhs
    (by
      have h := utfE4_assign4 n i rest c need0 lo hi v
      simpa [st, utfState, utfU64Val] using h)
  rw [show fuel - 1 + 1 = fuel by omega] at hassign
  simpa [st, utfState] using hassign

private theorem runUtfAssign5Expr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c need lo0 hi v i : Nat) (hF : 4 ≤ fuel) (hv : v < 2 ^ 8) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c need lo0 hi) i)
        (.assign s100 5 (.intLit s100 Ty.u8 v))) =
    .ex (.normal (utfState pbytes n (utfE4 rest c need v hi) i)) := by
  let st := utfState pbytes n (utfE4 rest c need lo0 hi) i
  have hrhs : runTask p o (fuel - 1)
      (.expr st (.intLit s100 Ty.u8 v)) =
      .ev (.ok (utfCVal v) st) :=
    runExprAt_intLit p o (fuel - 1) st Ty.u8 v (utfCVal v)
      (by omega) (ofIntAt_u8 v hv)
  have hassign := runUtf_stmt_assign p o (fuel - 1) st s100 5
    (.intLit s100 Ty.u8 v) (utfCVal v) st
    (utfEnv n (utfE4 rest c need v hi) i) hrhs
    (by
      have h := utfE4_assign5 n i rest c need lo0 hi v
      simpa [st, utfState, utfCVal] using h)
  rw [show fuel - 1 + 1 = fuel by omega] at hassign
  simpa [st, utfState] using hassign

private theorem runUtfAssign6Expr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c need lo hi0 v i : Nat) (hF : 4 ≤ fuel) (hv : v < 2 ^ 8) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c need lo hi0) i)
        (.assign s100 6 (.intLit s100 Ty.u8 v))) =
    .ex (.normal (utfState pbytes n (utfE4 rest c need lo v) i)) := by
  let st := utfState pbytes n (utfE4 rest c need lo hi0) i
  have hrhs : runTask p o (fuel - 1)
      (.expr st (.intLit s100 Ty.u8 v)) =
      .ev (.ok (utfCVal v) st) :=
    runExprAt_intLit p o (fuel - 1) st Ty.u8 v (utfCVal v)
      (by omega) (ofIntAt_u8 v hv)
  have hassign := runUtf_stmt_assign p o (fuel - 1) st s100 6
    (.intLit s100 Ty.u8 v) (utfCVal v) st
    (utfEnv n (utfE4 rest c need lo v) i) hrhs
    (by
      have h := utfE4_assign6 n i rest c need lo hi0 v
      simpa [st, utfState, utfCVal] using h)
  rw [show fuel - 1 + 1 = fuel by omega] at hassign
  simpa [st, utfState] using hassign

private theorem runUtfAssignNeedStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c need0 lo hi v i : Nat) (hF : 6 ≤ fuel) (hv : v < 2 ^ 64) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c need0 lo hi) i)
        (utfAssignNeed v)) =
    .ex (.normal (utfState pbytes n (utfE4 rest c v lo hi) i)) := by
  let st := utfState pbytes n (utfE4 rest c need0 lo hi) i
  let st1 := utfState pbytes n (utfE4 rest c v lo hi) i
  have ha : runTask p o (fuel - 1)
      (.stmt st (.assign s100 4 (.intLit s100 Ty.u64 v))) =
      .ex (.normal st1) := by
    have h := runUtfAssign4Expr p o (fuel - 1) pbytes n rest c need0 lo hi v i
      (by omega) hv
    simpa [st, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 utfSkip) =
      .ex (.normal st1) :=
    runUtfSkip p o (fuel - 1) st1 (by omega)
  have h := runUtf_stmt_seq p o (fuel - 1) st s100
    (.assign s100 4 (.intLit s100 Ty.u64 v)) utfSkip st1
    (.ex (.normal st1)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfAssignNeed, st, st1] using h

private theorem runUtfAssignLoStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c need lo0 hi v i : Nat) (hF : 6 ≤ fuel) (hv : v < 2 ^ 8) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c need lo0 hi) i)
        (utfAssignLo v)) =
    .ex (.normal (utfState pbytes n (utfE4 rest c need v hi) i)) := by
  let st := utfState pbytes n (utfE4 rest c need lo0 hi) i
  let st1 := utfState pbytes n (utfE4 rest c need v hi) i
  have ha : runTask p o (fuel - 1)
      (.stmt st (.assign s100 5 (.intLit s100 Ty.u8 v))) =
      .ex (.normal st1) := by
    have h := runUtfAssign5Expr p o (fuel - 1) pbytes n rest c need lo0 hi v i
      (by omega) hv
    simpa [st, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 utfSkip) =
      .ex (.normal st1) :=
    runUtfSkip p o (fuel - 1) st1 (by omega)
  have h := runUtf_stmt_seq p o (fuel - 1) st s100
    (.assign s100 5 (.intLit s100 Ty.u8 v)) utfSkip st1
    (.ex (.normal st1)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfAssignLo, st, st1] using h

private theorem runUtfAssignHiStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c need lo hi0 v i : Nat) (hF : 6 ≤ fuel) (hv : v < 2 ^ 8) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c need lo hi0) i)
        (utfAssignHi v)) =
    .ex (.normal (utfState pbytes n (utfE4 rest c need lo v) i)) := by
  let st := utfState pbytes n (utfE4 rest c need lo hi0) i
  let st1 := utfState pbytes n (utfE4 rest c need lo v) i
  have ha : runTask p o (fuel - 1)
      (.stmt st (.assign s100 6 (.intLit s100 Ty.u8 v))) =
      .ex (.normal st1) := by
    have h := runUtfAssign6Expr p o (fuel - 1) pbytes n rest c need lo hi0 v i
      (by omega) hv
    simpa [st, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 utfSkip) =
      .ex (.normal st1) :=
    runUtfSkip p o (fuel - 1) st1 (by omega)
  have h := runUtf_stmt_seq p o (fuel - 1) st s100
    (.assign s100 6 (.intLit s100 Ty.u8 v)) utfSkip st1
    (.ex (.normal st1)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfAssignHi, st, st1] using h

private theorem runUtfArmBlockE0 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c i : Nat) (hF : 8 ≤ fuel) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i)
        utfArmBlockE0) =
    .ex (.normal (utfState pbytes n (utfE4 rest c 3 0xA0 0xBF) i)) := by
  let st0 := utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i
  let st1 := utfState pbytes n (utfE4 rest c 3 0x80 0xBF) i
  let st2 := utfState pbytes n (utfE4 rest c 3 0xA0 0xBF) i
  have ha : runTask p o (fuel - 1)
      (.stmt st0 (.assign s100 4 (.intLit s100 Ty.u64 3))) =
      .ex (.normal st1) := by
    have h := runUtfAssign4Expr p o (fuel - 1) pbytes n rest c 0 0x80 0xBF 3 i
      (by omega) (by decide)
    simpa [st0, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 (utfAssignLo 0xA0)) =
      .ex (.normal st2) := by
    have h := runUtfAssignLoStmt p o (fuel - 1) pbytes n rest c 3 0x80 0xBF 0xA0 i
      (by omega) (by decide)
    simpa [st1, st2] using h
  have h := runUtf_stmt_seq p o (fuel - 1) st0 s100
    (.assign s100 4 (.intLit s100 Ty.u64 3)) (utfAssignLo 0xA0) st1
    (.ex (.normal st2)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfArmBlockE0, st0, st2] using h

private theorem runUtfArmBlockED (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c i : Nat) (hF : 8 ≤ fuel) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i)
        utfArmBlockED) =
    .ex (.normal (utfState pbytes n (utfE4 rest c 3 0x80 0x9F) i)) := by
  let st0 := utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i
  let st1 := utfState pbytes n (utfE4 rest c 3 0x80 0xBF) i
  let st2 := utfState pbytes n (utfE4 rest c 3 0x80 0x9F) i
  have ha : runTask p o (fuel - 1)
      (.stmt st0 (.assign s100 4 (.intLit s100 Ty.u64 3))) =
      .ex (.normal st1) := by
    have h := runUtfAssign4Expr p o (fuel - 1) pbytes n rest c 0 0x80 0xBF 3 i
      (by omega) (by decide)
    simpa [st0, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 (utfAssignHi 0x9F)) =
      .ex (.normal st2) := by
    have h := runUtfAssignHiStmt p o (fuel - 1) pbytes n rest c 3 0x80 0xBF 0x9F i
      (by omega) (by decide)
    simpa [st1, st2] using h
  have h := runUtf_stmt_seq p o (fuel - 1) st0 s100
    (.assign s100 4 (.intLit s100 Ty.u64 3)) (utfAssignHi 0x9F) st1
    (.ex (.normal st2)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfArmBlockED, st0, st2] using h

private theorem runUtfArmBlockF0 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c i : Nat) (hF : 8 ≤ fuel) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i)
        utfArmBlockF0) =
    .ex (.normal (utfState pbytes n (utfE4 rest c 4 0x90 0xBF) i)) := by
  let st0 := utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i
  let st1 := utfState pbytes n (utfE4 rest c 4 0x80 0xBF) i
  let st2 := utfState pbytes n (utfE4 rest c 4 0x90 0xBF) i
  have ha : runTask p o (fuel - 1)
      (.stmt st0 (.assign s100 4 (.intLit s100 Ty.u64 4))) =
      .ex (.normal st1) := by
    have h := runUtfAssign4Expr p o (fuel - 1) pbytes n rest c 0 0x80 0xBF 4 i
      (by omega) (by decide)
    simpa [st0, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 (utfAssignLo 0x90)) =
      .ex (.normal st2) := by
    have h := runUtfAssignLoStmt p o (fuel - 1) pbytes n rest c 4 0x80 0xBF 0x90 i
      (by omega) (by decide)
    simpa [st1, st2] using h
  have h := runUtf_stmt_seq p o (fuel - 1) st0 s100
    (.assign s100 4 (.intLit s100 Ty.u64 4)) (utfAssignLo 0x90) st1
    (.ex (.normal st2)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfArmBlockF0, st0, st2] using h

private theorem runUtfArmBlockF4 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c i : Nat) (hF : 8 ≤ fuel) :
    runTask p o fuel
      (.stmt (utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i)
        utfArmBlockF4) =
    .ex (.normal (utfState pbytes n (utfE4 rest c 4 0x80 0x8F) i)) := by
  let st0 := utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i
  let st1 := utfState pbytes n (utfE4 rest c 4 0x80 0xBF) i
  let st2 := utfState pbytes n (utfE4 rest c 4 0x80 0x8F) i
  have ha : runTask p o (fuel - 1)
      (.stmt st0 (.assign s100 4 (.intLit s100 Ty.u64 4))) =
      .ex (.normal st1) := by
    have h := runUtfAssign4Expr p o (fuel - 1) pbytes n rest c 0 0x80 0xBF 4 i
      (by omega) (by decide)
    simpa [st0, st1] using h
  have hb : runTask p o (fuel - 1) (.stmt st1 (utfAssignHi 0x8F)) =
      .ex (.normal st2) := by
    have h := runUtfAssignHiStmt p o (fuel - 1) pbytes n rest c 4 0x80 0xBF 0x8F i
      (by omega) (by decide)
    simpa [st1, st2] using h
  have h := runUtf_stmt_seq p o (fuel - 1) st0 s100
    (.assign s100 4 (.intLit s100 Ty.u64 4)) (utfAssignHi 0x8F) st1
    (.ex (.normal st2)) ha hb
  rw [show fuel - 1 + 1 = fuel by omega] at h
  simpa [utfArmBlockF4, st0, st2] using h

private def utfPreState (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c i : Nat) : State :=
  utfState pbytes n (utfE4 rest c 0 0x80 0xBF) i

private def utfPostState (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c i : Nat) (lead : ShortUtf8Lead) : State :=
  utfState pbytes n (utfE4 rest c lead.need lead.lo.toNat lead.hi.toNat) i

private theorem runUtfSwitch (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (cByte : UInt8) (i : Nat) (hF : 100 ≤ F) :
    match shortUtf8Lead cByte with
    | none =>
        ∃ st', st'.defers = [] ∧
          runTask p o F
            (.stmt (utfPreState pbytes n rest cByte.toNat i)
              utfSwitchStmt) =
            .ex (.returned (.scalar (.bool false)) st')
    | some lead =>
        runTask p o F
          (.stmt (utfPreState pbytes n rest cByte.toNat i)
            utfSwitchStmt) =
          .ex (.normal
            (utfPostState pbytes n rest cByte.toNat i lead)) := by
  let c := cByte.toNat
  let st0 := utfPreState pbytes n rest c i
  have h3 : Env.lookup st0.env 3 =
      some ⟨3, utfCVal c, .const⟩ := by
    simpa [st0, utfPreState, utfState, utfCVal] using
      utfE4_lookup3 n i rest c 0 0x80 0xBF
  have hscrut : runTask p o (F - 1) (.expr st0 utfCExpr) =
      .ev (.ok (utfCVal c) st0) :=
    runExprAt_local p o (F - 1) st0 3 Ty.u8
      ⟨3, utfCVal c, .const⟩ (by omega) h3
  have hsw := runUtf_stmt_switch p o (F - 1) st0 s100 utfCExpr
    utfSwitchArms (some utfRetFalse) (utfCVal c) st0 hscrut
  rw [show F - 1 + 1 = F by omega] at hsw
  by_cases h1 : 0xC2 ≤ c ∧ c ≤ 0xDF
  · have hlead : shortUtf8Lead cByte = some ⟨2, 0x80, 0xBF⟩ := by
      unfold shortUtf8Lead
      change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _ else _) = _
      rw [if_pos h1]
    have hsel : firstArm utfSwitchArms (utfCVal c) =
        some (utfAssignNeed 2) := by
      have hd : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = true := decide_eq_true h1
      simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?, hd]
    rw [hlead]
    rw [hsel] at hsw
    have harm := runUtfAssignNeedStmt p o (F - 1) pbytes n rest c 0 0x80 0xBF
      2 i (by omega) (by decide)
    simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
  · by_cases h2 : c = 0xE0
    · have hlead : shortUtf8Lead cByte = some ⟨3, 0xA0, 0xBF⟩ := by
        unfold shortUtf8Lead
        change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
          else if cByte.toNat = 0xE0 then _ else _) = _
        rw [if_neg h1, if_pos h2]
      have hsel : firstArm utfSwitchArms (utfCVal c) =
          some utfArmBlockE0 := by
        have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
        have hd2 : decide (c = 0xE0) = true := decide_eq_true h2
        simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?, hd1, hd2]
      rw [hlead]
      rw [hsel] at hsw
      have harm := runUtfArmBlockE0 p o (F - 1) pbytes n rest c i (by omega)
      simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
    · by_cases h3 : 0xE1 ≤ c ∧ c ≤ 0xEC
      · have hlead : shortUtf8Lead cByte = some ⟨3, 0x80, 0xBF⟩ := by
          unfold shortUtf8Lead
          change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
            else if cByte.toNat = 0xE0 then _
            else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _ else _) = _
          rw [if_neg h1, if_neg h2, if_pos h3]
        have hsel : firstArm utfSwitchArms (utfCVal c) =
            some (utfAssignNeed 3) := by
          have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
          have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
          have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = true := decide_eq_true h3
          simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?, hd1, hd2, hd3]
        rw [hlead]
        rw [hsel] at hsw
        have harm := runUtfAssignNeedStmt p o (F - 1) pbytes n rest c 0 0x80 0xBF
          3 i (by omega) (by decide)
        simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
      · by_cases h4 : c = 0xED
        · have hlead : shortUtf8Lead cByte = some ⟨3, 0x80, 0x9F⟩ := by
            unfold shortUtf8Lead
            change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
              else if cByte.toNat = 0xE0 then _
              else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _
              else if cByte.toNat = 0xED then _ else _) = _
            rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hsel : firstArm utfSwitchArms (utfCVal c) =
              some utfArmBlockED := by
            have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
            have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
            have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = false := decide_eq_false h3
            have hd4 : decide (c = 0xED) = true := decide_eq_true h4
            simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?, hd1, hd2, hd3, hd4]
          rw [hlead]
          rw [hsel] at hsw
          have harm := runUtfArmBlockED p o (F - 1) pbytes n rest c i (by omega)
          simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
        · by_cases h5 : 0xEE ≤ c ∧ c ≤ 0xEF
          · have hlead : shortUtf8Lead cByte = some ⟨3, 0x80, 0xBF⟩ := by
              unfold shortUtf8Lead
              change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
                else if cByte.toNat = 0xE0 then _
                else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _
                else if cByte.toNat = 0xED then _
                else if 0xEE <= cByte.toNat ∧ cByte.toNat <= 0xEF then _ else _) = _
              rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            have hsel : firstArm utfSwitchArms (utfCVal c) =
                some (utfAssignNeed 3) := by
              have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
              have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
              have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = false := decide_eq_false h3
              have hd4 : decide (c = 0xED) = false := decide_eq_false h4
              have hd5 : decide (0xEE ≤ c ∧ c ≤ 0xEF) = true := decide_eq_true h5
              simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?,
                hd1, hd2, hd3, hd4, hd5]
            rw [hlead]
            rw [hsel] at hsw
            have harm := runUtfAssignNeedStmt p o (F - 1) pbytes n rest c 0 0x80 0xBF
              3 i (by omega) (by decide)
            simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
          · by_cases h6 : c = 0xF0
            · have hlead : shortUtf8Lead cByte = some ⟨4, 0x90, 0xBF⟩ := by
                unfold shortUtf8Lead
                change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
                  else if cByte.toNat = 0xE0 then _
                  else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _
                  else if cByte.toNat = 0xED then _
                  else if 0xEE <= cByte.toNat ∧ cByte.toNat <= 0xEF then _
                  else if cByte.toNat = 0xF0 then _ else _) = _
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
              have hsel : firstArm utfSwitchArms (utfCVal c) =
                  some utfArmBlockF0 := by
                have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
                have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
                have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = false := decide_eq_false h3
                have hd4 : decide (c = 0xED) = false := decide_eq_false h4
                have hd5 : decide (0xEE ≤ c ∧ c ≤ 0xEF) = false := decide_eq_false h5
                have hd6 : decide (c = 0xF0) = true := decide_eq_true h6
                simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?,
                  hd1, hd2, hd3, hd4, hd5, hd6]
              rw [hlead]
              rw [hsel] at hsw
              have harm := runUtfArmBlockF0 p o (F - 1) pbytes n rest c i (by omega)
              simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
            · by_cases h7 : 0xF1 ≤ c ∧ c ≤ 0xF3
              · have hlead : shortUtf8Lead cByte = some ⟨4, 0x80, 0xBF⟩ := by
                  unfold shortUtf8Lead
                  change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
                    else if cByte.toNat = 0xE0 then _
                    else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _
                    else if cByte.toNat = 0xED then _
                    else if 0xEE <= cByte.toNat ∧ cByte.toNat <= 0xEF then _
                    else if cByte.toNat = 0xF0 then _
                    else if 0xF1 <= cByte.toNat ∧ cByte.toNat <= 0xF3 then _ else _) = _
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                    if_neg h6, if_pos h7]
                have hsel : firstArm utfSwitchArms (utfCVal c) =
                    some (utfAssignNeed 4) := by
                  have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
                  have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
                  have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = false := decide_eq_false h3
                  have hd4 : decide (c = 0xED) = false := decide_eq_false h4
                  have hd5 : decide (0xEE ≤ c ∧ c ≤ 0xEF) = false := decide_eq_false h5
                  have hd6 : decide (c = 0xF0) = false := decide_eq_false h6
                  have hd7 : decide (0xF1 ≤ c ∧ c ≤ 0xF3) = true := decide_eq_true h7
                  simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?,
                    hd1, hd2, hd3, hd4, hd5, hd6, hd7]
                rw [hlead]
                rw [hsel] at hsw
                have harm := runUtfAssignNeedStmt p o (F - 1) pbytes n rest c 0 0x80 0xBF
                  4 i (by omega) (by decide)
                simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
              · by_cases h8 : c = 0xF4
                · have hlead : shortUtf8Lead cByte = some ⟨4, 0x80, 0x8F⟩ := by
                    unfold shortUtf8Lead
                    change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
                      else if cByte.toNat = 0xE0 then _
                      else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _
                      else if cByte.toNat = 0xED then _
                      else if 0xEE <= cByte.toNat ∧ cByte.toNat <= 0xEF then _
                      else if cByte.toNat = 0xF0 then _
                      else if 0xF1 <= cByte.toNat ∧ cByte.toNat <= 0xF3 then _
                      else if cByte.toNat = 0xF4 then _ else _) = _
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                      if_neg h6, if_neg h7, if_pos h8]
                  have hsel : firstArm utfSwitchArms (utfCVal c) =
                      some utfArmBlockF4 := by
                    have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
                    have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
                    have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = false := decide_eq_false h3
                    have hd4 : decide (c = 0xED) = false := decide_eq_false h4
                    have hd5 : decide (0xEE ≤ c ∧ c ≤ 0xEF) = false := decide_eq_false h5
                    have hd6 : decide (c = 0xF0) = false := decide_eq_false h6
                    have hd7 : decide (0xF1 ≤ c ∧ c ≤ 0xF3) = false := decide_eq_false h7
                    have hd8 : decide (c = 0xF4) = true := decide_eq_true h8
                    simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?,
                      hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]
                  rw [hlead]
                  rw [hsel] at hsw
                  have harm := runUtfArmBlockF4 p o (F - 1) pbytes n rest c i (by omega)
                  simpa [st0, utfPreState, utfPostState, utfSwitchStmt, c] using hsw.trans harm
                · have hlead : shortUtf8Lead cByte = none := by
                    unfold shortUtf8Lead
                    change (if 0xC2 <= cByte.toNat ∧ cByte.toNat <= 0xDF then _
                      else if cByte.toNat = 0xE0 then _
                      else if 0xE1 <= cByte.toNat ∧ cByte.toNat <= 0xEC then _
                      else if cByte.toNat = 0xED then _
                      else if 0xEE <= cByte.toNat ∧ cByte.toNat <= 0xEF then _
                      else if cByte.toNat = 0xF0 then _
                      else if 0xF1 <= cByte.toNat ∧ cByte.toNat <= 0xF3 then _
                      else if cByte.toNat = 0xF4 then _ else _) = none
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                      if_neg h6, if_neg h7, if_neg h8]
                  have hsel : firstArm utfSwitchArms (utfCVal c) = none := by
                    have hd1 : decide (0xC2 ≤ c ∧ c ≤ 0xDF) = false := decide_eq_false h1
                    have hd2 : decide (c = 0xE0) = false := decide_eq_false h2
                    have hd3 : decide (0xE1 ≤ c ∧ c ≤ 0xEC) = false := decide_eq_false h3
                    have hd4 : decide (c = 0xED) = false := decide_eq_false h4
                    have hd5 : decide (0xEE ≤ c ∧ c ≤ 0xEF) = false := decide_eq_false h5
                    have hd6 : decide (c = 0xF0) = false := decide_eq_false h6
                    have hd7 : decide (0xF1 ≤ c ∧ c ≤ 0xF3) = false := decide_eq_false h7
                    have hd8 : decide (c = 0xF4) = false := decide_eq_false h8
                    simp [utfSwitchArms, firstArm, Pat.matches, utfCVal, Val.asNat?,
                      hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8]
                  rw [hlead]
                  rw [hsel] at hsw
                  refine ⟨st0, ?_, ?_⟩
                  · simp [st0, utfPreState, utfState, initialState]
                  · simpa [st0, utfPreState, utfSwitchStmt, c] using
                      hsw.trans (runUtfRetFalse p o (F - 1) st0 (by omega))

private theorem runUtfCondK (p : Program) (o : ExternOracle)
    (F : Nat) (st : State) (k need : Nat)
    (hF : 3 ≤ F)
    (h8 : Env.lookup st.env 8 = some ⟨8, .scalar (.int false 64 k), .var⟩)
    (h4 : Env.lookup st.env 4 = some ⟨4, .scalar (.int false 64 need), .var⟩) :
    runTask p o F (.expr st utfCondK) =
      .ev (.ok (.scalar (.bool (decide (k < need)))) st) := by
  have hlocK : runTask p o (F - 1) (.expr st utfKExpr) =
      .ev (.ok (.scalar (.int false 64 k)) st) :=
    runExprAt_local p o (F - 1) st 8 Ty.u64
      ⟨8, .scalar (.int false 64 k), .var⟩ (by omega) h8
  have hlocN : runTask p o (F - 1) (.expr st utfNeedExpr) =
      .ev (.ok (.scalar (.int false 64 need)) st) :=
    runExprAt_local p o (F - 1) st 4 Ty.u64
      ⟨4, .scalar (.int false 64 need), .var⟩ (by omega) h4
  have h := runExprAt_binop p o F st .bool .lt utfKExpr utfNeedExpr
    (.scalar (.int false 64 k)) (.scalar (.int false 64 need))
    (.scalar (.bool (decide (k < need)))) (by omega) hlocK hlocN
    (evalBin_lt_int 64 k need)
  simpa [utfCondK, utfKExpr, utfNeedExpr] using h

/-! ### Inner continuation-byte loop -/

private def utfGood (pbytes : Nat → UInt8) (i k : Nat) : Bool :=
  decide (((pbytes (i + k)).toNat &&& 0xC0) = 0x80)

private def utfContAux (pbytes : Nat → UInt8) (i : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, k =>
      if utfGood pbytes i k then utfContAux pbytes i m (k + 1) else false

private def utfKState (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second : Nat) (lead : ShortUtf8Lead) (i k : Nat) : State :=
  utfState pbytes n (utfKExtra rest c second lead k) i

private theorem runUtfInnerIf_return (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second i k : Nat) (lead : ShortUtf8Lead)
    (hF : 16 ≤ F) (hrest : utfExtraOk rest)
    (hsum : i + k < 2 ^ 64) (hin : i + k < n)
    (hbad : utfGood pbytes i k = false) :
    runTask p o F (.stmt (utfKState pbytes n rest c second lead i k)
        utfInnerIf) =
      .ex (.returned (.scalar (.bool false))
        (utfKState pbytes n rest c second lead i k)) := by
  let st := utfKState pbytes n rest c second lead i k
  have h0 : Env.lookup st.env 0 = some ⟨0, shortUtf8PVal, .const⟩ := by
    have hok := utfK_extraOk rest c second lead k hrest
    simpa [st, utfKState, utfState] using utfEnv_lookup0 n _ i hok
  have h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    have hok := utfK_extraOk rest c second lead k hrest
    simpa [st, utfKState, utfState] using utfEnv_lookup2 n _ i hok
  have h8 : Env.lookup st.env 8 = some ⟨8, .scalar (.int false 64 k), .var⟩ := by
    simpa [st, utfKState, utfState] using
      utfK_lookup8 n i rest c second lead k
  have hcond0 := runUtfCondInner p o (F - 2) st pbytes n i k (by omega)
    (by rfl) h0 h2 h8 hsum hin
  have hne : ¬ (((pbytes (i + k)).toNat &&& 0xC0) = 0x80) :=
    of_decide_eq_false (by simpa [utfGood] using hbad)
  have hdec : decide (((pbytes (i + k)).toNat &&& 0xC0) ≠ 0x80) = true :=
    decide_eq_true hne
  have hcond : runTask p o (F - 2) (.expr st utfCondInner) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [hdec] using hcond0
  have hret : runTask p o (F - 2) (.stmt st utfRetFalse) =
      .ex (.returned (.scalar (.bool false)) st) :=
    runUtfRetFalse p o (F - 2) st (by omega)
  have hite : runTask p o (F - 1)
      (.stmt st (.ite s100 utfCondInner utfRetFalse utfSkip)) =
      .ex (.returned (.scalar (.bool false)) st) := by
    have h := runUtf_stmt_ite_true p o (F - 2) st s100 utfCondInner
      utfRetFalse utfSkip (.ex (.returned (.scalar (.bool false)) st))
      hcond hret
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have h := runUtf_stmt_seq_returned p o (F - 1) st s100
    (.ite s100 utfCondInner utfRetFalse utfSkip) utfSkip
    (.scalar (.bool false)) st hite
  rw [show F - 1 + 1 = F by omega] at h
  simpa [utfInnerIf, st] using h

private theorem runUtfInnerIf_normal (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second i k : Nat) (lead : ShortUtf8Lead)
    (hF : 16 ≤ F) (hrest : utfExtraOk rest)
    (hsum : i + k < 2 ^ 64) (hin : i + k < n)
    (hgood : utfGood pbytes i k = true) :
    runTask p o F (.stmt (utfKState pbytes n rest c second lead i k)
        utfInnerIf) =
      .ex (.normal (utfKState pbytes n rest c second lead i k)) := by
  let st := utfKState pbytes n rest c second lead i k
  have h0 : Env.lookup st.env 0 = some ⟨0, shortUtf8PVal, .const⟩ := by
    have hok := utfK_extraOk rest c second lead k hrest
    simpa [st, utfKState, utfState] using utfEnv_lookup0 n _ i hok
  have h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    have hok := utfK_extraOk rest c second lead k hrest
    simpa [st, utfKState, utfState] using utfEnv_lookup2 n _ i hok
  have h8 : Env.lookup st.env 8 = some ⟨8, .scalar (.int false 64 k), .var⟩ := by
    simpa [st, utfKState, utfState] using
      utfK_lookup8 n i rest c second lead k
  have hcond0 := runUtfCondInner p o (F - 2) st pbytes n i k (by omega)
    (by rfl) h0 h2 h8 hsum hin
  have heq : (((pbytes (i + k)).toNat &&& 0xC0) = 0x80) :=
    of_decide_eq_true (by simpa [utfGood] using hgood)
  have hdec : decide (((pbytes (i + k)).toNat &&& 0xC0) ≠ 0x80) = false :=
    decide_eq_false (fun hne => hne heq)
  have hcond : runTask p o (F - 2) (.expr st utfCondInner) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [hdec] using hcond0
  have hskip2 : runTask p o (F - 2) (.stmt st utfSkip) =
      .ex (.normal st) :=
    runUtfSkip p o (F - 2) st (by omega)
  have hite : runTask p o (F - 1)
      (.stmt st (.ite s100 utfCondInner utfRetFalse utfSkip)) =
      .ex (.normal st) := by
    have h := runUtf_stmt_ite_false p o (F - 2) st s100 utfCondInner
      utfRetFalse utfSkip (.ex (.normal st)) hcond hskip2
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have hskip1 : runTask p o (F - 1) (.stmt st utfSkip) =
      .ex (.normal st) :=
    runUtfSkip p o (F - 1) st (by omega)
  have h := runUtf_stmt_seq p o (F - 1) st s100
    (.ite s100 utfCondInner utfRetFalse utfSkip) utfSkip st
    (.ex (.normal st)) hite hskip1
  rw [show F - 1 + 1 = F by omega] at h
  simpa [utfInnerIf, st] using h

private theorem runUtfInnerBody_return (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second i k : Nat) (lead : ShortUtf8Lead)
    (hF : 20 ≤ F) (hrest : utfExtraOk rest)
    (hsum : i + k < 2 ^ 64) (hin : i + k < n)
    (hbad : utfGood pbytes i k = false) :
    runTask p o F
      (.stmt (utfKState pbytes n rest c second lead i k)
        (.seq s100 utfInnerIf utfContK)) =
      .ex (.returned (.scalar (.bool false))
        (utfKState pbytes n rest c second lead i k)) := by
  let st := utfKState pbytes n rest c second lead i k
  have hinner : runTask p o (F - 1) (.stmt st utfInnerIf) =
      .ex (.returned (.scalar (.bool false)) st) :=
    runUtfInnerIf_return p o (F - 1) pbytes n rest c second i k lead
      (by omega) hrest hsum hin hbad
  have h := runUtf_stmt_seq_returned p o (F - 1) st s100
    utfInnerIf utfContK (.scalar (.bool false)) st hinner
  rw [show F - 1 + 1 = F by omega] at h
  simpa [st] using h

private theorem runUtfInnerBody_normal (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second i k : Nat) (lead : ShortUtf8Lead)
    (hF : 20 ≤ F) (hrest : utfExtraOk rest)
    (hsum : i + k < 2 ^ 64) (hin : i + k < n)
    (hksafe : k + 1 < 2 ^ 64)
    (hgood : utfGood pbytes i k = true) :
    runTask p o F
      (.stmt (utfKState pbytes n rest c second lead i k)
        (.seq s100 utfInnerIf utfContK)) =
      .ex (.normal
        (utfKState pbytes n rest c second lead i (k + 1))) := by
  let st := utfKState pbytes n rest c second lead i k
  let st1 := utfKState pbytes n rest c second lead i (k + 1)
  have hinner : runTask p o (F - 1) (.stmt st utfInnerIf) =
      .ex (.normal st) :=
    runUtfInnerIf_normal p o (F - 1) pbytes n rest c second i k lead
      (by omega) hrest hsum hin hgood
  have h8 : Env.lookup st.env 8 =
      some ⟨8, .scalar (.int false 64 k), .var⟩ := by
    simpa [st, utfKState, utfState] using
      utfK_lookup8 n i rest c second lead k
  have hrhs : runTask p o (F - 3)
      (.expr st (.binop s100 Ty.u64 .add utfKExpr
        (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (k + 1))) st) :=
    runUtfAddK1 p o (F - 3) st k (by omega) h8 hksafe
  have hassign0 := runUtf_stmt_assign p o (F - 3) st s100 8
    (.binop s100 Ty.u64 .add utfKExpr (.intLit s100 Ty.u64 1))
    (.scalar (.int false 64 (k + 1))) st
    (utfEnv n (utfKExtra rest c second lead (k + 1)) i) hrhs
    (by
      have h := utfK_assign8 n i rest c second lead k (k + 1)
      simpa [st, utfKState, utfState] using h)
  rw [show F - 3 + 1 = F - 2 by omega] at hassign0
  have hassign : runTask p o (F - 2)
      (.stmt st (.assign s100 8
        (.binop s100 Ty.u64 .add utfKExpr (.intLit s100 Ty.u64 1)))) =
      .ex (.normal st1) := by
    simpa [st1, st, utfKState, utfState] using hassign0
  have hskip : runTask p o (F - 2) (.stmt st1 utfSkip) =
      .ex (.normal st1) :=
    runUtfSkip p o (F - 2) st1 (by omega)
  have hcont : runTask p o (F - 1) (.stmt st utfContK) =
      .ex (.normal st1) := by
    have h := runUtf_stmt_seq p o (F - 2) st s100
      (.assign s100 8
        (.binop s100 Ty.u64 .add utfKExpr (.intLit s100 Ty.u64 1)))
      utfSkip st1 (.ex (.normal st1)) hassign hskip
    rw [show F - 2 + 1 = F - 1 by omega] at h
    simpa [utfContK] using h
  have h := runUtf_stmt_seq p o (F - 1) st s100 utfInnerIf utfContK
    st (.ex (.normal st1)) hinner hcont
  rw [show F - 1 + 1 = F by omega] at h
  simpa [st, st1] using h

private theorem runUtfInnerLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second : Nat) (lead : ShortUtf8Lead) (i : Nat)
    (hbound : n + 4 < 2 ^ 64) (hrest : utfExtraOk rest)
    (hneed4 : lead.need ≤ 4) (hib : i + lead.need ≤ n) :
    ∀ (m k : Nat), k + m = lead.need → 2 ≤ k → k ≤ lead.need →
      ∀ (fuel : Nat), 30 + m ≤ fuel →
      (utfContAux pbytes i m k = true →
        runTask p o fuel
          (.loop (utfKState pbytes n rest c second lead i k)
            utfCondK none (.seq s100 utfInnerIf utfContK)) =
          .ex (.normal
            (utfKState pbytes n rest c second lead i lead.need))) ∧
      (utfContAux pbytes i m k = false →
        ∃ st', st'.defers = [] ∧
          runTask p o fuel
            (.loop (utfKState pbytes n rest c second lead i k)
              utfCondK none (.seq s100 utfInnerIf utfContK)) =
            .ex (.returned (.scalar (.bool false)) st')) := by
  intro m
  induction m with
  | zero =>
      intro k hkm hk2 hkle fuel hfuel
      have hk_eq : k = lead.need := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      let st := utfKState pbytes n rest c second lead i k
      have h8 : Env.lookup st.env 8 =
          some ⟨8, .scalar (.int false 64 k), .var⟩ := by
        simpa [st, utfKState, utfState] using
          utfK_lookup8 n i rest c second lead k
      have h4 : Env.lookup st.env 4 =
          some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
        simpa [st, utfKState, utfState] using
          utfK_lookup4 n i rest c second lead k
      have hcond0 := runUtfCondK p o F st k lead.need (by omega) h8 h4
      have hnot : ¬ k < lead.need := by omega
      have hcond : runTask p o F (.expr st utfCondK) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [decide_eq_false hnot] using hcond0
      have hloop := runUtf_loop_false p o F st utfCondK
        (.seq s100 utfInnerIf utfContK) hcond
      refine ⟨?_, ?_⟩
      · intro _
        have hstate : utfKState pbytes n rest c second lead i lead.need = st := by
          simp [st, hk_eq]
        rw [hstate]
        exact hloop
      · intro hfalse
        simp [utfContAux] at hfalse
  | succ m ih =>
      intro k hkm hk2 hkle fuel hfuel
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hklt : k < lead.need := by omega
      let st := utfKState pbytes n rest c second lead i k
      have h8 : Env.lookup st.env 8 =
          some ⟨8, .scalar (.int false 64 k), .var⟩ := by
        simpa [st, utfKState, utfState] using
          utfK_lookup8 n i rest c second lead k
      have h4 : Env.lookup st.env 4 =
          some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
        simpa [st, utfKState, utfState] using
          utfK_lookup4 n i rest c second lead k
      have hcond0 := runUtfCondK p o F st k lead.need (by omega) h8 h4
      have hcond : runTask p o F (.expr st utfCondK) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [decide_eq_true hklt] using hcond0
      have hsum : i + k < 2 ^ 64 := by omega
      have hin : i + k < n := by omega
      have hksafe : k + 1 < 2 ^ 64 := by omega
      have hkm1 : (k + 1) + m = lead.need := by omega
      have hrec := ih (k + 1) hkm1 (by omega) (by omega) F (by omega)
      by_cases hgood : utfGood pbytes i k = true
      · have hbody : runTask p o F
            (.stmt st (.seq s100 utfInnerIf utfContK)) =
            .ex (.normal
              (utfKState pbytes n rest c second lead i (k + 1))) :=
          runUtfInnerBody_normal p o F pbytes n rest c second i k lead
            (by omega) hrest hsum hin hksafe hgood
        have hstep := runUtf_loop_normal p o F st utfCondK
          (.seq s100 utfInnerIf utfContK)
          (utfKState pbytes n rest c second lead i (k + 1)) hcond hbody
        refine ⟨?_, ?_⟩
        · intro htrue
          have htrue' : utfContAux pbytes i m (k + 1) = true := by
            simpa [utfContAux, hgood] using htrue
          have hr := hrec.1 htrue'
          rw [hstep]
          exact hr
        · intro hfalse
          have hfalse' : utfContAux pbytes i m (k + 1) = false := by
            simpa [utfContAux, hgood] using hfalse
          obtain ⟨st', hdef, hr⟩ := hrec.2 hfalse'
          exact ⟨st', hdef, by rw [hstep]; exact hr⟩
      · have hbad : utfGood pbytes i k = false := by
          cases hg : utfGood pbytes i k <;> simp_all
        have hbody : runTask p o F
            (.stmt st (.seq s100 utfInnerIf utfContK)) =
            .ex (.returned (.scalar (.bool false)) st) :=
          runUtfInnerBody_return p o F pbytes n rest c second i k lead
            (by omega) hrest hsum hin hbad
        have hstep := runUtf_loop_returned p o F st utfCondK
          (.seq s100 utfInnerIf utfContK) (.scalar (.bool false)) st
          hcond hbody
        refine ⟨?_, ?_⟩
        · intro htrue
          simp [utfContAux, hbad] at htrue
        · intro _
          exact ⟨st, by simp [st, utfKState, utfState, initialState], hstep⟩

private theorem shortUtf8Cont_eq_contAux (pbytes : Nat → UInt8) (i need : Nat)
    (h2 : 2 ≤ need) (h4 : need ≤ 4) :
    shortUtf8Cont pbytes i need = utfContAux pbytes i (need - 2) 2 := by
  have hn : need = 2 ∨ need = 3 ∨ need = 4 := by omega
  rcases hn with rfl | rfl | rfl
  · simp [shortUtf8Cont, utfContAux]
  · simp [shortUtf8Cont, utfContAux, utfGood]
  · simp [shortUtf8Cont, utfContAux, utfGood, List.range, List.range.loop,
      Nat.add_assoc]

private def utfFinalState (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (c second : Nat) (lead : ShortUtf8Lead) (i : Nat) : State :=
  utfState pbytes n (utfKExtra rest c second lead lead.need) (i + lead.need)

private theorem runUtfIfLen_ok (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (cByte : UInt8) (lead : ShortUtf8Lead) (i : Nat)
    (hF : 120 ≤ F) (hrest : utfExtraOk rest)
    (hbound : n + 4 < 2 ^ 64)
    (h2 : 2 ≤ lead.need) (h4 : lead.need ≤ 4)
    (hlen : i + lead.need ≤ n)
    (hsecond : ¬ ((pbytes (i + 1)).toNat < lead.lo.toNat ∨
      lead.hi.toNat < (pbytes (i + 1)).toNat))
    (hcont : shortUtf8Cont pbytes i lead.need = true) :
    runTask p o F
      (.stmt (utfPostState pbytes n rest cByte.toNat i lead) utfIfLen) =
      .ex (.normal (utfFinalState pbytes n rest cByte.toNat
        (pbytes (i + 1)).toNat lead i)) := by
  let c := cByte.toNat
  let second := (pbytes (i + 1)).toNat
  let extraS := utfE4 rest c lead.need lead.lo.toNat lead.hi.toNat
  let st0 := utfPostState pbytes n rest c i lead
  have hokS : utfExtraOk extraS :=
    utfE4_extraOk rest c lead.need lead.lo.toNat lead.hi.toNat hrest
  have h1S : Env.lookup st0.env 1 =
      some ⟨1, shortUtf8NVal n, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup1 n extraS i hokS
  have h2S : Env.lookup st0.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup2 n extraS i hokS
  have h4S : Env.lookup st0.env 4 =
      some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfE4_lookup4 n i rest c lead.need lead.lo.toNat lead.hi.toNat
  have hsafe : i + lead.need < 2 ^ 64 := by omega
  have hcondLen0 := runUtfCondLen p o (F - 2) st0 n i lead.need
    (by omega) h1S h2S h4S hsafe
  have hnotLen : ¬ n < i + lead.need := by omega
  have hdecLen : decide (n < i + lead.need) = false :=
    decide_eq_false hnotLen
  have hcondLen : runTask p o (F - 2) (.expr st0 utfCondLen) =
      .ev (.ok (.scalar (.bool false)) st0) := by
    simpa [hdecLen] using hcondLen0
  have hskipLen : runTask p o (F - 2) (.stmt st0 utfSkip) =
      .ex (.normal st0) :=
    runUtfSkip p o (F - 2) st0 (by omega)
  have hiteLen : runTask p o (F - 1)
      (.stmt st0 (.ite s100 utfCondLen utfRetFalse utfSkip)) =
      .ex (.normal st0) := by
    have h := runUtf_stmt_ite_false p o (F - 2) st0 s100 utfCondLen
      utfRetFalse utfSkip (.ex (.normal st0)) hcondLen hskipLen
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have hi1n : i + 1 < n := by omega
  have hi164 : i + 1 < 2 ^ 64 := by omega
  have h0S : Env.lookup st0.env 0 =
      some ⟨0, shortUtf8PVal, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup0 n extraS i hokS
  have hidxSecond := runUtfIdxSecond p o (F - 2) st0 pbytes n i
    (by omega) (by rfl) h0S h2S hi164 hi1n
  let st7 := utfState pbytes n
    (⟨7, .scalar (.int false 8 second), .const⟩ :: extraS) i
  have hst7eq : { st0 with
      env := ⟨7, .scalar (.int false 8 second), .const⟩ :: st0.env } = st7 := by
    simp [st7, st0, extraS, utfPostState, utfState, utfEnv]
  have h7 : Env.lookup st7.env 7 =
      some ⟨7, utfCVal second, .const⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup7 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have h5 : Env.lookup st7.env 5 =
      some ⟨5, utfCVal lead.lo.toNat, .var⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup5 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have h6 : Env.lookup st7.env 6 =
      some ⟨6, utfCVal lead.hi.toNat, .var⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup6 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have hcondSecond0 := runUtfCondSecond p o (F - 4) st7 second
    lead.lo.toNat lead.hi.toNat (by omega) h7 h5 h6
  have hnlt : ¬ second < lead.lo.toNat := fun h => hsecond (Or.inl h)
  have hngt : ¬ lead.hi.toNat < second := fun h => hsecond (Or.inr h)
  have hdecSecond :
      (decide (second < lead.lo.toNat) ||
        decide (lead.hi.toNat < second)) = false := by
    simp [decide_eq_false hnlt, decide_eq_false hngt]
  have hcondSecond : runTask p o (F - 4) (.expr st7 utfCondSecond) =
      .ev (.ok (.scalar (.bool false)) st7) := by
    simpa [hdecSecond] using hcondSecond0
  have hskipSecond : runTask p o (F - 4) (.stmt st7 utfSkip) =
      .ex (.normal st7) :=
    runUtfSkip p o (F - 4) st7 (by omega)
  have hiteSecond : runTask p o (F - 3)
      (.stmt st7 (.ite s100 utfCondSecond utfRetFalse utfSkip)) =
      .ex (.normal st7) := by
    have h := runUtf_stmt_ite_false p o (F - 4) st7 s100 utfCondSecond
      utfRetFalse utfSkip (.ex (.normal st7)) hcondSecond hskipSecond
    rwa [show F - 4 + 1 = F - 3 by omega] at h
  have hinit8 : runTask p o (F - 4)
      (.expr st7 (.intLit s100 Ty.u64 2)) =
      .ev (.ok (.scalar (.int false 64 2)) st7) :=
    runExprAt_intLit p o (F - 4) st7 Ty.u64 2 _
      (by omega) (ofIntAt_u64 2 (by decide))
  let extraK2 := utfKExtra rest c second lead 2
  let stK2 := utfKState pbytes n rest c second lead i 2
  let extraKN := utfKExtra rest c second lead lead.need
  let stKN := utfKState pbytes n rest c second lead i lead.need
  let stFinal := utfFinalState pbytes n rest c second lead i
  have hokK2 : utfExtraOk extraK2 := utfK_extraOk rest c second lead 2 hrest
  have hokKN : utfExtraOk extraKN :=
    utfK_extraOk rest c second lead lead.need hrest
  have hcontAux : utfContAux pbytes i (lead.need - 2) 2 = true := by
    have hs := shortUtf8Cont_eq_contAux pbytes i lead.need h2 h4
    rw [hs] at hcont
    exact hcont
  have hik : 2 + (lead.need - 2) = lead.need := by omega
  have hrec := (runUtfInnerLoop p o pbytes n rest c second lead i
    hbound hrest h4 hlen) (lead.need - 2) 2 hik
    (by decide) (by omega) (F - 6) (by omega)
  have hloopNormal : runTask p o (F - 6)
      (.loop stK2 utfCondK none (.seq s100 utfInnerIf utfContK)) =
      .ex (.normal stKN) := by
    have h := hrec.1 hcontAux
    simpa [stK2, stKN, extraK2, extraKN] using h
  have hwhileK : runTask p o (F - 5) (.stmt stK2 utfWhileK) =
      .ex (.normal stKN) := by
    have h := runUtf_stmt_while p o (F - 6) stK2 s100 utfCondK
      none (.seq s100 utfInnerIf utfContK)
    rw [show F - 6 + 1 = F - 5 by omega] at h
    exact h.trans hloopNormal
  have h2KN : Env.lookup stKN.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [stKN, extraKN, utfKState, utfState] using
      utfEnv_lookup2 n extraKN i hokKN
  have h4KN : Env.lookup stKN.env 4 =
      some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
    simpa [stKN, extraKN, utfKState, utfState] using
      utfK_lookup4 n i rest c second lead lead.need
  have hrhsAdd := runUtfAddINeed p o (F - 7) stKN i lead.need
    (by omega) h2KN h4KN hsafe
  have hassign2 := runUtf_stmt_assign p o (F - 7) stKN s100 2 utfAddINeed
    (.scalar (.int false 64 (i + lead.need))) stKN
    (utfEnv n extraKN (i + lead.need)) hrhsAdd
    (by
      have h := utfEnv_assign2 n extraKN i (i + lead.need) hokKN
      have hst : stKN.env = utfEnv n extraKN i := rfl
      rw [hst]
      exact h)
  rw [show F - 7 + 1 = F - 6 by omega] at hassign2
  have hassign2' : runTask p o (F - 6)
      (.stmt stKN (.assign s100 2 utfAddINeed)) = .ex (.normal stFinal) := by
    have hstate : ({ stKN with env := utfEnv n extraKN (i + lead.need) } :
        State) = stFinal := by
      simp [stFinal, utfFinalState, stKN, extraKN, utfKState, utfState, utfEnv]
    simpa [hstate] using hassign2
  have hskipAssign : runTask p o (F - 6) (.stmt stFinal utfSkip) =
      .ex (.normal stFinal) :=
    runUtfSkip p o (F - 6) stFinal (by omega)
  have hassignINeed : runTask p o (F - 5) (.stmt stKN utfAssignINeed) =
      .ex (.normal stFinal) := by
    have h := runUtf_stmt_seq p o (F - 6) stKN s100
      (.assign s100 2 utfAddINeed) utfSkip stFinal
      (.ex (.normal stFinal)) hassign2' hskipAssign
    rw [show F - 6 + 1 = F - 5 by omega] at h
    simpa [utfAssignINeed] using h
  have hafterK : runTask p o (F - 4) (.stmt stK2 utfAfterK) =
      .ex (.normal stFinal) := by
    have h := runUtf_stmt_seq p o (F - 5) stK2 s100 utfWhileK
      utfAssignINeed stKN (.ex (.normal stFinal)) hwhileK hassignINeed
    rw [show F - 5 + 1 = F - 4 by omega] at h
    simpa [utfAfterK] using h
  have hstK2eq : { st7 with
      env := ⟨8, .scalar (.int false 64 2), .var⟩ :: st7.env } = stK2 := by
    simp [stK2, utfKState, utfKExtra, utfE4, st7, extraS, utfState, utfEnv]
  have hvarK : runTask p o (F - 3) (.stmt st7 utfVarK) =
      .ex (.normal stFinal) := by
    have hbody : runTask p o (F - 4)
        (.stmt { st7 with
          env := ⟨8, .scalar (.int false 64 2), .var⟩ :: st7.env }
          utfAfterK) = .ex (.normal stFinal) := by
      rw [hstK2eq]
      exact hafterK
    have h := runUtf_stmt_decl p o (F - 4) st7 s100 .var 8 Ty.u64
      (.intLit s100 Ty.u64 2) utfAfterK
      (.scalar (.int false 64 2)) st7 (.ex (.normal stFinal))
      hinit8 hbody
    rwa [show F - 4 + 1 = F - 3 by omega] at h
  have hifSecond : runTask p o (F - 2) (.stmt st7 utfIfSecond) =
      .ex (.normal stFinal) := by
    have h := runUtf_stmt_seq p o (F - 3) st7 s100
      (.ite s100 utfCondSecond utfRetFalse utfSkip) utfVarK st7
      (.ex (.normal stFinal)) hiteSecond hvarK
    rw [show F - 3 + 1 = F - 2 by omega] at h
    simpa [utfIfSecond] using h
  have hidxSecond' : runTask p o (F - 2) (.expr st0 utfIdxSecond) =
      .ev (.ok (.scalar (.int false 8 second)) st0) := by
    simpa [second] using hidxSecond
  have hbody7 : runTask p o (F - 2)
      (.stmt { st0 with
        env := ⟨7, .scalar (.int false 8 second), .const⟩ :: st0.env }
        utfIfSecond) = .ex (.normal stFinal) := by
    rw [hst7eq]
    exact hifSecond
  have hconstSecond : runTask p o (F - 1) (.stmt st0 utfConstSecond) =
      .ex (.normal stFinal) := by
    have h := runUtf_stmt_decl p o (F - 2) st0 s100 .const 7 Ty.u8
      utfIdxSecond utfIfSecond (.scalar (.int false 8 second)) st0
      (.ex (.normal stFinal)) hidxSecond' hbody7
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have h := runUtf_stmt_seq p o (F - 1) st0 s100
    (.ite s100 utfCondLen utfRetFalse utfSkip) utfConstSecond st0
    (.ex (.normal stFinal)) hiteLen hconstSecond
  rw [show F - 1 + 1 = F by omega] at h
  simpa [utfIfLen, st0, stFinal] using h

private theorem runUtfIfLen_lenFail (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (cByte : UInt8) (lead : ShortUtf8Lead) (i : Nat)
    (hF : 40 ≤ F) (hrest : utfExtraOk rest)
    (hbound : n + 4 < 2 ^ 64) (hin : i < n)
    (h2 : 2 ≤ lead.need) (h4 : lead.need ≤ 4)
    (hbad : n < i + lead.need) :
    ∃ st', st'.defers = [] ∧
      runTask p o F
        (.stmt (utfPostState pbytes n rest cByte.toNat i lead) utfIfLen) =
        .ex (.returned (.scalar (.bool false)) st') := by
  let c := cByte.toNat
  let extraS := utfE4 rest c lead.need lead.lo.toNat lead.hi.toNat
  let st0 := utfPostState pbytes n rest c i lead
  have hokS : utfExtraOk extraS :=
    utfE4_extraOk rest c lead.need lead.lo.toNat lead.hi.toNat hrest
  have h1S : Env.lookup st0.env 1 =
      some ⟨1, shortUtf8NVal n, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup1 n extraS i hokS
  have h2S : Env.lookup st0.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup2 n extraS i hokS
  have h4S : Env.lookup st0.env 4 =
      some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfE4_lookup4 n i rest c lead.need lead.lo.toNat lead.hi.toNat
  have hsafe : i + lead.need < 2 ^ 64 := by omega
  have hcondLen0 := runUtfCondLen p o (F - 2) st0 n i lead.need
    (by omega) h1S h2S h4S hsafe
  have hdecLen : decide (n < i + lead.need) = true := decide_eq_true hbad
  have hcondLen : runTask p o (F - 2) (.expr st0 utfCondLen) =
      .ev (.ok (.scalar (.bool true)) st0) := by
    simpa [hdecLen] using hcondLen0
  have hret := runUtfRetFalse p o (F - 2) st0 (by omega)
  have hite : runTask p o (F - 1)
      (.stmt st0 (.ite s100 utfCondLen utfRetFalse utfSkip)) =
      .ex (.returned (.scalar (.bool false)) st0) := by
    have h := runUtf_stmt_ite_true p o (F - 2) st0 s100 utfCondLen
      utfRetFalse utfSkip (.ex (.returned (.scalar (.bool false)) st0))
      hcondLen hret
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have h := runUtf_stmt_seq_returned p o (F - 1) st0 s100
    (.ite s100 utfCondLen utfRetFalse utfSkip) utfConstSecond
    (.scalar (.bool false)) st0 hite
  rw [show F - 1 + 1 = F by omega] at h
  exact ⟨st0, by simp [st0, utfPostState, utfState, initialState],
    by simpa [utfIfLen, st0] using h⟩

private theorem runUtfIfLen_secondFail (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (cByte : UInt8) (lead : ShortUtf8Lead) (i : Nat)
    (hF : 120 ≤ F) (hrest : utfExtraOk rest)
    (hbound : n + 4 < 2 ^ 64)
    (h2 : 2 ≤ lead.need) (h4 : lead.need ≤ 4)
    (hlen : i + lead.need ≤ n)
    (hbadSecond : (pbytes (i + 1)).toNat < lead.lo.toNat ∨
      lead.hi.toNat < (pbytes (i + 1)).toNat) :
    ∃ st', st'.defers = [] ∧
      runTask p o F
        (.stmt (utfPostState pbytes n rest cByte.toNat i lead) utfIfLen) =
        .ex (.returned (.scalar (.bool false)) st') := by
  let c := cByte.toNat
  let second := (pbytes (i + 1)).toNat
  let extraS := utfE4 rest c lead.need lead.lo.toNat lead.hi.toNat
  let st0 := utfPostState pbytes n rest c i lead
  have hokS : utfExtraOk extraS :=
    utfE4_extraOk rest c lead.need lead.lo.toNat lead.hi.toNat hrest
  have h1S : Env.lookup st0.env 1 =
      some ⟨1, shortUtf8NVal n, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup1 n extraS i hokS
  have h2S : Env.lookup st0.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup2 n extraS i hokS
  have h4S : Env.lookup st0.env 4 =
      some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfE4_lookup4 n i rest c lead.need lead.lo.toNat lead.hi.toNat
  have h0S : Env.lookup st0.env 0 =
      some ⟨0, shortUtf8PVal, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup0 n extraS i hokS
  have hsafe : i + lead.need < 2 ^ 64 := by omega
  have hcondLen0 := runUtfCondLen p o (F - 2) st0 n i lead.need
    (by omega) h1S h2S h4S hsafe
  have hdecLen : decide (n < i + lead.need) = false :=
    decide_eq_false (by omega)
  have hcondLen : runTask p o (F - 2) (.expr st0 utfCondLen) =
      .ev (.ok (.scalar (.bool false)) st0) := by
    simpa [hdecLen] using hcondLen0
  have hskipLen := runUtfSkip p o (F - 2) st0 (by omega)
  have hiteLen : runTask p o (F - 1)
      (.stmt st0 (.ite s100 utfCondLen utfRetFalse utfSkip)) =
      .ex (.normal st0) := by
    have h := runUtf_stmt_ite_false p o (F - 2) st0 s100 utfCondLen
      utfRetFalse utfSkip (.ex (.normal st0)) hcondLen hskipLen
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have hi1n : i + 1 < n := by omega
  have hi164 : i + 1 < 2 ^ 64 := by omega
  have hidxSecond := runUtfIdxSecond p o (F - 2) st0 pbytes n i
    (by omega) (by rfl) h0S h2S hi164 hi1n
  let st7 := utfState pbytes n
    (⟨7, .scalar (.int false 8 second), .const⟩ :: extraS) i
  have hst7eq : { st0 with
      env := ⟨7, .scalar (.int false 8 second), .const⟩ :: st0.env } = st7 := by
    simp [st7, st0, extraS, utfPostState, utfState, utfEnv]
  have h7 : Env.lookup st7.env 7 =
      some ⟨7, utfCVal second, .const⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup7 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have h5 : Env.lookup st7.env 5 =
      some ⟨5, utfCVal lead.lo.toNat, .var⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup5 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have h6 : Env.lookup st7.env 6 =
      some ⟨6, utfCVal lead.hi.toNat, .var⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup6 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have hcondSecond0 := runUtfCondSecond p o (F - 4) st7 second
    lead.lo.toNat lead.hi.toNat (by omega) h7 h5 h6
  have hdecSecond :
      (decide (second < lead.lo.toNat) ||
        decide (lead.hi.toNat < second)) = true := by
    rcases hbadSecond with hb | hb
    · simp [second, decide_eq_true hb]
    · simp [second, decide_eq_true hb]
  have hcondSecond : runTask p o (F - 4) (.expr st7 utfCondSecond) =
      .ev (.ok (.scalar (.bool true)) st7) := by
    simpa [hdecSecond] using hcondSecond0
  have hret := runUtfRetFalse p o (F - 4) st7 (by omega)
  have hiteSecond : runTask p o (F - 3)
      (.stmt st7 (.ite s100 utfCondSecond utfRetFalse utfSkip)) =
      .ex (.returned (.scalar (.bool false)) st7) := by
    have h := runUtf_stmt_ite_true p o (F - 4) st7 s100 utfCondSecond
      utfRetFalse utfSkip (.ex (.returned (.scalar (.bool false)) st7))
      hcondSecond hret
    rwa [show F - 4 + 1 = F - 3 by omega] at h
  have hifSecond : runTask p o (F - 2) (.stmt st7 utfIfSecond) =
      .ex (.returned (.scalar (.bool false)) st7) := by
    have h := runUtf_stmt_seq_returned p o (F - 3) st7 s100
      (.ite s100 utfCondSecond utfRetFalse utfSkip) utfVarK
      (.scalar (.bool false)) st7 hiteSecond
    rw [show F - 3 + 1 = F - 2 by omega] at h
    simpa [utfIfSecond] using h
  have hidxSecond' : runTask p o (F - 2) (.expr st0 utfIdxSecond) =
      .ev (.ok (.scalar (.int false 8 second)) st0) := by
    simpa [second] using hidxSecond
  have hbody7 : runTask p o (F - 2)
      (.stmt { st0 with
        env := ⟨7, .scalar (.int false 8 second), .const⟩ :: st0.env }
        utfIfSecond) = .ex (.returned (.scalar (.bool false)) st7) := by
    rw [hst7eq]
    exact hifSecond
  have hconstSecond : runTask p o (F - 1) (.stmt st0 utfConstSecond) =
      .ex (.returned (.scalar (.bool false)) st7) := by
    have h := runUtf_stmt_decl p o (F - 2) st0 s100 .const 7 Ty.u8
      utfIdxSecond utfIfSecond (.scalar (.int false 8 second)) st0
      (.ex (.returned (.scalar (.bool false)) st7)) hidxSecond' hbody7
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have h := runUtf_stmt_seq p o (F - 1) st0 s100
    (.ite s100 utfCondLen utfRetFalse utfSkip) utfConstSecond st0
    (.ex (.returned (.scalar (.bool false)) st7)) hiteLen hconstSecond
  rw [show F - 1 + 1 = F by omega] at h
  exact ⟨st7, by simp [st7, utfState, initialState],
    by simpa [utfIfLen, st0] using h⟩

private theorem runUtfIfLen_contFail (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (rest : Env)
    (cByte : UInt8) (lead : ShortUtf8Lead) (i : Nat)
    (hF : 120 ≤ F) (hrest : utfExtraOk rest)
    (hbound : n + 4 < 2 ^ 64)
    (h2 : 2 ≤ lead.need) (h4 : lead.need ≤ 4)
    (hlen : i + lead.need ≤ n)
    (hsecond : ¬ ((pbytes (i + 1)).toNat < lead.lo.toNat ∨
      lead.hi.toNat < (pbytes (i + 1)).toNat))
    (hcont : shortUtf8Cont pbytes i lead.need = false) :
    ∃ st', st'.defers = [] ∧
      runTask p o F
        (.stmt (utfPostState pbytes n rest cByte.toNat i lead) utfIfLen) =
        .ex (.returned (.scalar (.bool false)) st') := by
  let c := cByte.toNat
  let second := (pbytes (i + 1)).toNat
  let extraS := utfE4 rest c lead.need lead.lo.toNat lead.hi.toNat
  let st0 := utfPostState pbytes n rest c i lead
  have hokS : utfExtraOk extraS :=
    utfE4_extraOk rest c lead.need lead.lo.toNat lead.hi.toNat hrest
  have h1S : Env.lookup st0.env 1 =
      some ⟨1, shortUtf8NVal n, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup1 n extraS i hokS
  have h2S : Env.lookup st0.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup2 n extraS i hokS
  have h4S : Env.lookup st0.env 4 =
      some ⟨4, .scalar (.int false 64 lead.need), .var⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfE4_lookup4 n i rest c lead.need lead.lo.toNat lead.hi.toNat
  have h0S : Env.lookup st0.env 0 =
      some ⟨0, shortUtf8PVal, .const⟩ := by
    simpa [st0, extraS, utfPostState, utfState] using
      utfEnv_lookup0 n extraS i hokS
  have hsafe : i + lead.need < 2 ^ 64 := by omega
  have hcondLen0 := runUtfCondLen p o (F - 2) st0 n i lead.need
    (by omega) h1S h2S h4S hsafe
  have hdecLen : decide (n < i + lead.need) = false :=
    decide_eq_false (by omega)
  have hcondLen : runTask p o (F - 2) (.expr st0 utfCondLen) =
      .ev (.ok (.scalar (.bool false)) st0) := by
    simpa [hdecLen] using hcondLen0
  have hskipLen := runUtfSkip p o (F - 2) st0 (by omega)
  have hiteLen : runTask p o (F - 1)
      (.stmt st0 (.ite s100 utfCondLen utfRetFalse utfSkip)) =
      .ex (.normal st0) := by
    have h := runUtf_stmt_ite_false p o (F - 2) st0 s100 utfCondLen
      utfRetFalse utfSkip (.ex (.normal st0)) hcondLen hskipLen
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have hi1n : i + 1 < n := by omega
  have hi164 : i + 1 < 2 ^ 64 := by omega
  have hidxSecond := runUtfIdxSecond p o (F - 2) st0 pbytes n i
    (by omega) (by rfl) h0S h2S hi164 hi1n
  let st7 := utfState pbytes n
    (⟨7, .scalar (.int false 8 second), .const⟩ :: extraS) i
  have hst7eq : { st0 with
      env := ⟨7, .scalar (.int false 8 second), .const⟩ :: st0.env } = st7 := by
    simp [st7, st0, extraS, utfPostState, utfState, utfEnv]
  have h7 : Env.lookup st7.env 7 =
      some ⟨7, utfCVal second, .const⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup7 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have h5 : Env.lookup st7.env 5 =
      some ⟨5, utfCVal lead.lo.toNat, .var⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup5 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have h6 : Env.lookup st7.env 6 =
      some ⟨6, utfCVal lead.hi.toNat, .var⟩ := by
    simpa [st7, extraS, utfCVal, utfState] using
      utfE4_7_lookup6 n i rest c lead.need lead.lo.toNat lead.hi.toNat second
  have hcondSecond0 := runUtfCondSecond p o (F - 4) st7 second
    lead.lo.toNat lead.hi.toNat (by omega) h7 h5 h6
  have hnlt : ¬ second < lead.lo.toNat := fun h => hsecond (Or.inl h)
  have hngt : ¬ lead.hi.toNat < second := fun h => hsecond (Or.inr h)
  have hdecSecond :
      (decide (second < lead.lo.toNat) ||
        decide (lead.hi.toNat < second)) = false := by
    simp [decide_eq_false hnlt, decide_eq_false hngt]
  have hcondSecond : runTask p o (F - 4) (.expr st7 utfCondSecond) =
      .ev (.ok (.scalar (.bool false)) st7) := by
    simpa [hdecSecond] using hcondSecond0
  have hskipSecond := runUtfSkip p o (F - 4) st7 (by omega)
  have hiteSecond : runTask p o (F - 3)
      (.stmt st7 (.ite s100 utfCondSecond utfRetFalse utfSkip)) =
      .ex (.normal st7) := by
    have h := runUtf_stmt_ite_false p o (F - 4) st7 s100 utfCondSecond
      utfRetFalse utfSkip (.ex (.normal st7)) hcondSecond hskipSecond
    rwa [show F - 4 + 1 = F - 3 by omega] at h
  have hinit8 : runTask p o (F - 4)
      (.expr st7 (.intLit s100 Ty.u64 2)) =
      .ev (.ok (.scalar (.int false 64 2)) st7) :=
    runExprAt_intLit p o (F - 4) st7 Ty.u64 2 _
      (by omega) (ofIntAt_u64 2 (by decide))
  let extraK2 := utfKExtra rest c second lead 2
  let stK2 := utfKState pbytes n rest c second lead i 2
  have hokK2 : utfExtraOk extraK2 := utfK_extraOk rest c second lead 2 hrest
  have hcontAuxFalse : utfContAux pbytes i (lead.need - 2) 2 = false := by
    have hs := shortUtf8Cont_eq_contAux pbytes i lead.need h2 h4
    rw [hs] at hcont
    exact hcont
  have hik : 2 + (lead.need - 2) = lead.need := by omega
  have hrec := (runUtfInnerLoop p o pbytes n rest c second lead i
    hbound hrest h4 hlen) (lead.need - 2) 2 hik
    (by decide) (by omega) (F - 6) (by omega)
  obtain ⟨stLoop, hdefLoop, hloopRet⟩ := hrec.2 hcontAuxFalse
  have hwhileK : runTask p o (F - 5) (.stmt stK2 utfWhileK) =
      .ex (.returned (.scalar (.bool false)) stLoop) := by
    have h := runUtf_stmt_while p o (F - 6) stK2 s100 utfCondK
      none (.seq s100 utfInnerIf utfContK)
    rw [show F - 6 + 1 = F - 5 by omega] at h
    have hloop' : runTask p o (F - 6)
        (.loop stK2 utfCondK none (.seq s100 utfInnerIf utfContK)) =
        .ex (.returned (.scalar (.bool false)) stLoop) := by
      simpa [stK2, extraK2] using hloopRet
    exact h.trans hloop'
  have hafterK : runTask p o (F - 4) (.stmt stK2 utfAfterK) =
      .ex (.returned (.scalar (.bool false)) stLoop) := by
    have h := runUtf_stmt_seq_returned p o (F - 5) stK2 s100
      utfWhileK utfAssignINeed (.scalar (.bool false)) stLoop hwhileK
    rw [show F - 5 + 1 = F - 4 by omega] at h
    simpa [utfAfterK] using h
  have hstK2eq : { st7 with
      env := ⟨8, .scalar (.int false 64 2), .var⟩ :: st7.env } = stK2 := by
    simp [stK2, utfKState, utfKExtra, utfE4, st7, extraS, utfState, utfEnv]
  have hbodyAfterK : runTask p o (F - 4)
      (.stmt { st7 with
        env := ⟨8, .scalar (.int false 64 2), .var⟩ :: st7.env }
        utfAfterK) = .ex (.returned (.scalar (.bool false)) stLoop) := by
    rw [hstK2eq]
    exact hafterK
  have hvarK : runTask p o (F - 3) (.stmt st7 utfVarK) =
      .ex (.returned (.scalar (.bool false)) stLoop) := by
    have h := runUtf_stmt_decl p o (F - 4) st7 s100 .var 8 Ty.u64
      (.intLit s100 Ty.u64 2) utfAfterK
      (.scalar (.int false 64 2)) st7
      (.ex (.returned (.scalar (.bool false)) stLoop))
      hinit8 hbodyAfterK
    rwa [show F - 4 + 1 = F - 3 by omega] at h
  have hifSecond : runTask p o (F - 2) (.stmt st7 utfIfSecond) =
      .ex (.returned (.scalar (.bool false)) stLoop) := by
    have h := runUtf_stmt_seq p o (F - 3) st7 s100
      (.ite s100 utfCondSecond utfRetFalse utfSkip) utfVarK st7
      (.ex (.returned (.scalar (.bool false)) stLoop))
      hiteSecond hvarK
    rw [show F - 3 + 1 = F - 2 by omega] at h
    simpa [utfIfSecond] using h
  have hidxSecond' : runTask p o (F - 2) (.expr st0 utfIdxSecond) =
      .ev (.ok (.scalar (.int false 8 second)) st0) := by
    simpa [second] using hidxSecond
  have hbody7 : runTask p o (F - 2)
      (.stmt { st0 with
        env := ⟨7, .scalar (.int false 8 second), .const⟩ :: st0.env }
        utfIfSecond) = .ex (.returned (.scalar (.bool false)) stLoop) := by
    rw [hst7eq]
    exact hifSecond
  have hconstSecond : runTask p o (F - 1) (.stmt st0 utfConstSecond) =
      .ex (.returned (.scalar (.bool false)) stLoop) := by
    have h := runUtf_stmt_decl p o (F - 2) st0 s100 .const 7 Ty.u8
      utfIdxSecond utfIfSecond (.scalar (.int false 8 second)) st0
      (.ex (.returned (.scalar (.bool false)) stLoop)) hidxSecond' hbody7
    rwa [show F - 2 + 1 = F - 1 by omega] at h
  have h := runUtf_stmt_seq p o (F - 1) st0 s100
    (.ite s100 utfCondLen utfRetFalse utfSkip) utfConstSecond st0
    (.ex (.returned (.scalar (.bool false)) stLoop)) hiteLen hconstSecond
  rw [show F - 1 + 1 = F by omega] at h
  exact ⟨stLoop, hdefLoop, by simpa [utfIfLen, st0] using h⟩

private theorem shortUtf8Lead_need_bounds {c : UInt8} {lead : ShortUtf8Lead}
    (h : shortUtf8Lead c = some lead) :
    2 ≤ lead.need ∧ lead.need ≤ 4 := by
  unfold shortUtf8Lead at h
  by_cases h1 : 0xC2 <= c.toNat ∧ c.toNat <= 0xDF
  · rw [if_pos h1] at h
    simp only [Option.some.injEq] at h
    rw [← h]; decide
  · by_cases h2 : c.toNat = 0xE0
    · rw [if_neg h1, if_pos h2] at h
      simp only [Option.some.injEq] at h
      rw [← h]; decide
    · by_cases h3 : 0xE1 <= c.toNat ∧ c.toNat <= 0xEC
      · rw [if_neg h1, if_neg h2, if_pos h3] at h
        simp only [Option.some.injEq] at h
        rw [← h]; decide
      · by_cases h4 : c.toNat = 0xED
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at h
          simp only [Option.some.injEq] at h
          rw [← h]; decide
        · by_cases h5 : 0xEE <= c.toNat ∧ c.toNat <= 0xEF
          · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] at h
            simp only [Option.some.injEq] at h
            rw [← h]; decide
          · by_cases h6 : c.toNat = 0xF0
            · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                if_pos h6] at h
              simp only [Option.some.injEq] at h
              rw [← h]; decide
            · by_cases h7 : 0xF1 <= c.toNat ∧ c.toNat <= 0xF3
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                  if_neg h6, if_pos h7] at h
                simp only [Option.some.injEq] at h
                rw [← h]; decide
              · by_cases h8 : c.toNat = 0xF4
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                    if_neg h6, if_neg h7, if_pos h8] at h
                  simp only [Option.some.injEq] at h
                  rw [← h]; decide
                · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
                    if_neg h6, if_neg h7, if_neg h8] at h
                  simp at h

private theorem runUtfVarNeed_wrap (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (c i : Nat) (r : TaskRes) (hF : 12 ≤ F)
    (h : runTask p o (F - 3)
      (.stmt (utfPreState pbytes n extra c i) utfSwitchSeq) = r) :
    runTask p o F
      (.stmt (utfState pbytes n
        (⟨3, .scalar (.int false 8 c), .const⟩ :: extra) i)
        utfVarNeed) = r := by
  let st3 := utfState pbytes n
    (⟨3, .scalar (.int false 8 c), .const⟩ :: extra) i
  let st4 := utfState pbytes n
    (⟨4, .scalar (.int false 64 0), .var⟩ ::
      ⟨3, .scalar (.int false 8 c), .const⟩ :: extra) i
  let st5 := utfState pbytes n
    (⟨5, .scalar (.int false 8 0x80), .var⟩ ::
      ⟨4, .scalar (.int false 64 0), .var⟩ ::
      ⟨3, .scalar (.int false 8 c), .const⟩ :: extra) i
  let st6 := utfState pbytes n
    (⟨6, .scalar (.int false 8 0xBF), .var⟩ ::
      ⟨5, .scalar (.int false 8 0x80), .var⟩ ::
      ⟨4, .scalar (.int false 64 0), .var⟩ ::
      ⟨3, .scalar (.int false 8 c), .const⟩ :: extra) i
  have hst6 : st6 = utfPreState pbytes n extra c i := by
    simp [st6, utfPreState, utfE4, utfState]
  have hinit6 : runTask p o (F - 3)
      (.expr st5 (.intLit s100 Ty.u8 0xBF)) =
      .ev (.ok (.scalar (.int false 8 0xBF)) st5) :=
    runExprAt_intLit p o (F - 3) st5 Ty.u8 0xBF _
      (by omega) (ofIntAt_u8 0xBF (by decide))
  have hbody6 : runTask p o (F - 3)
      (.stmt { st5 with
        env := ⟨6, .scalar (.int false 8 0xBF), .var⟩ :: st5.env }
        utfSwitchSeq) = r := by
    have hstate : { st5 with
        env := ⟨6, .scalar (.int false 8 0xBF), .var⟩ :: st5.env } =
        st6 := by
      simp [st6, st5, utfState, utfEnv]
    rw [hstate, hst6]
    exact h
  have hvarHi0 := runUtf_stmt_decl p o (F - 3) st5 s100 .var 6 Ty.u8
    (.intLit s100 Ty.u8 0xBF) utfSwitchSeq
    (.scalar (.int false 8 0xBF)) st5 r hinit6 hbody6
  rw [show F - 3 + 1 = F - 2 by omega] at hvarHi0
  have hvarHi : runTask p o (F - 2) (.stmt st5 utfVarHi) = r := by
    simpa [utfVarHi] using hvarHi0
  have hinit5 : runTask p o (F - 2)
      (.expr st4 (.intLit s100 Ty.u8 0x80)) =
      .ev (.ok (.scalar (.int false 8 0x80)) st4) :=
    runExprAt_intLit p o (F - 2) st4 Ty.u8 0x80 _
      (by omega) (ofIntAt_u8 0x80 (by decide))
  have hbody5 : runTask p o (F - 2)
      (.stmt { st4 with
        env := ⟨5, .scalar (.int false 8 0x80), .var⟩ :: st4.env }
        utfVarHi) = r := by
    have hstate : { st4 with
        env := ⟨5, .scalar (.int false 8 0x80), .var⟩ :: st4.env } =
        st5 := by
      simp [st5, st4, utfState, utfEnv]
    rw [hstate]
    exact hvarHi
  have hvarLo0 := runUtf_stmt_decl p o (F - 2) st4 s100 .var 5 Ty.u8
    (.intLit s100 Ty.u8 0x80) utfVarHi
    (.scalar (.int false 8 0x80)) st4 r hinit5 hbody5
  rw [show F - 2 + 1 = F - 1 by omega] at hvarLo0
  have hvarLo : runTask p o (F - 1) (.stmt st4 utfVarLo) = r := by
    simpa [utfVarLo] using hvarLo0
  have hinit4 : runTask p o (F - 1)
      (.expr st3 (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st3) :=
    runExprAt_intLit p o (F - 1) st3 Ty.u64 0 _
      (by omega) (ofIntAt_u64 0 (by decide))
  have hbody4 : runTask p o (F - 1)
      (.stmt { st3 with
        env := ⟨4, .scalar (.int false 64 0), .var⟩ :: st3.env }
        utfVarLo) = r := by
    have hstate : { st3 with
        env := ⟨4, .scalar (.int false 64 0), .var⟩ :: st3.env } =
        st4 := by
      simp [st4, st3, utfState, utfEnv]
    rw [hstate]
    exact hvarLo
  have h := runUtf_stmt_decl p o (F - 1) st3 s100 .var 4 Ty.u64
    (.intLit s100 Ty.u64 0) utfVarLo
    (.scalar (.int false 64 0)) st3 r hinit4 hbody4
  rw [show F - 1 + 1 = F by omega] at h
  simpa [utfVarNeed, st3] using h

private theorem runUtfConstC_nonscii_wrap (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) (r : TaskRes) (hF : 24 ≤ F) (hrest : utfExtraOk extra)
    (hbound : n + 4 < 2 ^ 64) (hin : i < n)
    (hge : ¬ (pbytes i).toNat < 0x80)
    (hseq : runTask p o (F - 5)
      (.stmt (utfPreState pbytes n extra (pbytes i).toNat i)
        utfSwitchSeq) = r) :
    runTask p o F (.stmt (utfState pbytes n extra i) utfConstC) = r := by
  let cN := (pbytes i).toNat
  let stLoop := utfState pbytes n extra i
  let extra3 := ⟨3, .scalar (.int false 8 cN), .const⟩ :: extra
  let st3 := utfState pbytes n extra3 i
  have h0 : Env.lookup stLoop.env 0 =
      some ⟨0, shortUtf8PVal, .const⟩ := by
    simpa [stLoop, utfState] using utfEnv_lookup0 n extra i hrest
  have h2 : Env.lookup stLoop.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [stLoop, utfState] using utfEnv_lookup2 n extra i hrest
  have hi64 : i < 2 ^ 64 := by omega
  have hidxI := runUtfIdxI p o (F - 1) stLoop pbytes n i (by omega)
    (by rfl) h0 h2 hi64 hin
  have hidxI' : runTask p o (F - 1) (.expr stLoop utfIdxI) =
      .ev (.ok (.scalar (.int false 8 cN)) stLoop) := by
    simpa [cN] using hidxI
  have h3 : Env.lookup st3.env 3 =
      some ⟨3, utfCVal cN, .const⟩ := by
    simp [st3, utfState, utfEnv, Env.lookup, utfCVal, extra3]
  have hcondC0 := runUtfCondC p o (F - 3) st3 cN (by omega) h3
  have hdec : decide (cN < 0x80) = false := decide_eq_false hge
  have hcondC : runTask p o (F - 3) (.expr st3 utfCondC) =
      .ev (.ok (.scalar (.bool false)) st3) := by
    simpa [hdec] using hcondC0
  have hskip3 := runUtfSkip p o (F - 3) st3 (by omega)
  have hite : runTask p o (F - 2)
      (.stmt st3 (.ite s100 utfCondC utfContIf utfSkip)) =
      .ex (.normal st3) := by
    have h := runUtf_stmt_ite_false p o (F - 3) st3 s100 utfCondC
      utfContIf utfSkip (.ex (.normal st3)) hcondC hskip3
    rwa [show F - 3 + 1 = F - 2 by omega] at h
  have hvarNeed := runUtfVarNeed_wrap p o (F - 2) pbytes n extra cN i r
    (by omega) hseq
  have hifC : runTask p o (F - 1) (.stmt st3 utfIfC) = r := by
    have h := runUtf_stmt_seq p o (F - 2) st3 s100
      (.ite s100 utfCondC utfContIf utfSkip) utfVarNeed st3 r hite hvarNeed
    rw [show F - 2 + 1 = F - 1 by omega] at h
    simpa [utfIfC] using h
  have hbody : runTask p o (F - 1)
      (.stmt { stLoop with env := ⟨3, .scalar (.int false 8 cN), .const⟩ :: stLoop.env }
        utfIfC) = r := by
    have hstate : { stLoop with
        env := ⟨3, .scalar (.int false 8 cN), .const⟩ :: stLoop.env } = st3 := by
      simp [st3, stLoop, extra3, utfState, utfEnv]
    rw [hstate]
    exact hifC
  have h := runUtf_stmt_decl p o (F - 1) stLoop s100 .const 3 Ty.u8
    utfIdxI utfIfC (.scalar (.int false 8 cN)) stLoop r hidxI' hbody
  rw [show F - 1 + 1 = F by omega] at h
  simpa [utfConstC, stLoop] using h

private theorem runUtfConstC_ascii (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) (hF : 24 ≤ F) (hrest : utfExtraOk extra)
    (hbound : n + 4 < 2 ^ 64) (hin : i < n)
    (hlt : (pbytes i).toNat < 0x80) :
    runTask p o F (.stmt (utfState pbytes n extra i) utfConstC) =
      .ex (.continued
        (utfState pbytes n
          (⟨3, .scalar (.int false 8 (pbytes i).toNat), .const⟩ :: extra)
          (i + 1))) := by
  let cN := (pbytes i).toNat
  let stLoop := utfState pbytes n extra i
  let extra3 := ⟨3, .scalar (.int false 8 cN), .const⟩ :: extra
  let st3 := utfState pbytes n extra3 i
  let st1 := utfState pbytes n extra3 (i + 1)
  have hok3 : utfExtraOk extra3 := by
    refine utfExtraOk_cons (v := .scalar (.int false 8 cN))
      (m := .const) hrest ?_ ?_ ?_ <;> decide
  have h0 : Env.lookup stLoop.env 0 =
      some ⟨0, shortUtf8PVal, .const⟩ := by
    simpa [stLoop, utfState] using utfEnv_lookup0 n extra i hrest
  have h2 : Env.lookup stLoop.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [stLoop, utfState] using utfEnv_lookup2 n extra i hrest
  have hi64 : i < 2 ^ 64 := by omega
  have hidxI := runUtfIdxI p o (F - 1) stLoop pbytes n i (by omega)
    (by rfl) h0 h2 hi64 hin
  have hidxI' : runTask p o (F - 1) (.expr stLoop utfIdxI) =
      .ev (.ok (.scalar (.int false 8 cN)) stLoop) := by
    simpa [cN] using hidxI
  have h3 : Env.lookup st3.env 3 =
      some ⟨3, utfCVal cN, .const⟩ := by
    simp [st3, utfState, utfEnv, Env.lookup, utfCVal, extra3]
  have hcondC0 := runUtfCondC p o (F - 3) st3 cN (by omega) h3
  have hdec : decide (cN < 0x80) = true := decide_eq_true hlt
  have hcondC : runTask p o (F - 3) (.expr st3 utfCondC) =
      .ev (.ok (.scalar (.bool true)) st3) := by
    simpa [hdec] using hcondC0
  have h2st3 : Env.lookup st3.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st3, extra3, utfState] using utfEnv_lookup2 n extra3 i hok3
  have hsafe : i + 1 < 2 ^ 64 := by omega
  have hrhsI1 := runUtfAddI1 p o (F - 5) st3 i (by omega) h2st3 hsafe
  have hassign2_0 := runUtf_stmt_assign p o (F - 5) st3 s100 2 utfAddI1
    (.scalar (.int false 64 (i + 1))) st3
    (utfEnv n extra3 (i + 1)) hrhsI1
    (by
      have h := utfEnv_assign2 n extra3 i (i + 1) hok3
      simpa [st3, utfState] using h)
  rw [show F - 5 + 1 = F - 4 by omega] at hassign2_0
  have hassign2 : runTask p o (F - 4)
      (.stmt st3 (.assign s100 2 utfAddI1)) = .ex (.normal st1) := by
    have hstate : ({ st3 with env := utfEnv n extra3 (i + 1) } : State) =
        st1 := by
      simp [st1, st3, extra3, utfState, utfEnv]
    simpa [hstate] using hassign2_0
  have hcont : runTask p o (F - 4) (.stmt st1 (.cont s100)) =
      .ex (.continued st1) := by
    have h := runUtf_stmt_cont p o (F - 5) st1 s100
    rw [show F - 5 + 1 = F - 4 by omega] at h
    exact h
  have hcontIf : runTask p o (F - 3) (.stmt st3 utfContIf) =
      .ex (.continued st1) := by
    have h := runUtf_stmt_seq p o (F - 4) st3 s100
      (.assign s100 2 utfAddI1) (.cont s100) st1
      (.ex (.continued st1)) hassign2 hcont
    rw [show F - 4 + 1 = F - 3 by omega] at h
    simpa [utfContIf] using h
  have hite : runTask p o (F - 2)
      (.stmt st3 (.ite s100 utfCondC utfContIf utfSkip)) =
      .ex (.continued st1) := by
    have h := runUtf_stmt_ite_true p o (F - 3) st3 s100 utfCondC
      utfContIf utfSkip (.ex (.continued st1)) hcondC hcontIf
    rwa [show F - 3 + 1 = F - 2 by omega] at h
  have hifC : runTask p o (F - 1) (.stmt st3 utfIfC) =
      .ex (.continued st1) := by
    have h := runUtf_stmt_seq_continued p o (F - 2) st3 s100
      (.ite s100 utfCondC utfContIf utfSkip) utfVarNeed st1 hite
    rw [show F - 2 + 1 = F - 1 by omega] at h
    simpa [utfIfC] using h
  have hbody : runTask p o (F - 1)
      (.stmt { stLoop with
        env := ⟨3, .scalar (.int false 8 cN), .const⟩ :: stLoop.env }
        utfIfC) = .ex (.continued st1) := by
    have hstate : { stLoop with
        env := ⟨3, .scalar (.int false 8 cN), .const⟩ :: stLoop.env } = st3 := by
      simp [st3, stLoop, extra3, utfState, utfEnv]
    rw [hstate]
    exact hifC
  have h := runUtf_stmt_decl p o (F - 1) stLoop s100 .const 3 Ty.u8
    utfIdxI utfIfC (.scalar (.int false 8 cN)) stLoop
    (.ex (.continued st1)) hidxI' hbody
  rw [show F - 1 + 1 = F by omega] at h
  simpa [utfConstC, stLoop, st1, extra3, cN] using h

private theorem runUtfConstC_withIfLen (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) (lead : ShortUtf8Lead) (r : TaskRes)
    (hF : 126 ≤ F) (hrest : utfExtraOk extra)
    (hbound : n + 4 < 2 ^ 64) (hin : i < n)
    (hge : ¬ (pbytes i).toNat < 0x80)
    (hlead : shortUtf8Lead (pbytes i) = some lead)
    (hif : runTask p o (F - 6)
      (.stmt (utfPostState pbytes n extra (pbytes i).toNat i lead)
        utfIfLen) = r) :
    runTask p o F (.stmt (utfState pbytes n extra i) utfConstC) = r := by
  have hsw := runUtfSwitch p o (F - 6) pbytes n extra (pbytes i) i
    (by omega)
  rw [hlead] at hsw
  have hseq := runUtf_stmt_seq p o (F - 6)
    (utfPreState pbytes n extra (pbytes i).toNat i) s100
    utfSwitchStmt utfIfLen
    (utfPostState pbytes n extra (pbytes i).toNat i lead) r hsw hif
  rw [show F - 6 + 1 = F - 5 by omega] at hseq
  have hseq' : runTask p o (F - 5)
      (.stmt (utfPreState pbytes n extra (pbytes i).toNat i)
        utfSwitchSeq) = r := by
    simpa [utfSwitchSeq] using hseq
  exact runUtfConstC_nonscii_wrap p o F pbytes n extra i r
    (by omega) hrest hbound hin hge hseq'

private theorem runUtfLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 4 < 2 ^ 64) :
    ∀ (k i : Nat) (extra : Env),
      n - i ≤ k → utfExtraOk extra →
      ∀ (fuel : Nat), 250 + k ≤ fuel →
      (shortUtf8LoopAux pbytes n k i = true →
        ∃ st', st'.defers = [] ∧
          runTask p o fuel
            (.loop (utfState pbytes n extra i) utfCondWhile none utfConstC) =
            .ex (.normal st')) ∧
      (shortUtf8LoopAux pbytes n k i = false →
        ∃ st', st'.defers = [] ∧
          runTask p o fuel
            (.loop (utfState pbytes n extra i) utfCondWhile none utfConstC) =
            .ex (.returned (.scalar (.bool false)) st')) := by
  intro k
  induction k with
  | zero =>
      intro i extra hni hrest fuel hfuel
      have hinot : ¬ i < n := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      let st := utfState pbytes n extra i
      have h1 : Env.lookup st.env 1 =
          some ⟨1, shortUtf8NVal n, .const⟩ := by
        simpa [st, utfState] using utfEnv_lookup1 n extra i hrest
      have h2 : Env.lookup st.env 2 =
          some ⟨2, .scalar (.int false 64 i), .var⟩ := by
        simpa [st, utfState] using utfEnv_lookup2 n extra i hrest
      have hcond0 := runUtfCondWhile p o F st n i (by omega) h1 h2
      have hdec : decide (i < n) = false := decide_eq_false hinot
      have hcond : runTask p o F (.expr st utfCondWhile) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [hdec] using hcond0
      have hloop := runUtf_loop_false p o F st utfCondWhile utfConstC hcond
      refine ⟨?_, ?_⟩
      · intro _
        exact ⟨st, by simp [st, utfState, initialState], hloop⟩
      · intro hfalse
        rw [show shortUtf8LoopAux pbytes n 0 i = true from rfl] at hfalse
        exact absurd hfalse (by decide)
  | succ j ih =>
      intro i extra hni hrest fuel hfuel
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hFj : 250 + j ≤ F := by omega
      let st := utfState pbytes n extra i
      have h1 : Env.lookup st.env 1 =
          some ⟨1, shortUtf8NVal n, .const⟩ := by
        simpa [st, utfState] using utfEnv_lookup1 n extra i hrest
      have h2 : Env.lookup st.env 2 =
          some ⟨2, .scalar (.int false 64 i), .var⟩ := by
        simpa [st, utfState] using utfEnv_lookup2 n extra i hrest
      by_cases hin : i < n
      · have hcond0 := runUtfCondWhile p o F st n i (by omega) h1 h2
        have hcond : runTask p o F (.expr st utfCondWhile) =
            .ev (.ok (.scalar (.bool true)) st) := by
          simpa [decide_eq_true hin] using hcond0
        by_cases hlt : (pbytes i).toNat < 0x80
        · have hbody0 := runUtfConstC_ascii p o F pbytes n extra i
            (by omega) hrest hbound hin hlt
          let extra3 :=
            ⟨3, .scalar (.int false 8 (pbytes i).toNat), .const⟩ :: extra
          let st1 := utfState pbytes n extra3 (i + 1)
          have hbody : runTask p o F (.stmt st utfConstC) =
              .ex (.continued st1) := by
            simpa [st, st1, extra3] using hbody0
          have hstep := runUtf_loop_continued p o F st utfCondWhile
            utfConstC st1 hcond hbody
          have hmodel : shortUtf8LoopAux pbytes n (j + 1) i =
              shortUtf8LoopAux pbytes n j (i + 1) := by
            simp [shortUtf8LoopAux, hin, hlt]
          have hok3 : utfExtraOk extra3 := by
            refine utfExtraOk_cons (v := .scalar (.int false 8 (pbytes i).toNat))
              (m := .const) hrest ?_ ?_ ?_ <;> decide
          have hni1 : n - (i + 1) ≤ j := by omega
          have hrec := ih (i + 1) extra3 hni1 hok3 F (by omega)
          refine ⟨?_, ?_⟩
          · intro htrue
            have htrue' : shortUtf8LoopAux pbytes n j (i + 1) = true := by
              rwa [hmodel] at htrue
            obtain ⟨st', hdef, hr⟩ := hrec.1 htrue'
            exact ⟨st', hdef, by rw [hstep]; exact hr⟩
          · intro hfalse
            have hfalse' : shortUtf8LoopAux pbytes n j (i + 1) = false := by
              rwa [hmodel] at hfalse
            obtain ⟨st', hdef, hr⟩ := hrec.2 hfalse'
            exact ⟨st', hdef, by rw [hstep]; exact hr⟩
        · have hge : ¬ (pbytes i).toNat < 0x80 := hlt
          rcases hshort : shortUtf8Lead (pbytes i) with _ | lead
          · have hmodel : shortUtf8LoopAux pbytes n (j + 1) i = false := by
              simp [shortUtf8LoopAux, hin, hge, hshort]
            have hsw := runUtfSwitch p o (F - 6) pbytes n extra
              (pbytes i) i (by omega)
            rw [hshort] at hsw
            obtain ⟨stSw, hdefSw, hswRet⟩ := hsw
            have hseq := runUtf_stmt_seq_returned p o (F - 6)
              (utfPreState pbytes n extra (pbytes i).toNat i) s100
              utfSwitchStmt utfIfLen (.scalar (.bool false)) stSw hswRet
            rw [show F - 6 + 1 = F - 5 by omega] at hseq
            have hseq' : runTask p o (F - 5)
                (.stmt (utfPreState pbytes n extra (pbytes i).toNat i)
                  utfSwitchSeq) =
                .ex (.returned (.scalar (.bool false)) stSw) := by
              simpa [utfSwitchSeq] using hseq
            have hbody := runUtfConstC_nonscii_wrap p o F pbytes n extra i
              (.ex (.returned (.scalar (.bool false)) stSw))
              (by omega) hrest hbound hin hge hseq'
            have hstep := runUtf_loop_returned p o F st utfCondWhile
              utfConstC (.scalar (.bool false)) stSw hcond hbody
            refine ⟨?_, ?_⟩
            · intro htrue
              rw [hmodel] at htrue
              simp at htrue
            · intro _
              exact ⟨stSw, hdefSw, hstep⟩
          · have hbounds := shortUtf8Lead_need_bounds hshort
            have h2n := hbounds.1
            have h4n := hbounds.2
            by_cases hlenBad : i + lead.need > n
            · have hmodel : shortUtf8LoopAux pbytes n (j + 1) i = false := by
                simp [shortUtf8LoopAux, hin, hge, hshort, hlenBad]
              have hif := runUtfIfLen_lenFail p o (F - 6) pbytes n extra
                (pbytes i) lead i (by omega) hrest hbound hin h2n h4n
                (by omega)
              obtain ⟨stIf, hdefIf, hifRet⟩ := hif
              have hbody := runUtfConstC_withIfLen p o F pbytes n extra i lead
                (.ex (.returned (.scalar (.bool false)) stIf))
                (by omega) hrest hbound hin hge hshort hifRet
              have hstep := runUtf_loop_returned p o F st utfCondWhile
                utfConstC (.scalar (.bool false)) stIf hcond hbody
              refine ⟨?_, ?_⟩
              · intro htrue
                rw [hmodel] at htrue
                simp at htrue
              · intro _
                exact ⟨stIf, hdefIf, hstep⟩
            · have hlenok : i + lead.need ≤ n := by omega
              by_cases hsecondBad :
                  (pbytes (i + 1)).toNat < lead.lo.toNat ∨
                    lead.hi.toNat < (pbytes (i + 1)).toNat
              · have hmodel : shortUtf8LoopAux pbytes n (j + 1) i = false := by
                  simp [shortUtf8LoopAux, hin, hge, hshort, hlenBad, hsecondBad]
                have hif := runUtfIfLen_secondFail p o (F - 6) pbytes n extra
                  (pbytes i) lead i (by omega) hrest hbound h2n h4n hlenok
                  hsecondBad
                obtain ⟨stIf, hdefIf, hifRet⟩ := hif
                have hbody := runUtfConstC_withIfLen p o F pbytes n extra i lead
                  (.ex (.returned (.scalar (.bool false)) stIf))
                  (by omega) hrest hbound hin hge hshort hifRet
                have hstep := runUtf_loop_returned p o F st utfCondWhile
                  utfConstC (.scalar (.bool false)) stIf hcond hbody
                refine ⟨?_, ?_⟩
                · intro htrue
                  rw [hmodel] at htrue
                  simp at htrue
                · intro _
                  exact ⟨stIf, hdefIf, hstep⟩
              · have hsecondOk := hsecondBad
                by_cases hcontBool : shortUtf8Cont pbytes i lead.need = true
                · have hmodel : shortUtf8LoopAux pbytes n (j + 1) i =
                      shortUtf8LoopAux pbytes n j (i + lead.need) := by
                    simp [shortUtf8LoopAux, hin, hge, hshort, hlenBad,
                      hsecondBad, hcontBool]
                  have hif := runUtfIfLen_ok p o (F - 6) pbytes n extra
                    (pbytes i) lead i (by omega) hrest hbound h2n h4n
                    hlenok hsecondOk hcontBool
                  let extraF := utfKExtra extra (pbytes i).toNat
                    (pbytes (i + 1)).toNat lead lead.need
                  let stNext := utfFinalState pbytes n extra (pbytes i).toNat
                    (pbytes (i + 1)).toNat lead i
                  have hif' : runTask p o (F - 6)
                      (.stmt (utfPostState pbytes n extra
                        (pbytes i).toNat i lead) utfIfLen) =
                      .ex (.normal stNext) := by
                    simpa [stNext] using hif
                  have hbody0 := runUtfConstC_withIfLen p o F pbytes n extra i lead
                    (.ex (.normal stNext))
                    (by omega) hrest hbound hin hge hshort hif'
                  have hbody : runTask p o F (.stmt st utfConstC) =
                      .ex (.normal stNext) := by
                    simpa [st] using hbody0
                  have hstep := runUtf_loop_normal p o F st utfCondWhile
                    utfConstC stNext hcond hbody
                  have hokF : utfExtraOk extraF :=
                    utfK_extraOk extra (pbytes i).toNat
                      (pbytes (i + 1)).toNat lead lead.need hrest
                  have hni' : n - (i + lead.need) ≤ j := by omega
                  have hrec := ih (i + lead.need) extraF hni' hokF F (by omega)
                  have hstep' : runTask p o (F + 1)
                      (.loop st utfCondWhile none utfConstC) =
                      runTask p o F
                        (.loop (utfState pbytes n extraF (i + lead.need))
                          utfCondWhile none utfConstC) := by
                    have hstNext : stNext =
                        utfState pbytes n extraF (i + lead.need) := by
                      simp [stNext, utfFinalState, extraF]
                    rw [← hstNext]
                    exact hstep
                  refine ⟨?_, ?_⟩
                  · intro htrue
                    have htrue' : shortUtf8LoopAux pbytes n j (i + lead.need) =
                        true := by
                      rwa [hmodel] at htrue
                    obtain ⟨st', hdef, hr⟩ := hrec.1 htrue'
                    exact ⟨st', hdef, by rw [hstep']; exact hr⟩
                  · intro hfalse
                    have hfalse' : shortUtf8LoopAux pbytes n j (i + lead.need) =
                        false := by
                      rwa [hmodel] at hfalse
                    obtain ⟨st', hdef, hr⟩ := hrec.2 hfalse'
                    exact ⟨st', hdef, by rw [hstep']; exact hr⟩
                · have hcontFalse : shortUtf8Cont pbytes i lead.need = false := by
                    cases hc : shortUtf8Cont pbytes i lead.need <;> simp_all
                  have hmodel : shortUtf8LoopAux pbytes n (j + 1) i = false := by
                    simp [shortUtf8LoopAux, hin, hge, hshort, hlenBad,
                      hsecondBad, hcontFalse]
                  have hif := runUtfIfLen_contFail p o (F - 6) pbytes n extra
                    (pbytes i) lead i (by omega) hrest hbound h2n h4n
                    hlenok hsecondOk hcontFalse
                  obtain ⟨stIf, hdefIf, hifRet⟩ := hif
                  have hbody := runUtfConstC_withIfLen p o F pbytes n extra i lead
                    (.ex (.returned (.scalar (.bool false)) stIf))
                    (by omega) hrest hbound hin hge hshort hifRet
                  have hstep := runUtf_loop_returned p o F st utfCondWhile
                    utfConstC (.scalar (.bool false)) stIf hcond hbody
                  refine ⟨?_, ?_⟩
                  · intro htrue
                    rw [hmodel] at htrue
                    simp at htrue
                  · intro _
                    exact ⟨stIf, hdefIf, hstep⟩
      · -- i ≥ n: loop condition false
        have hinot : ¬ i < n := hin
        have hdec : decide (i < n) = false := decide_eq_false hinot
        have hcond0 := runUtfCondWhile p o F st n i (by omega) h1 h2
        have hcond : runTask p o F (.expr st utfCondWhile) =
            .ev (.ok (.scalar (.bool false)) st) := by
          simpa [hdec] using hcond0
        have hloop := runUtf_loop_false p o F st utfCondWhile utfConstC hcond
        have hmodel : shortUtf8LoopAux pbytes n (j + 1) i = true := by
          simp [shortUtf8LoopAux, hin]
        refine ⟨?_, ?_⟩
        · intro _
          exact ⟨st, by simp [st, utfState, initialState], hloop⟩
        · intro hfalse
          rw [hmodel] at hfalse
          simp at hfalse

private theorem runUtfBody (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 4 < 2 ^ 64) :
    ∃ v st', st'.defers = [] ∧
      runTask p o (298 + n)
        (.stmt (utfEntryState pbytes n) utfBody) =
          .ex (.returned v st') ∧
      v = .scalar (.bool (shortUtf8Model pbytes n)) := by
  let stParam := utfEntryState pbytes n
  let stLoop0 := utfState pbytes n [] 0
  have hinit2 : runTask p o (297 + n)
      (.expr stParam (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stParam) :=
    runExprAt_intLit p o (297 + n) stParam Ty.u64 0 _
      (by omega) (ofIntAt_u64 0 (by decide))
  have hstLoop : ({ stParam with
      env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env } :
      State) = stLoop0 := by
    simp [stParam, stLoop0, utfEntryState, utfState, utfEnv, utfParams,
      shortUtf8StartState, initialState]
  have hloopAll := runUtfLoop p o pbytes n hbound (n + 1) 0 []
    (by omega) (by simp [utfExtraOk, Env.lookup]) (295 + n) (by omega)
  have hwhile0 := runUtf_stmt_while p o (295 + n) stLoop0 s100
    utfCondWhile none utfConstC
  rw [show 295 + n + 1 = 296 + n by omega] at hwhile0
  by_cases hmodel : shortUtf8Model pbytes n = true
  · have hmodel' : shortUtf8LoopAux pbytes n (n + 1) 0 = true := by
      simpa [shortUtf8Model] using hmodel
    obtain ⟨stN, hdefN, hloopRun⟩ := hloopAll.1 hmodel'
    have hwhile : runTask p o (296 + n)
        (.stmt stLoop0 (.while s100 utfCondWhile none utfConstC)) =
        .ex (.normal stN) := by
      rw [hwhile0]
      exact hloopRun
    have hret := runUtfRetTrue p o (296 + n) stN (by omega)
    have hseq := runUtf_stmt_seq p o (296 + n) stLoop0 s100
      (.while s100 utfCondWhile none utfConstC) utfRetTrue stN
      (.ex (.returned (.scalar (.bool true)) stN)) hwhile hret
    rw [show 296 + n + 1 = 297 + n by omega] at hseq
    have hbody : runTask p o (297 + n)
        (.stmt { stParam with
          env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
          utfWhileOuter) =
        .ex (.returned (.scalar (.bool true)) stN) := by
      rw [hstLoop]
      simpa [utfWhileOuter, stLoop0] using hseq
    have hdecl := runUtf_stmt_decl p o (297 + n) stParam s100 .var 2
      Ty.u64 (.intLit s100 Ty.u64 0) utfWhileOuter
      (.scalar (.int false 64 0)) stParam
      (.ex (.returned (.scalar (.bool true)) stN)) hinit2 hbody
    rw [show 297 + n + 1 = 298 + n by omega] at hdecl
    refine ⟨.scalar (.bool true), stN, hdefN, ?_, ?_⟩
    · simpa [utfBody, stParam] using hdecl
    · rw [hmodel]
  · have hmodelF : shortUtf8Model pbytes n = false := by
      cases h : shortUtf8Model pbytes n <;> simp_all
    have hmodel' : shortUtf8LoopAux pbytes n (n + 1) 0 = false := by
      simpa [shortUtf8Model] using hmodelF
    obtain ⟨stF, hdefF, hloopRun⟩ := hloopAll.2 hmodel'
    have hwhile : runTask p o (296 + n)
        (.stmt stLoop0 (.while s100 utfCondWhile none utfConstC)) =
        .ex (.returned (.scalar (.bool false)) stF) := by
      rw [hwhile0]
      exact hloopRun
    have hseq := runUtf_stmt_seq_returned p o (296 + n) stLoop0 s100
      (.while s100 utfCondWhile none utfConstC) utfRetTrue
      (.scalar (.bool false)) stF hwhile
    rw [show 296 + n + 1 = 297 + n by omega] at hseq
    have hbody : runTask p o (297 + n)
        (.stmt { stParam with
          env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
          utfWhileOuter) =
        .ex (.returned (.scalar (.bool false)) stF) := by
      rw [hstLoop]
      simpa [utfWhileOuter, stLoop0] using hseq
    have hdecl := runUtf_stmt_decl p o (297 + n) stParam s100 .var 2
      Ty.u64 (.intLit s100 Ty.u64 0) utfWhileOuter
      (.scalar (.int false 64 0)) stParam
      (.ex (.returned (.scalar (.bool false)) stF)) hinit2 hbody
    rw [show 297 + n + 1 = 298 + n by omega] at hdecl
    refine ⟨.scalar (.bool false), stF, hdefF, ?_, ?_⟩
    · simpa [utfBody, stParam] using hdecl
    · rw [hmodelF]

theorem shortUtf8_program_wf :
    shortUtf8Program.wf = true := by
  decide

theorem shortUtf8_program_denotation
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 4 < 2 ^ 64) :
    ∃ v st,
      call shortUtf8Program ExternOracle.never (300 + n) 0
          [shortUtf8PVal, shortUtf8NVal n]
          (shortUtf8StartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (shortUtf8Model pbytes n)) := by
  let p : Program := shortUtf8Program
  let o : ExternOracle := ExternOracle.never
  let f : Func := shortUtf8Func
  let stCall : State := shortUtf8StartState pbytes n
  obtain ⟨v, st', hdef, hbody, hv⟩ := runUtfBody p o pbytes n hbound
  let stBlockStart : State :=
    { stCall with
      env := Env.ofParams f.params [shortUtf8PVal, shortUtf8NVal n],
      defers := [] }
  have hfunc : shortUtf8Program.func? 0 = some f := by
    simp [shortUtf8Program, f, shortUtf8Func, Program.func?]
  have hparams : Env.ofParams f.params [shortUtf8PVal, shortUtf8NVal n] =
      utfParams n := by
    simp [f, shortUtf8Func, utfParams, Env.ofParams,
      shortUtf8PVal, shortUtf8NVal]
  have hstBlockStart : stBlockStart = utfEntryState pbytes n := by
    simp [stBlockStart, stCall, utfEntryState, shortUtf8StartState,
      hparams, initialState]
  have hbodyStmt : runTask p o (298 + n) (.stmt stBlockStart f.body) =
      .ex (.returned v st') := by
    have hf : f.body = utfBody := utfBody_eq
    rw [hstBlockStart, hf]
    exact hbody
  have hbodyBlock : runTask p o (299 + n)
      (.stmt stBlockStart (Stmt.block f.span f.body)) =
      .ex (.returned v { st' with defers := stBlockStart.defers }) := by
    have h := runTask_stmt_block_returned p o (297 + n) stBlockStart
      f.span f.body v st' (by
        have heq : ({ stBlockStart with defers := [] } : State) =
            stBlockStart := rfl
        rw [heq]
        rw [show (297 + n) + 1 = 298 + n by omega]
        exact hbodyStmt) hdef
    rw [show 299 + n = (297 + n) + 2 by omega]
    exact h
  have hlen : ([shortUtf8PVal, shortUtf8NVal n] : List Val).length =
      f.params.length := by
    simp [f, shortUtf8Func]
  have hty : v.hasTy f.ret = true := by
    rw [hv]
    simp [f, shortUtf8Func, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned p o (299 + n) 0
    [shortUtf8PVal, shortUtf8NVal n] stCall f v
    { st' with defers := stBlockStart.defers } hfunc hlen hbodyBlock hty
  let finalSt : State :=
    { st' with env := stCall.env, defers := stCall.defers }
  have hcall' : runTask shortUtf8Program ExternOracle.never (300 + n)
      (.call 0 [shortUtf8PVal, shortUtf8NVal n]
        (shortUtf8StartState pbytes n)) = .run (.ok v finalSt) := by
    have h := hcall
    rw [show 299 + n + 1 = 300 + n by omega] at h
    have hstate : ({ { st' with defers := stBlockStart.defers } with
        env := stCall.env, defers := stCall.defers } : State) = finalSt := rfl
    rw [hstate] at h
    simpa [p, o, stCall] using h
  refine ⟨v, finalSt, ?_, hv⟩
  simp only [call]
  rw [hcall']
  rfl

theorem witness_shortUtf8_model_empty :
    shortUtf8Model (fun _ => 0xFF) 0 = true := by
  decide

theorem witness_shortUtf8_model_ascii :
    shortUtf8Model (fun _ => 0x61) 3 = true := by
  decide

theorem witness_shortUtf8_model_valid2 :
    shortUtf8Model
      (fun j => if j = 0 then 0xC2 else 0xA9) 2 = true := by
  decide

theorem witness_shortUtf8_model_valid3 :
    shortUtf8Model
      (fun j => if j = 0 then 0xE2 else if j = 1 then 0x82 else 0xAC) 3 = true := by
  decide

theorem witness_shortUtf8_model_valid4 :
    shortUtf8Model
      (fun j => if j = 0 then 0xF0 else if j = 1 then 0x9F
        else if j = 2 then 0x98 else 0x80) 4 = true := by
  decide

theorem witness_shortUtf8_model_bad_lead :
    shortUtf8Model (fun _ => 0x80) 1 = false := by
  decide

theorem witness_shortUtf8_model_truncated :
    shortUtf8Model
      (fun j => if j = 0 then 0xE2 else 0x82) 2 = false := by
  decide

theorem witness_shortUtf8_model_e0_low :
    shortUtf8Model
      (fun j => if j = 0 then 0xE0 else 0x80) 3 = false := by
  decide

theorem witness_shortUtf8_model_ed_high :
    shortUtf8Model
      (fun j => if j = 0 then 0xED else if j = 1 then 0xA0 else 0x80) 3 = false := by
  decide

theorem witness_shortUtf8_model_bad_cont :
    shortUtf8Model
      (fun j => if j = 0 then 0xE2 else if j = 1 then 0x82 else 0x41) 3 = false := by
  decide

theorem witness_shortUtf8_model_overmax :
    shortUtf8Model
      (fun j => if j = 0 then 0xF4 else if j = 1 then 0x90
        else 0x80) 4 = false := by
  decide

theorem witness_shortUtf8_program_ascii :
    ∃ v st, call shortUtf8Program ExternOracle.never (300 + 3) 0
        [shortUtf8PVal, shortUtf8NVal 3]
        (shortUtf8StartState (fun _ => 0x61) 3) = .ok v st ∧
      v = .scalar (.bool true) := by
  obtain ⟨v, st, hcall, hv⟩ :=
    shortUtf8_program_denotation (fun _ => 0x61) 3 (by decide)
  refine ⟨v, st, hcall, ?_⟩
  rw [hv, witness_shortUtf8_model_ascii]

theorem witness_shortUtf8_program_bad_lead :
    ∃ v st, call shortUtf8Program ExternOracle.never (300 + 1) 0
        [shortUtf8PVal, shortUtf8NVal 1]
        (shortUtf8StartState (fun _ => 0x80) 1) = .ok v st ∧
      v = .scalar (.bool false) := by
  obtain ⟨v, st, hcall, hv⟩ :=
    shortUtf8_program_denotation (fun _ => 0x80) 1 (by decide)
  refine ⟨v, st, hcall, ?_⟩
  rw [hv, witness_shortUtf8_model_bad_lead]

end Zjson.Theory.ZigSubset.SourceClosure
