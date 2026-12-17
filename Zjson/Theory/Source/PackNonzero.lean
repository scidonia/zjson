/-
The `packNonzero` kernel: its literal elaborated core term, the precondition,
invariant, exit contract, and postcondition, the specific evaluation helpers,
the two loop-body executions, and the total-correctness theorem.
-/

import Zjson.Theory.Source.Rules

namespace Zjson.Theory.Source

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-! ## The literal elaborated core term -/

def S (a b : Nat) : Span := ⟨a, b⟩

def condExpr : Expr :=
  .cmp (S 106 117) .lt (.local (S 106 107) 2 .usize)
    (.len (S 110 117) (.local (S 110 113) 0 .sliceConstU8))

def loadExpr : Expr :=
  .loadByte (S 139 145) (.local (S 139 142) 0 .sliceConstU8)
    (.local (S 143 144) 2 .usize)

def iteCond : Expr :=
  .cmp (S 159 165) .ne (.local (S 159 160) 4 .u8) (.u8Lit (S 164 165) 0)

def storeStmt : Stmt :=
  .store (S 181 192) (.local (S 181 184) 1 .sliceU8)
    (.local (S 185 186) 3 .usize) (.local (S 190 191) 4 .u8)

def incK : Expr :=
  .add (S 209 214) (.local (S 209 210) 3 .usize) (.usizeLit (S 213 214) 1)

def incI : Expr :=
  .add (S 238 243) (.local (S 238 239) 2 .usize) (.usizeLit (S 242 243) 1)

def incKStmt : Stmt := .assign (S 205 215) 3 incK
def incIStmt : Stmt := .assign (S 234 244) 2 incI

def thenBlock : Stmt :=
  .block (S 167 225)
    (.seq (S 181 225) storeStmt (.seq (S 205 225) incKStmt (.skip (S 167 225))))

def iteStmt : Stmt := .ite (S 155 225) iteCond thenBlock (.skip (S 155 225))

def loopBody : Stmt :=
  .block (S 119 250)
    (.decl (S 129 146) .const 4 .u8 loadExpr
      (.seq (S 155 250) iteStmt (.seq (S 234 250) incIStmt (.skip (S 119 250)))))

def whileStmt : Stmt := .while (S 99 250) condExpr loopBody

def restStmt : Stmt :=
  .seq (S 255 266) (.ret (S 255 264) (.local (S 262 263) 3 .usize)) (.skip (S 49 266))

def packNonzeroBody : Stmt :=
  .block (S 49 266)
    (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
      (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
        (.seq (S 99 266) whileStmt restStmt)))

def packNonzeroCore : Func :=
  { span := S 0 266
    name := "packNonzero"
    params := [⟨S 15 30, 0, .sliceConstU8⟩, ⟨S 32 41, 1, .sliceU8⟩]
    ret := .usize
    body := packNonzeroBody }

example : packNonzeroCore.wf = true := by decide

/-! ## Precondition, invariant, exit contract, postcondition -/

/-- The kernel's parameter side condition: distinct allocations, output capacity
for the input, and both slice lengths representable at `usize`. -/
structure PackPre (srcId dstId srcLen dstLen : Nat) : Prop where
  distinct : srcId ≠ dstId
  capacity : srcLen ≤ dstLen
  srcLenLt : srcLen < 2 ^ 64
  dstLenLt : dstLen < 2 ^ 64

/-- The invariant at the loop head, indexed by the variant `srcLen - i`: the
canonical environment and heap, `i ≤ srcLen`, and the write cursor exactly at the
compaction count. -/
def PackInv (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) : Nat → Env → Heap → Prop :=
  fun n l h => ∃ (i k : Nat),
    i ≤ srcLen ∧ k = countNZ f i ∧ k ≤ dstLen ∧
    l = env k i (srcDesc srcId srcLen) (dstDesc dstId dstLen) ∧
    h = heapAt srcId dstId srcLen dstLen f g di i k base ∧
    n = srcLen - i

/-- The loop's exit state: the counter has reached the input length. -/
def PackDone (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) : Env → Heap → Prop :=
  fun l h => ∃ k,
    k = countNZ f srcLen ∧ k ≤ dstLen ∧
    l = env k srcLen (srcDesc srcId srcLen) (dstDesc dstId dstLen) ∧
    h = heapAt srcId dstId srcLen dstLen f g di srcLen k base

/-- The kernel postcondition: the return is `countNZ f srcLen`; every destination
byte inside the written prefix is the compaction byte and initialized; every
destination byte outside it keeps its original byte and initialization; the source
allocation is unchanged. -/
def PackPost (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (v : Zjson.Semantics.Exec.Value) (h : Heap) : Prop :=
  v = .scalar (.usize (UInt64.ofNat (countNZ f srcLen))) ∧
    (∀ j : Nat, j < countNZ f srcLen →
      Heap.byte? h dstId j = some (nthNZ f srcLen j) ∧
      Heap.initialized h dstId j = true) ∧
    (∀ j : Nat, countNZ f srcLen ≤ j → j < dstLen →
      Heap.byte? h dstId j = some (g j) ∧
      Heap.initialized h dstId j = di j) ∧
    h.lookup srcId = some (srcAlloc srcLen f)

/-! ## Specific evaluation helpers -/

theorem eval_cond (k i : Nat) (src dst : SliceDesc) (h : Heap)
    (hi : i < 2 ^ 64) (hlen : src.length < 2 ^ 64) :
    eval (env k i src dst) h condExpr
      = .ok (.scalar (.bool (decide (i < src.length)))) := by
  simp [condExpr, eval, lift2, cmp?, cmpNat, Value.toNat?, env, Env.lookup,
        Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlen]

theorem eval_load (srcId dstId srcLen dstLen i k : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (base : AllocId → Option Alloc) (hi : i < srcLen)
    (hi64 : i < 2 ^ 64) :
    eval (env k i (srcDesc srcId srcLen) (dstDesc dstId dstLen))
         (heapAt srcId dstId srcLen dstLen f g di i k base) loadExpr
      = .ok (.scalar (.u8 (f i))) := by
  simp [loadExpr, eval, env, Env.lookup, Value.toNat?, Nat.mod_eq_of_lt hi64,
        read_src srcId dstId srcLen dstLen f g di i k base hi]

theorem eval_iteCond_true (srcId dstId srcLen dstLen i k : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (base : AllocId → Option Alloc) (hb : f i ≠ 0) :
    eval (envD (f i) k i (srcDesc srcId srcLen) (dstDesc dstId dstLen))
         (heapAt srcId dstId srcLen dstLen f g di i k base) iteCond
      = .ok (.scalar (.bool true)) := by
  simp [iteCond, eval, lift2, cmp?, envD, env, Env.lookup, Value.scalar.injEq, hb]

theorem eval_iteCond_false (srcId dstId srcLen dstLen i k : Nat) (f g : Nat → UInt8)
    (di : Nat → Bool) (base : AllocId → Option Alloc) (hb : f i = 0) :
    eval (envD (f i) k i (srcDesc srcId srcLen) (dstDesc dstId dstLen))
         (heapAt srcId dstId srcLen dstLen f g di i k base) iteCond
      = .ok (.scalar (.bool false)) := by
  simp [iteCond, eval, lift2, cmp?, envD, env, Env.lookup, hb]

theorem eval_add3 (b : UInt8) (k i : Nat) (src dst : SliceDesc) (h : Heap)
    (hk : k < 2 ^ 64) (hk1 : k + 1 < 2 ^ 64) :
    eval (envD b k i src dst) h incK
      = .ok (.scalar (.usize (UInt64.ofNat (k + 1)))) := by
  have hb : k + 1 ≤ 18446744073709551615 := by omega
  simp [incK, eval, lift2, add?, arithTy, Zjson.Core.Value.ty, Value.toNat?,
        Value.ofNatAt, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.maxValue,
        envD, env, Env.lookup, Nat.mod_eq_of_lt hk, hb]

theorem eval_add2 (b : UInt8) (k i : Nat) (src dst : SliceDesc) (h : Heap)
    (hi : i < 2 ^ 64) (hi1 : i + 1 < 2 ^ 64) :
    eval (envD b k i src dst) h incI
      = .ok (.scalar (.usize (UInt64.ofNat (i + 1)))) := by
  have hi' : i + 1 ≤ 18446744073709551615 := by omega
  simp [incI, eval, lift2, add?, arithTy, Zjson.Core.Value.ty, Value.toNat?,
        Value.ofNatAt, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.maxValue,
        envD, env, Env.lookup, Nat.mod_eq_of_lt hi, hi']

theorem assign_envD_3 (b : UInt8) (k i : Nat) (src dst : SliceDesc) :
    Env.assign? (envD b k i src dst) 3 (.scalar (.usize (UInt64.ofNat (k + 1))))
      = .ok (envD b (k + 1) i src dst) := by
  simp [Env.assign?, envD, env]

theorem assign_envD_2 (b : UInt8) (k i : Nat) (src dst : SliceDesc) :
    Env.assign? (envD b k i src dst) 2 (.scalar (.usize (UInt64.ofNat (i + 1))))
      = .ok (envD b k (i + 1) src dst) := by
  simp [Env.assign?, envD, env]

theorem drop_envD (b : UInt8) (k i : Nat) (src dst : SliceDesc) :
    Env.drop (envD b k i src dst) 4 = env k i src dst := by
  simp [Env.drop, envD, env]

/-! ## Loop-body executions -/

theorem bodyRun_nonzero
    (srcId dstId srcLen dstLen i k : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (F : List Frame)
    (hne : srcId ≠ dstId) (hk : k = countNZ f i) (hklen : k < dstLen)
    (hi : i < srcLen) (hi64 : i < 2 ^ 64) (hsrc64 : srcLen < 2 ^ 64)
    (hdst64 : dstLen < 2 ^ 64) (hb : f i ≠ 0) :
    ∃ K : Nat,
      Steps K
        ⟨env k i (srcDesc srcId srcLen) (dstDesc dstId dstLen),
         heapAt srcId dstId srcLen dstLen f g di i k base, .run loopBody,
         Frame.while condExpr loopBody :: F⟩
        (finish (env (k + 1) (i + 1) (srcDesc srcId srcLen) (dstDesc dstId dstLen))
          ((heapAt srcId dstId srcLen dstLen f g di i k base).setByte dstId k (f i))
          (Frame.while condExpr loopBody :: F)) := by
  let e0 := env k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
  let e4 := envD (f i) k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
  let E := srcDesc srcId srcLen
  let D := dstDesc dstId dstLen
  let h0 := heapAt srcId dstId srcLen dstLen f g di i k base
  let h1 := (heapAt srcId dstId srcLen dstLen f g di i k base).setByte dstId k (f i)
  let Fw := Frame.while condExpr loopBody :: F
  let inner := (Stmt.decl (S 129 146) .const 4 .u8 loadExpr
      (Stmt.seq (S 155 250) iteStmt
        (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))))
  let bodySeq := Stmt.seq (S 155 250) iteStmt
      (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
  let thenInner := Stmt.seq (S 181 225) storeStmt
      (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225)))
  have hload : eval e0 h0 loadExpr = .ok (.scalar (.u8 (f i))) := by
    simpa [e0, h0, E, D] using eval_load srcId dstId srcLen dstLen i k f g di base hi hi64
  have hcond : eval e4 h0 iteCond = .ok (.scalar (.bool true)) := by
    simpa [e4, h0, E, D] using
      eval_iteCond_true srcId dstId srcLen dstLen i k f g di base hb
  have hwrite : Slice.write? D h0 k (f i) = .ok h1 := by
    simpa [D, h0, h1, E] using
      write_dst srcId dstId srcLen dstLen f g di i k base hne hklen (f i)
  have hadd3 : eval e4 h1 incK = .ok (.scalar (.usize (UInt64.ofNat (k + 1)))) := by
    have hk64 : k < 2 ^ 64 := by omega
    have hk1 : k + 1 < 2 ^ 64 := by omega
    simpa [e4, h1] using eval_add3 (f i) k i E D h1 hk64 hk1
  have hass3 : Env.assign? e4 3 (.scalar (.usize (UInt64.ofNat (k + 1))))
      = .ok (envD (f i) (k + 1) i E D) := by
    simpa using assign_envD_3 (f i) k i E D
  have hadd2 : eval (envD (f i) (k + 1) i E D) h1 incI
      = .ok (.scalar (.usize (UInt64.ofNat (i + 1)))) := by
    have hi1 : i + 1 < 2 ^ 64 := by omega
    simpa [E, D] using eval_add2 (f i) (k + 1) i E D h1 hi64 hi1
  have hass2 : Env.assign? (envD (f i) (k + 1) i E D) 2
      (.scalar (.usize (UInt64.ofNat (i + 1))))
      = .ok (envD (f i) (k + 1) (i + 1) E D) := by
    simpa using assign_envD_2 (f i) (k + 1) i E D
  have hdrop : Env.drop (envD (f i) (k + 1) (i + 1) E D) 4
      = env (k + 1) (i + 1) E D := by
    simpa using drop_envD (f i) (k + 1) (i + 1) E D
  have s1 : Step ⟨e0, h0, .run loopBody, Fw⟩
      ⟨e0, h0, .run inner, Frame.block :: Fw⟩ := by
    simpa [loopBody, inner, stepBlock] using
      (Step.block e0 h0 Fw (S 119 250) inner)
  have s2 : Step ⟨e0, h0, .run inner, Frame.block :: Fw⟩
      ⟨e4, h0, .run bodySeq, Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.decl e0 h0 (Frame.block :: Fw) (S 129 146) .const 4 .u8 loadExpr bodySeq
    simp only [stepDecl, hload] at h
    simpa [e4, e0, envD] using h
  have s3 : Step ⟨e4, h0, .run bodySeq, Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run iteStmt,
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [bodySeq, stepSeq] using
      (Step.seq e4 h0 (Frame.decl 4 :: Frame.block :: Fw) (S 155 250) iteStmt
        (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250))))
  have s4 : Step ⟨e4, h0, .run iteStmt,
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run thenBlock,
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [iteStmt, stepIte, hcond] using
      (Step.ite e4 h0 _ (S 155 225) iteCond thenBlock (Stmt.skip (S 155 225)))
  have s5 : Step ⟨e4, h0, .run thenBlock,
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run thenInner, Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [thenBlock, thenInner, stepBlock] using
      (Step.block e4 h0 _ (S 167 225) thenInner)
  have s6 : Step ⟨e4, h0, .run thenInner, Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run storeStmt,
        Frame.seq (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225)))
          :: Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [thenInner, stepSeq] using
      (Step.seq e4 h0 (Frame.block :: _) (S 181 225) storeStmt
        (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225))))
  have hl1 : eval e4 h0 (.local (S 181 184) 1 .sliceU8) = .ok (.slice D) := by
    simp [eval, e4, envD, env, Env.lookup, D]
  have hl2 : eval e4 h0 (.local (S 185 186) 3 .usize)
      = .ok (.scalar (.usize (UInt64.ofNat k))) := by
    simp [eval, e4, envD, env, Env.lookup]
  have hn2 : (Zjson.Semantics.Exec.Value.scalar (.usize (UInt64.ofNat k))).toNat?
      = some k := by
    simp [Zjson.Semantics.Exec.Value.toNat?, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have hl3 : eval e4 h0 (.local (S 190 191) 4 .u8) = .ok (.scalar (.u8 (f i))) := by
    simp [eval, e4, envD, env, Env.lookup]
  have hr3 : (Zjson.Semantics.Exec.Value.scalar (Zjson.Core.Value.u8 (f i))).asScalar
      = some (Zjson.Core.Value.u8 (f i)) := rfl
  have s7 : Step ⟨e4, h0, .run storeStmt,
        Frame.seq (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225)))
          :: Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h1, .run (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225))),
        Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.store e4 h0
      (Frame.seq (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225))) ::
        Frame.block :: Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
        :: Frame.decl 4 :: Frame.block :: Fw) (S 181 192) (.local (S 181 184) 1 .sliceU8)
        (.local (S 185 186) 3 .usize) (.local (S 190 191) 4 .u8)
    simp only [stepStore, hl1, hl2, hn2, hl3, hr3, hwrite] at h
    exact h
  have s8 : Step ⟨e4, h1, .run (Stmt.seq (S 205 225) incKStmt (Stmt.skip (S 167 225))),
        Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h1, .run incKStmt,
        Frame.seq (Stmt.skip (S 167 225)) :: Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [stepSeq] using
      (Step.seq e4 h1 (Frame.block :: _) (S 205 225) incKStmt (Stmt.skip (S 167 225)))
  have s9 : Step ⟨e4, h1, .run incKStmt,
        Frame.seq (Stmt.skip (S 167 225)) :: Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨envD (f i) (k + 1) i E D, h1, .run (Stmt.skip (S 167 225)),
        Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.assign e4 h1 (Frame.seq (Stmt.skip (S 167 225)) :: Frame.block ::
      Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
      :: Frame.decl 4 :: Frame.block :: Fw) (S 205 215) 3 incK
    simp only [stepAssign, hadd3, hass3] at h
    simpa [finish_seq, incKStmt] using h
  have s10 : Step ⟨envD (f i) (k + 1) i E D, h1, .run (Stmt.skip (S 167 225)),
        Frame.block ::
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨envD (f i) (k + 1) i E D, h1,
        .run (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250))),
        Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.skip (envD (f i) (k + 1) i E D) h1
      (Frame.block :: Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
        :: Frame.decl 4 :: Frame.block :: Fw) (S 167 225)
    simp only [stepSkip] at h
    simpa [finish_block, finish_seq] using h
  have s11 : Step ⟨envD (f i) (k + 1) i E D, h1,
        .run (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250))),
        Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨envD (f i) (k + 1) i E D, h1, .run incIStmt,
        Frame.seq (Stmt.skip (S 119 250)) :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [stepSeq] using
      (Step.seq (envD (f i) (k + 1) i E D) h1 (Frame.decl 4 :: Frame.block :: Fw)
        (S 234 250) incIStmt (Stmt.skip (S 119 250)))
  have s12 : Step ⟨envD (f i) (k + 1) i E D, h1, .run incIStmt,
        Frame.seq (Stmt.skip (S 119 250)) :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨envD (f i) (k + 1) (i + 1) E D, h1, .run (Stmt.skip (S 119 250)),
        Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.assign (envD (f i) (k + 1) i E D) h1
      (Frame.seq (Stmt.skip (S 119 250)) :: Frame.decl 4 :: Frame.block :: Fw)
      (S 234 244) 2 incI
    simp only [stepAssign, hadd2, hass2] at h
    simpa [finish_seq, incIStmt] using h
  have s13 : Step ⟨envD (f i) (k + 1) (i + 1) E D, h1, .run (Stmt.skip (S 119 250)),
        Frame.decl 4 :: Frame.block :: Fw⟩
      (finish (env (k + 1) (i + 1) E D) h1 (Frame.while condExpr loopBody :: F)) := by
    have h := Step.skip (envD (f i) (k + 1) (i + 1) E D) h1
      (Frame.decl 4 :: Frame.block :: Fw) (S 119 250)
    simp only [stepSkip] at h
    simpa [finish_decl, finish_block, hdrop, Fw] using h
  exact ⟨13, Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (Steps.succ s4
    (Steps.succ s5 (Steps.succ s6 (Steps.succ s7 (Steps.succ s8 (Steps.succ s9
    (Steps.succ s10 (Steps.succ s11 (Steps.succ s12 (Steps.succ s13 (Steps.zero _)))))))))))))⟩

theorem bodyRun_zero
    (srcId dstId srcLen dstLen i k : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (F : List Frame)
    (hne : srcId ≠ dstId) (hi : i < srcLen) (hi64 : i < 2 ^ 64)
    (hsrc64 : srcLen < 2 ^ 64) (hdst64 : dstLen < 2 ^ 64) (hb : f i = 0) :
    ∃ K : Nat,
      Steps K
        ⟨env k i (srcDesc srcId srcLen) (dstDesc dstId dstLen),
         heapAt srcId dstId srcLen dstLen f g di i k base, .run loopBody,
         Frame.while condExpr loopBody :: F⟩
        (finish (env k (i + 1) (srcDesc srcId srcLen) (dstDesc dstId dstLen))
          (heapAt srcId dstId srcLen dstLen f g di i k base)
          (Frame.while condExpr loopBody :: F)) := by
  let e0 := env k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
  let e4 := envD (f i) k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
  let E := srcDesc srcId srcLen
  let D2 := dstDesc dstId dstLen
  let h0 := heapAt srcId dstId srcLen dstLen f g di i k base
  let Fw := Frame.while condExpr loopBody :: F
  let inner := (Stmt.decl (S 129 146) .const 4 .u8 loadExpr
      (Stmt.seq (S 155 250) iteStmt
        (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))))
  let bodySeq := Stmt.seq (S 155 250) iteStmt
      (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
  have hload : eval e0 h0 loadExpr = .ok (.scalar (.u8 (f i))) := by
    simpa [e0, h0, E, D2] using eval_load srcId dstId srcLen dstLen i k f g di base hi hi64
  have hcond : eval e4 h0 iteCond = .ok (.scalar (.bool false)) := by
    simpa [e4, h0, E, D2] using
      eval_iteCond_false srcId dstId srcLen dstLen i k f g di base hb
  have hadd2 : eval e4 h0 incI = .ok (.scalar (.usize (UInt64.ofNat (i + 1)))) := by
    have hi1 : i + 1 < 2 ^ 64 := by omega
    simpa [e4, h0, E, D2] using eval_add2 (f i) k i E D2 h0 hi64 hi1
  have hass2 : Env.assign? e4 2 (.scalar (.usize (UInt64.ofNat (i + 1))))
      = .ok (envD (f i) k (i + 1) E D2) := by
    simpa using assign_envD_2 (f i) k i E D2
  have hdrop : Env.drop (envD (f i) k (i + 1) E D2) 4 = env k (i + 1) E D2 := by
    simpa using drop_envD (f i) k (i + 1) E D2
  have s1 : Step ⟨e0, h0, .run loopBody, Fw⟩
      ⟨e0, h0, .run inner, Frame.block :: Fw⟩ := by
    simpa [loopBody, inner, stepBlock] using (Step.block e0 h0 Fw (S 119 250) inner)
  have s2 : Step ⟨e0, h0, .run inner, Frame.block :: Fw⟩
      ⟨e4, h0, .run bodySeq, Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.decl e0 h0 (Frame.block :: Fw) (S 129 146) .const 4 .u8 loadExpr bodySeq
    simp only [stepDecl, hload] at h
    simpa [e4, e0, envD] using h
  have s3 : Step ⟨e4, h0, .run bodySeq, Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run iteStmt,
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [bodySeq, stepSeq] using
      (Step.seq e4 h0 (Frame.decl 4 :: Frame.block :: Fw) (S 155 250) iteStmt
        (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250))))
  have s4 : Step ⟨e4, h0, .run iteStmt,
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run (Stmt.skip (S 155 225)),
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.ite e4 h0
      (Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
        :: Frame.decl 4 :: Frame.block :: Fw) (S 155 225) iteCond thenBlock
      (Stmt.skip (S 155 225))
    simp only [stepIte, hcond] at h
    simpa [iteStmt] using h
  have s5 : Step ⟨e4, h0, .run (Stmt.skip (S 155 225)),
        Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
          :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250))),
        Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.skip e4 h0
      (Frame.seq (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250)))
        :: Frame.decl 4 :: Frame.block :: Fw) (S 155 225)
    simp only [stepSkip] at h
    simpa [finish_seq] using h
  have s6 : Step ⟨e4, h0, .run (Stmt.seq (S 234 250) incIStmt (Stmt.skip (S 119 250))),
        Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨e4, h0, .run incIStmt,
        Frame.seq (Stmt.skip (S 119 250)) :: Frame.decl 4 :: Frame.block :: Fw⟩ := by
    simpa [stepSeq] using
      (Step.seq e4 h0 (Frame.decl 4 :: Frame.block :: Fw) (S 234 250) incIStmt
        (Stmt.skip (S 119 250)))
  have s7 : Step ⟨e4, h0, .run incIStmt,
        Frame.seq (Stmt.skip (S 119 250)) :: Frame.decl 4 :: Frame.block :: Fw⟩
      ⟨envD (f i) k (i + 1) E D2, h0, .run (Stmt.skip (S 119 250)),
        Frame.decl 4 :: Frame.block :: Fw⟩ := by
    have h := Step.assign e4 h0
      (Frame.seq (Stmt.skip (S 119 250)) :: Frame.decl 4 :: Frame.block :: Fw)
      (S 234 244) 2 incI
    simp only [stepAssign, hadd2, hass2] at h
    simpa [finish_seq, incIStmt] using h
  have s8 : Step ⟨envD (f i) k (i + 1) E D2, h0, .run (Stmt.skip (S 119 250)),
        Frame.decl 4 :: Frame.block :: Fw⟩
      (finish (env k (i + 1) E D2) h0 (Frame.while condExpr loopBody :: F)) := by
    have h := Step.skip (envD (f i) k (i + 1) E D2) h0
      (Frame.decl 4 :: Frame.block :: Fw) (S 119 250)
    simp only [stepSkip] at h
    simpa [finish_decl, finish_block, hdrop, Fw] using h
  exact ⟨8, Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (Steps.succ s4
    (Steps.succ s5 (Steps.succ s6 (Steps.succ s7 (Steps.succ s8 (Steps.zero _))))))))⟩

/-! ## Total correctness -/

/-- `packNonzero` is totally correct: from the canonical start state, for every
retained resource whose allocations are not the destination, the machine returns
`countNZ f srcLen` in finitely many steps, with the exact initialized output
prefix, the preserved suffix, and the unchanged source allocation. -/
theorem packNonzero_correct
    (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc) (R : AllocId → Alloc → Prop)
    (hpre : PackPre srcId dstId srcLen dstLen)
    (hR : ∀ (id : AllocId) (a : Alloc), R id a → id ≠ dstId) :
    SourceTotalCorrect
      ⟨kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen),
       heapAt srcId dstId srcLen dstLen f g di 0 0 base,
       .run packNonzeroBody, []⟩
      (fun l h =>
        l = kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen) ∧
        h = heapAt srcId dstId srcLen dstLen f g di 0 0 base)
      (fun v h => PackPost srcId dstId srcLen dstLen f g di base v h)
      R := by
  intro hpre'
  obtain ⟨_, _⟩ := hpre'
  have hne : srcId ≠ dstId := hpre.distinct
  have hcap : srcLen ≤ dstLen := hpre.capacity
  have hsrc64 : srcLen < 2 ^ 64 := hpre.srcLenLt
  have hdst64 : dstLen < 2 ^ 64 := hpre.dstLenLt
  let E := srcDesc srcId srcLen
  let D := dstDesc dstId dstLen
  let h0 := heapAt srcId dstId srcLen dstLen f g di 0 0 base
  let F : List Frame := [Frame.seq restStmt, Frame.decl 3, Frame.decl 2, Frame.block]
  -- the four prefix steps from the body entry to the loop head
  have s1 : Step ⟨kernelEnv E D, h0, .run packNonzeroBody, []⟩
      ⟨kernelEnv E D, h0,
        .run (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
          (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
            (.seq (S 99 266) whileStmt restStmt))), [Frame.block]⟩ := by
    simpa [packNonzeroBody, stepBlock] using
      (Step.block (kernelEnv E D) h0 [] (S 49 266)
        (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
          (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
            (.seq (S 99 266) whileStmt restStmt))))
  have s2 : Step ⟨kernelEnv E D, h0,
        .run (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
          (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
            (.seq (S 99 266) whileStmt restStmt))), [Frame.block]⟩
      ⟨⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D, h0,
        .run (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
          (.seq (S 99 266) whileStmt restStmt)), [Frame.decl 2, Frame.block]⟩ := by
    have h := Step.decl (kernelEnv E D) h0 [Frame.block] (S 55 72) .var 2 .usize
      (.usizeLit (S 70 71) 0)
      (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
        (.seq (S 99 266) whileStmt restStmt))
    simp only [stepDecl, eval] at h
    simpa using h
  have s3 : Step ⟨⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D, h0,
        .run (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
          (.seq (S 99 266) whileStmt restStmt)), [Frame.decl 2, Frame.block]⟩
      ⟨⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D,
        h0, .run (.seq (S 99 266) whileStmt restStmt),
        [Frame.decl 3, Frame.decl 2, Frame.block]⟩ := by
    have h := Step.decl (⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D) h0
      [Frame.decl 2, Frame.block] (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
      (.seq (S 99 266) whileStmt restStmt)
    simp only [stepDecl, eval] at h
    simpa using h
  have he : env 0 0 (srcDesc srcId srcLen) (dstDesc dstId dstLen)
      = ⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩
          :: kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen) := by
    simp [env, kernelEnv]
  have s4 : Step ⟨⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩
        :: kernelEnv E D, h0, .run (.seq (S 99 266) whileStmt restStmt),
        [Frame.decl 3, Frame.decl 2, Frame.block]⟩
      ⟨⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D,
        h0, .run whileStmt, F⟩ := by
    simpa [stepSeq, F] using
      (Step.seq (⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩
          :: kernelEnv E D) h0 [Frame.decl 3, Frame.decl 2, Frame.block]
        (S 99 266) whileStmt restStmt)
  have hA : Steps 4 ⟨kernelEnv E D, h0, .run packNonzeroBody, []⟩
      ⟨env 0 0 E D, h0, .run whileStmt, F⟩ := by
    have h4 := Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (Steps.succ s4 (Steps.zero _))))
    simpa [he, E, D, F] using h4
  have hinv0 : PackInv srcId dstId srcLen dstLen f g di base srcLen
      (env 0 0 E D) h0 := by
    refine ⟨0, 0, by omega, by simp [countNZ], by omega, rfl, rfl, by omega⟩
  -- the loop
  obtain ⟨KL, l', h', hstepsL, hdone⟩ :=
    while_rule (sp := S 99 250) (cond := condExpr) (body := loopBody) (F := F)
      (inv := PackInv srcId dstId srcLen dstLen f g di base)
      (done := PackDone srcId dstId srcLen dstLen f g di base)
      (by
        intro n l h hinv
        obtain ⟨i, k, hile, hk, hklen, hl, hh, hn⟩ := hinv
        have hi64 : i < 2 ^ 64 := by omega
        refine ⟨decide (i < srcLen), ?_⟩
        rw [hl, hh]
        exact eval_cond k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
          (heapAt srcId dstId srcLen dstLen f g di i k base) hi64 hsrc64)
      (by
        intro n l h hinv hfalse
        obtain ⟨i, k, hile, hk, hklen, hl, hh, hn⟩ := hinv
        have hi64 : i < 2 ^ 64 := by omega
        rw [hl, hh] at hfalse
        rw [eval_cond k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
          (heapAt srcId dstId srcLen dstLen f g di i k base) hi64 hsrc64] at hfalse
        have hlen : (srcDesc srcId srcLen).length = srcLen := rfl
        have hd : decide (i < srcLen) = false := by
          simpa only [Except.ok.injEq, Zjson.Semantics.Exec.Value.scalar.injEq,
            Zjson.Core.Value.bool.injEq, hlen] using hfalse
        have hge : ¬ i < srcLen := of_decide_eq_false hd
        have hieq : i = srcLen := by omega
        refine ⟨k, ?_, hklen, ?_, ?_⟩
        · rw [hk, hieq]
        · rw [hl, hieq]
        · rw [hh, hieq])
      (by
        intro n l h hinv htrue
        obtain ⟨i, k, hile, hk, hklen, hl, hh, hn⟩ := hinv
        have hi64 : i < 2 ^ 64 := by omega
        rw [hl, hh] at htrue
        rw [eval_cond k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
          (heapAt srcId dstId srcLen dstLen f g di i k base) hi64 hsrc64] at htrue
        have hlen : (srcDesc srcId srcLen).length = srcLen := rfl
        have hd : decide (i < srcLen) = true := by
          simpa only [Except.ok.injEq, Zjson.Semantics.Exec.Value.scalar.injEq,
            Zjson.Core.Value.bool.injEq, hlen] using htrue
        have hiLt : i < srcLen := of_decide_eq_true hd
        have hk_le_i : k ≤ i := by rw [hk]; exact countNZ_le f i
        have hk_dst : k < dstLen := by omega
        have hm : srcLen - (i + 1) < n := by omega
        by_cases hb : f i = 0
        · obtain ⟨K, hsteps⟩ :=
            bodyRun_zero srcId dstId srcLen dstLen i k f g di base F
              hne hiLt hi64 hsrc64 hdst64 hb
          refine ⟨srcLen - (i + 1), hm, K,
            env k (i + 1) (srcDesc srcId srcLen) (dstDesc dstId dstLen),
            heapAt srcId dstId srcLen dstLen f g di (i + 1) k base, ?_, ?_⟩
          · rw [hl, hh, heapAt_zero srcId dstId srcLen dstLen f g di i k base hb]
            exact hsteps
          · refine ⟨i + 1, k, by omega, ?_, hklen, rfl, rfl, rfl⟩
            rw [countNZ_succ_zero f i hb]
            exact hk
        · obtain ⟨K, hsteps⟩ :=
            bodyRun_nonzero srcId dstId srcLen dstLen i k f g di base F
              hne hk hk_dst hiLt hi64 hsrc64 hdst64 hb
          refine ⟨srcLen - (i + 1), hm, K,
            env (k + 1) (i + 1) (srcDesc srcId srcLen) (dstDesc dstId dstLen),
            heapAt srcId dstId srcLen dstLen f g di (i + 1) (k + 1) base, ?_, ?_⟩
          · rw [hl, hh,
              ← heapAt_setByte srcId dstId srcLen dstLen f g di i k base hne hk hb]
            exact hsteps
          · refine ⟨i + 1, k + 1, by omega, ?_, by omega, rfl, rfl, rfl⟩
            rw [countNZ_succ_pos f i hb, hk])
      srcLen (env 0 0 E D) h0 hinv0
  obtain ⟨kk, hk', hklen', hl', hh'⟩ := hdone
  -- the exit: resume the sequence continuation and return local 3
  have hF : finish l' h' F
      = ⟨l', h', .run restStmt, [Frame.decl 3, Frame.decl 2, Frame.block]⟩ := by
    simp [F, finish_seq]
  have s5 : Step (finish l' h' F)
      ⟨l', h', .run (.ret (S 255 264) (.local (S 262 263) 3 .usize)),
        [Frame.seq (.skip (S 49 266)), Frame.decl 3, Frame.decl 2, Frame.block]⟩ := by
    rw [hF]
    simpa [restStmt, stepSeq] using
      (Step.seq l' h' [Frame.decl 3, Frame.decl 2, Frame.block] (S 255 266)
        (.ret (S 255 264) (.local (S 262 263) 3 .usize)) (.skip (S 49 266)))
  have hlook3 : eval l' h' (.local (S 262 263) 3 .usize)
      = .ok (.scalar (.usize (UInt64.ofNat kk))) := by
    rw [hl']
    simp [eval, env, Env.lookup]
  have s6 : Step ⟨l', h', .run (.ret (S 255 264) (.local (S 262 263) 3 .usize)),
        [Frame.seq (.skip (S 49 266)), Frame.decl 3, Frame.decl 2, Frame.block]⟩
      ⟨l', h', .ret (.scalar (.usize (UInt64.ofNat kk))), []⟩ := by
    have h := Step.ret l' h'
      [Frame.seq (.skip (S 49 266)), Frame.decl 3, Frame.decl 2, Frame.block]
      (S 255 264) (.local (S 262 263) 3 .usize)
    simp only [stepRet, hlook3] at h
    exact h
  have hC : Steps 2 (finish l' h' F)
      ⟨l', h', .ret (.scalar (.usize (UInt64.ofNat kk))), []⟩ :=
    Steps.succ s5 (Steps.succ s6 (Steps.zero _))
  have hAll : Steps ((4 + KL) + 2) ⟨kernelEnv E D, h0, .run packNonzeroBody, []⟩
      ⟨l', h', .ret (.scalar (.usize (UInt64.ofNat kk))), []⟩ :=
    steps_trans (steps_trans hA hstepsL) hC
  refine ⟨.scalar (.usize (UInt64.ofNat kk)), h', ?_, ?_, ?_⟩
  · exact ⟨(4 + KL) + 2, l', by simpa [E, D, h0] using hAll⟩
  · -- the postcondition
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hk']
    · intro j hj
      rw [hh']
      have hj' : j < kk := by rw [hk']; exact hj
      exact ⟨heapAt_byte_dst_lt srcId dstId srcLen dstLen f g di srcLen kk base
          (Ne.symm hne) hklen' hj',
        heapAt_init_dst_lt srcId dstId srcLen dstLen f g di srcLen kk base
          (Ne.symm hne) hklen' hj'⟩
    · intro j hj hjd
      rw [hh']
      have hj' : kk ≤ j := by rw [hk']; exact hj
      exact ⟨heapAt_byte_dst_ge srcId dstId srcLen dstLen f g di srcLen kk base
          (Ne.symm hne) hj' hjd,
        heapAt_init_dst_ge srcId dstId srcLen dstLen f g di srcLen kk base
          (Ne.symm hne) hj' hjd⟩
    · rw [hh']
      exact heapAt_lookup_src srcId dstId srcLen dstLen f g di srcLen kk base
  · -- the retained frame
    intro id a hRid hlook
    have hid : id ≠ dstId := hR id a hRid
    rw [hh']
    by_cases his : id = srcId
    · have hs : (heapAt srcId dstId srcLen dstLen f g di 0 0 base).lookup id
          = some (srcAlloc srcLen f) := by
        rw [his]
        exact heapAt_lookup_src srcId dstId srcLen dstLen f g di 0 0 base
      rw [hs] at hlook
      have ha : a = srcAlloc srcLen f := (Option.some.inj hlook).symm
      rw [ha, his]
      exact heapAt_lookup_src srcId dstId srcLen dstLen f g di srcLen kk base
    · have hs1 : (heapAt srcId dstId srcLen dstLen f g di 0 0 base).lookup id = base id :=
        heapAt_lookup_other srcId dstId srcLen dstLen f g di 0 0 base his hid
      have hs2 : (heapAt srcId dstId srcLen dstLen f g di srcLen kk base).lookup id
          = base id :=
        heapAt_lookup_other srcId dstId srcLen dstLen f g di srcLen kk base his hid
      rw [hs1] at hlook
      rw [hs2]
      exact hlook

end Zjson.Theory.Source
