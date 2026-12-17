/-
The source denotations of the shipped builder scalar slices
(`python/src/zigolean_dom.zig`): `utf8SeqLen`, `utf8SeqCp` and
`unicodeWidth`.  Each slice is parsed and encoded into its Z0 `Program` by the
repository encoder (`Encoded.lean` asserts the exact encoded AST), and the
theorems below prove what that program computes.

`utf8SeqLen` is the pure four-way branch on the lead byte; `utf8SeqCp` reads
the first four bytes of the validated sequence through the source's
`[*]const u8` pointer and applies the source masks and shifts; `unicodeWidth`
clamps a code point above `U+10FFFF` to `0x10FFFF`.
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

private abbrev s100 : Span := ⟨0, 100⟩

/-! ## Machine unfolding helpers -/

private theorem runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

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

private theorem runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_expr_cast (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (k : CastKind) (ty : Ty)
    (e : Expr) (v : Val) (st' : State) (v' : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok v st'))
    (hc : evalCast k ty v = .ok v') :
    runTask p o (fuel + 1) (.expr st (.cast s k ty e)) =
      .ev (.ok v' st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hc]

private theorem runTask_expr_index_same (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (ty : Ty) (e i : Expr)
    (vbase vindex v : Val)
    (he : runTask p o fuel (.expr st e) = .ev (.ok vbase st))
    (hi : runTask p o fuel (.expr st i) = .ev (.ok vindex st))
    (hindex : evalIndex st.heap vbase vindex = .ok v) :
    runTask p o (fuel + 1) (.expr st (.index s ty e i)) =
      .ev (.ok v st) := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, he, hi, hindex]

/-! ## Arithmetic and cast evaluation facts -/

private theorem evalBin_lt_u8 (a b : Nat) :
    evalBin .lt (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_lt_u32 (a b : Nat) :
    evalBin .lt (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_gt_u32 (a b : Nat) :
    evalBin .gt (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (b < a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_bitAnd_u8 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.int false 8 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_bitOr_u32 (a b : Nat) :
    evalBin .bitOr (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 (a ||| b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_shl_u32 (a b : Nat) (hb : b < 32) :
    evalBin .shl (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.int false 32 ((a * 2 ^ b) % 2 ^ 32))) := by
  simp [evalBin, Val.ty?, Val.asNat?, hb]

private theorem evalCast_ascribe_u8_u32 (n : Nat) (hn : n < 256) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 8 n)) =
      .ok (.scalar (.int false 32 n)) := by
  have h8 : n < 2 ^ 8 := by simpa using hn
  have h32 : n < 2 ^ 32 := by omega
  simp [evalCast, Ty.u8, Ty.u32, h8, h32]

private theorem evalCast_ascribe_u8_u8 (n : Nat) (hn : n < 256) :
    evalCast .ascribe Ty.u8 (.scalar (.int false 8 n)) =
      .ok (.scalar (.int false 8 n)) := by
  have h8 : n < 2 ^ 8 := by simpa using hn
  simp [evalCast, Ty.u8, h8]

/-! ## `utf8SeqLen` -/

/-- The source model of `utf8SeqLen`. -/
def utf8SeqLenNat (c : Nat) : Nat :=
  if c < 0x80 then 1 else if c < 0xE0 then 2 else if c < 0xF0 then 3 else 4

private theorem utf8SeqLenNat_lt64 (c : Nat) : utf8SeqLenNat c < 2 ^ 64 := by
  unfold utf8SeqLenNat
  by_cases h1 : c < 0x80
  · simp [h1]
  · by_cases h2 : c < 0xE0
    · simp [h1, h2]
    · by_cases h3 : c < 0xF0
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

private theorem utf8SeqLen_body (c : Nat) (hc : c < 2 ^ 8) :
    let p := utf8SeqLenProgram
    let f := utf8SeqLenFunc
    let arg : Val := .scalar (.int false 8 c)
    let stEntry : State :=
      { initialState with env := Env.ofParams f.params [arg], defers := [] }
    let result : Val := .scalar (.int false 64 (utf8SeqLenNat c))
    runTask p ExternOracle.never 99 (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stEntry) := by
  dsimp only
  let p := utf8SeqLenProgram
  let o := ExternOracle.never
  let f := utf8SeqLenFunc
  let arg : Val := .scalar (.int false 8 c)
  let stEntry : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  let result : Val := .scalar (.int false 64 (utf8SeqLenNat c))
  have hlook : Env.lookup stEntry.env 0 =
      some ⟨0, arg, .const⟩ := by
    simp [stEntry, f, utf8SeqLenFunc, Env.ofParams, Env.lookup, arg]
  have hlocal : ∀ (F : Nat),
      runTask p o (F + 1) (.expr stEntry (.local s100 0 Ty.u8)) =
        .ev (.ok arg stEntry) := by
    intro F
    exact runTask_expr_local p o F stEntry s100 0 Ty.u8
      ⟨0, arg, .const⟩ hlook
  have hlit : ∀ (F : Nat) (n : Nat), n < 256 →
      runTask p o (F + 1) (.expr stEntry (.intLit s100 Ty.u8 n)) =
        .ev (.ok (.scalar (.int false 8 n)) stEntry) := by
    intro F n hn
    exact runTask_expr_intLit p o F stEntry s100 Ty.u8 n
      (.scalar (.int false 8 n)) (by
        simp [Val.ofIntAt?, SVal.ofIntAt?, hn])
  have hcond : ∀ (F : Nat) (m : Nat), m < 256 →
      runTask p o (F + 2) (.expr stEntry
        (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 m))) =
        .ev (.ok (.scalar (.bool (decide (c < m)))) stEntry) := by
    intro F m hm
    have hl := hlocal F
    have hr : runTask p o (F + 1) (.expr stEntry (.intLit s100 Ty.u8 m)) =
        .ev (.ok (.scalar (.int false 8 m)) stEntry) := by
      simpa using hlit F m hm
    have hb := runTask_expr_binop p o (F + 1) stEntry s100 .bool .lt
      (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 m)
      arg (.scalar (.int false 8 m))
      (.scalar (.bool (decide (c < m)))) hl hr (evalBin_lt_u8 c m)
    simpa [arg] using hb
  let ite1LE : Stmt :=
    .ite s100
      (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
      (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100)
  let ite2LE : Stmt :=
    .ite s100
      (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
      (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100)
  let ite3LE : Stmt :=
    .ite s100
      (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
      (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100)
  let ret4LE : Stmt := .ret s100 (.intLit s100 Ty.usize 4)
  let seq3LE : Stmt := .seq s100 ite3LE ret4LE
  let seq2LE : Stmt := .seq s100 ite2LE seq3LE
  have hret : ∀ (F : Nat) (n : Nat), n < 2 ^ 64 →
      runTask p o (F + 2) (.stmt stEntry
        (.ret s100 (.intLit s100 Ty.usize n))) =
        .ex (.returned (.scalar (.int false 64 n)) stEntry) := by
    intro F n hn
    have hexpr : runTask p o (F + 1) (.expr stEntry
        (.intLit s100 Ty.usize n)) =
        .ev (.ok (.scalar (.int false 64 n)) stEntry) :=
      runTask_expr_intLit p o F stEntry s100 Ty.usize n
        (.scalar (.int false 64 n)) (by
          simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hn])
    exact runTask_stmt_ret p o (F + 1) stEntry s100
      (.intLit s100 Ty.usize n) _ stEntry hexpr
  have hskip : ∀ (F : Nat),
      runTask p o (F + 1) (.stmt stEntry (.skip s100)) =
        .ex (.normal stEntry) := by
    intro F
    exact runTask_stmt_skip p o F stEntry s100
  by_cases h1 : c < 0x80
  · have hc1 : runTask p o 96 (.expr stEntry
        (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))) =
        .ev (.ok (.scalar (.bool true)) stEntry) := by
      have h := hcond 94 0x80 (by decide)
      simpa [h1] using h
    have hb1 : runTask p o 96 (.stmt stEntry
        (.ret s100 (.intLit s100 Ty.usize 1))) =
        .ex (.returned (.scalar (.int false 64 1)) stEntry) :=
      hret 94 1 (by decide)
    have hite1 : runTask p o 97 (.stmt stEntry
        (.ite s100
          (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
          (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))) =
        .ex (.returned (.scalar (.int false 64 1)) stEntry) :=
      runTask_stmt_ite_true p o 96 stEntry s100 _ _ _ _ hc1 hb1
    have hseq1 := runTask_stmt_seq_returned p o 97 stEntry s100
      ite1LE seq2LE (.scalar (.int false 64 1)) stEntry hite1
    have hbody : runTask p o 98 (.stmt stEntry
        (.seq s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
            (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
              (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
                (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
              (.ret s100 (.intLit s100 Ty.usize 4)))))) =
        .ex (.returned (.scalar (.int false 64 1)) stEntry) := hseq1
    have hblock := runTask_stmt_block_returned p o 97 stEntry f.span f.body
      (.scalar (.int false 64 1)) stEntry
      (by simpa [f, utf8SeqLenFunc] using hbody) rfl
    simpa [f, utf8SeqLenFunc, utf8SeqLenNat, h1, stEntry] using hblock
  · by_cases h2 : c < 0xE0
    · -- second branch
      have hc1 : runTask p o 96 (.expr stEntry
          (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))) =
          .ev (.ok (.scalar (.bool false)) stEntry) := by
        have h := hcond 94 0x80 (by decide)
        simpa [h1] using h
      have hskip1 : runTask p o 96 (.stmt stEntry (.skip s100)) =
          .ex (.normal stEntry) := by
        have h := hskip 95
        simpa using h
      have hite1n : runTask p o 97 (.stmt stEntry
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
            (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))) =
          .ex (.normal stEntry) :=
        runTask_stmt_ite_false p o 96 stEntry s100 _ _ _ _ hc1 hskip1
      have hc2 : runTask p o 95 (.expr stEntry
          (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))) =
          .ev (.ok (.scalar (.bool true)) stEntry) := by
        have h := hcond 93 0xE0 (by decide)
        simpa [h2] using h
      have hb2 : runTask p o 95 (.stmt stEntry
          (.ret s100 (.intLit s100 Ty.usize 2))) =
          .ex (.returned (.scalar (.int false 64 2)) stEntry) :=
        hret 93 2 (by decide)
      have hite2 : runTask p o 96 (.stmt stEntry
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
            (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))) =
          .ex (.returned (.scalar (.int false 64 2)) stEntry) :=
        runTask_stmt_ite_true p o 95 stEntry s100 _ _ _ _ hc2 hb2
      have hseq2 := runTask_stmt_seq_returned p o 96 stEntry s100
        ite2LE seq3LE (.scalar (.int false 64 2)) stEntry hite2
      have hseq1 := runTask_stmt_seq p o 97 stEntry s100
        (.ite s100
          (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
          (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
        (.seq s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
            (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
              (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
            (.ret s100 (.intLit s100 Ty.usize 4))))
        stEntry (.ex (.returned (.scalar (.int false 64 2)) stEntry))
        hite1n hseq2
      have hbody : runTask p o 98 (.stmt stEntry
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
              (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
                (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
              (.seq s100
                (.ite s100
                  (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
                  (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
                (.ret s100 (.intLit s100 Ty.usize 4)))))) =
          .ex (.returned (.scalar (.int false 64 2)) stEntry) := hseq1
      have hblock := runTask_stmt_block_returned p o 97 stEntry f.span f.body
        (.scalar (.int false 64 2)) stEntry
        (by simpa [f, utf8SeqLenFunc] using hbody) rfl
      simpa [f, utf8SeqLenFunc, utf8SeqLenNat, h1, h2, stEntry] using hblock
    · by_cases h3 : c < 0xF0
      · -- third branch
        have hc1 : runTask p o 96 (.expr stEntry
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))) =
            .ev (.ok (.scalar (.bool false)) stEntry) := by
          have h := hcond 94 0x80 (by decide); simpa [h1] using h
        have hite1n : runTask p o 97 (.stmt stEntry
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
              (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))) =
            .ex (.normal stEntry) :=
          runTask_stmt_ite_false p o 96 stEntry s100 _ _ _ _
            hc1 (by simpa using hskip 95)
        have hc2 : runTask p o 95 (.expr stEntry
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))) =
            .ev (.ok (.scalar (.bool false)) stEntry) := by
          have h := hcond 93 0xE0 (by decide); simpa [h2] using h
        have hite2n : runTask p o 96 (.stmt stEntry
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
              (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))) =
            .ex (.normal stEntry) :=
          runTask_stmt_ite_false p o 95 stEntry s100 _ _ _ _
            hc2 (by simpa using hskip 94)
        have hc3 : runTask p o 94 (.expr stEntry
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))) =
            .ev (.ok (.scalar (.bool true)) stEntry) := by
          have h := hcond 92 0xF0 (by decide); simpa [h3] using h
        have hb3 : runTask p o 94 (.stmt stEntry
            (.ret s100 (.intLit s100 Ty.usize 3))) =
            .ex (.returned (.scalar (.int false 64 3)) stEntry) :=
          hret 92 3 (by decide)
        have hite3 : runTask p o 95 (.stmt stEntry
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
              (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))) =
            .ex (.returned (.scalar (.int false 64 3)) stEntry) :=
          runTask_stmt_ite_true p o 94 stEntry s100 _ _ _ _ hc3 hb3
        have hseq3 := runTask_stmt_seq_returned p o 95 stEntry s100
          ite3LE ret4LE (.scalar (.int false 64 3)) stEntry hite3
        have hseq2 := runTask_stmt_seq p o 96 stEntry s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
            (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
              (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
            (.ret s100 (.intLit s100 Ty.usize 4)))
          stEntry (.ex (.returned (.scalar (.int false 64 3)) stEntry))
          hite2n hseq3
        have hseq1 := runTask_stmt_seq p o 97 stEntry s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
            (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
              (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
                (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
              (.ret s100 (.intLit s100 Ty.usize 4))))
          stEntry (.ex (.returned (.scalar (.int false 64 3)) stEntry))
          hite1n hseq2
        have hbody : runTask p o 98 (.stmt stEntry
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
                (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
              (.seq s100
                (.ite s100
                  (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
                  (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
                (.seq s100
                  (.ite s100
                    (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
                    (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
                  (.ret s100 (.intLit s100 Ty.usize 4)))))) =
            .ex (.returned (.scalar (.int false 64 3)) stEntry) := hseq1
        have hblock := runTask_stmt_block_returned p o 97 stEntry f.span f.body
          (.scalar (.int false 64 3)) stEntry
          (by simpa [f, utf8SeqLenFunc] using hbody) rfl
        simpa [f, utf8SeqLenFunc, utf8SeqLenNat, h1, h2, h3, stEntry] using hblock
      · -- fourth branch
        have hc1 : runTask p o 96 (.expr stEntry
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))) =
            .ev (.ok (.scalar (.bool false)) stEntry) := by
          have h := hcond 94 0x80 (by decide); simpa [h1] using h
        have hite1n : runTask p o 97 (.stmt stEntry
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
              (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))) =
            .ex (.normal stEntry) :=
          runTask_stmt_ite_false p o 96 stEntry s100 _ _ _ _
            hc1 (by simpa using hskip 95)
        have hc2 : runTask p o 95 (.expr stEntry
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))) =
            .ev (.ok (.scalar (.bool false)) stEntry) := by
          have h := hcond 93 0xE0 (by decide); simpa [h2] using h
        have hite2n : runTask p o 96 (.stmt stEntry
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
              (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))) =
            .ex (.normal stEntry) :=
          runTask_stmt_ite_false p o 95 stEntry s100 _ _ _ _
            hc2 (by simpa using hskip 94)
        have hc3 : runTask p o 94 (.expr stEntry
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))) =
            .ev (.ok (.scalar (.bool false)) stEntry) := by
          have h := hcond 92 0xF0 (by decide); simpa [h3] using h
        have hite3n : runTask p o 95 (.stmt stEntry
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
              (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))) =
            .ex (.normal stEntry) :=
          runTask_stmt_ite_false p o 94 stEntry s100 _ _ _ _
            hc3 (by simpa using hskip 93)
        have hret4 : runTask p o 95 (.stmt stEntry
            (.ret s100 (.intLit s100 Ty.usize 4))) =
            .ex (.returned (.scalar (.int false 64 4)) stEntry) :=
          hret 93 4 (by decide)
        have hseq3 := runTask_stmt_seq p o 95 stEntry s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
            (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
          (.ret s100 (.intLit s100 Ty.usize 4))
          stEntry (.ex (.returned (.scalar (.int false 64 4)) stEntry))
          hite3n hret4
        have hseq2 := runTask_stmt_seq p o 96 stEntry s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
            (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
              (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
            (.ret s100 (.intLit s100 Ty.usize 4)))
          stEntry (.ex (.returned (.scalar (.int false 64 4)) stEntry))
          hite2n hseq3
        have hseq1 := runTask_stmt_seq p o 97 stEntry s100
          (.ite s100
            (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
            (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
              (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
                (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
              (.ret s100 (.intLit s100 Ty.usize 4))))
          stEntry (.ex (.returned (.scalar (.int false 64 4)) stEntry))
          hite1n hseq2
        have hbody : runTask p o 98 (.stmt stEntry
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0x80))
                (.ret s100 (.intLit s100 Ty.usize 1)) (.skip s100))
              (.seq s100
                (.ite s100
                  (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xE0))
                  (.ret s100 (.intLit s100 Ty.usize 2)) (.skip s100))
                (.seq s100
                  (.ite s100
                    (.binop s100 .bool .lt (.local s100 0 Ty.u8) (.intLit s100 Ty.u8 0xF0))
                    (.ret s100 (.intLit s100 Ty.usize 3)) (.skip s100))
                  (.ret s100 (.intLit s100 Ty.usize 4)))))) =
            .ex (.returned (.scalar (.int false 64 4)) stEntry) := hseq1
        have hblock := runTask_stmt_block_returned p o 97 stEntry f.span f.body
          (.scalar (.int false 64 4)) stEntry
          (by simpa [f, utf8SeqLenFunc] using hbody) rfl
        simpa [f, utf8SeqLenFunc, utf8SeqLenNat, h1, h2, h3, stEntry] using hblock

theorem utf8SeqLen_program_wf : utf8SeqLenProgram.wf = true := by decide

theorem utf8SeqLen_program_denotation (c : Nat) (hc : c < 2 ^ 8) :
    runRaw utf8SeqLenProgram ExternOracle.never 100
        [Val.scalar (.int false 8 c)] =
      (.ok (.scalar (.int false 64 (utf8SeqLenNat c))) initialState :
        Zjson.Theory.ZigSubset.RunRes) := by
  let p := utf8SeqLenProgram
  let f := utf8SeqLenFunc
  let arg : Val := .scalar (.int false 8 c)
  let result : Val := .scalar (.int false 64 (utf8SeqLenNat c))
  have hfunc : p.func? 0 = some f := by
    simp [p, utf8SeqLenProgram, f, utf8SeqLenFunc, Program.func?]
  have hlen : ([arg] : List Val).length = f.params.length := rfl
  have hty : result.hasTy f.ret = true := by
    simp [result, f, utf8SeqLenFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hbody := utf8SeqLen_body c hc
  have hcall := runTask_call_returned p ExternOracle.never 99 0 [arg]
    initialState f result _ hfunc hlen hbody hty
  have hcall' : runTask p ExternOracle.never 100 (.call 0 [arg] initialState) =
      .run (.ok result initialState) := by
    simpa [initialState] using hcall
  have hres : call p ExternOracle.never 100 p.entry [arg] initialState =
      .ok result initialState := by
    change (runTask p ExternOracle.never 100
      (.call p.entry [arg] initialState)).asRun = .ok result initialState
    rw [show p.entry = 0 from rfl, hcall']
    rfl
  simpa [runRaw, p, utf8SeqLenProgram] using hres

theorem witness_utf8SeqLen_ascii :
    runRaw utf8SeqLenProgram ExternOracle.never 100
      [Val.scalar (.int false 8 0x41)] =
    .ok (.scalar (.int false 64 1)) initialState := by
  simpa [utf8SeqLenNat] using
    (utf8SeqLen_program_denotation 0x41 (by decide))

theorem witness_utf8SeqLen_four :
    runRaw utf8SeqLenProgram ExternOracle.never 100
      [Val.scalar (.int false 8 0xF0)] =
    .ok (.scalar (.int false 64 4)) initialState := by
  simpa [utf8SeqLenNat] using
    (utf8SeqLen_program_denotation 0xF0 (by decide))

/-! ## `unicodeWidth` -/

/-- The source model of `unicodeWidth`: the clamped width. -/
def unicodeWidthNat (maxchar : Nat) : Nat :=
  if maxchar > 0x10FFFF then 0x10FFFF else maxchar

private theorem unicodeWidthNat_lt32 (m : Nat) (hm : m < 2 ^ 32) :
    unicodeWidthNat m < 2 ^ 32 := by
  unfold unicodeWidthNat
  split
  · decide
  · exact hm

theorem unicodeWidth_program_wf : unicodeWidthProgram.wf = true := by decide

theorem unicodeWidth_program_denotation (m : Nat) (hm : m < 2 ^ 32) :
    runRaw unicodeWidthProgram ExternOracle.never 99
        [Val.scalar (.int false 32 m)] =
      (.ok (.scalar (.int false 32 (unicodeWidthNat m))) initialState :
        Zjson.Theory.ZigSubset.RunRes) := by
  let p := unicodeWidthProgram
  let f := unicodeWidthFunc
  let arg : Val := .scalar (.int false 32 m)
  let result : Val := .scalar (.int false 32 (unicodeWidthNat m))
  let stEntry : State :=
    { initialState with env := Env.ofParams f.params [arg], defers := [] }
  have hfunc : p.func? 0 = some f := by
    simp [p, unicodeWidthProgram, f, unicodeWidthFunc, Program.func?]
  have hlen : ([arg] : List Val).length = f.params.length := rfl
  have hty : result.hasTy f.ret = true := by
    simp [result, f, unicodeWidthFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hlook : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, f, unicodeWidthFunc, Env.ofParams, Env.lookup, arg]
  have hlocal : runTask p ExternOracle.never 94
      (.expr stEntry (.local s100 0 Ty.u32)) =
      .ev (.ok arg stEntry) :=
    runTask_expr_local p ExternOracle.never 93 stEntry s100 0 Ty.u32
      ⟨0, arg, .const⟩ hlook
  have hlitMax : runTask p ExternOracle.never 94
      (.expr stEntry (.intLit s100 Ty.u32 0x10FFFF)) =
      .ev (.ok (.scalar (.int false 32 0x10FFFF)) stEntry) := by
    apply runTask_expr_intLit p ExternOracle.never 93 stEntry s100 Ty.u32 0x10FFFF
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  have hcond : runTask p ExternOracle.never 95
      (.expr stEntry
        (.binop s100 .bool .gt (.local s100 0 Ty.u32)
          (.intLit s100 Ty.u32 0x10FFFF))) =
      .ev (.ok (.scalar (.bool (decide (0x10FFFF < m)))) stEntry) :=
    runTask_expr_binop p ExternOracle.never 94 stEntry s100 .bool .gt
      (.local s100 0 Ty.u32) (.intLit s100 Ty.u32 0x10FFFF)
      arg (.scalar (.int false 32 0x10FFFF))
      (.scalar (.bool (decide (0x10FFFF < m))))
      hlocal hlitMax (evalBin_gt_u32 m 0x10FFFF)
  have hthen : runTask p ExternOracle.never 95
      (.expr stEntry (.intLit s100 Ty.u32 0x10FFFF)) =
      .ev (.ok (.scalar (.int false 32 0x10FFFF)) stEntry) := by
    apply runTask_expr_intLit p ExternOracle.never 94 stEntry s100 Ty.u32 0x10FFFF
    simp [Val.ofIntAt?, SVal.ofIntAt?]
  have helse : runTask p ExternOracle.never 95
      (.expr stEntry (.local s100 0 Ty.u32)) =
      .ev (.ok arg stEntry) := by
    apply runTask_expr_local p ExternOracle.never 94 stEntry s100 0 Ty.u32
      ⟨0, arg, .const⟩ hlook
  have hres : runTask p ExternOracle.never 96
      (.expr stEntry
        (.ifE s100 Ty.u32
          (.binop s100 .bool .gt (.local s100 0 Ty.u32)
            (.intLit s100 Ty.u32 0x10FFFF))
          (.intLit s100 Ty.u32 0x10FFFF)
          (.local s100 0 Ty.u32))) =
      .ev (.ok result stEntry) := by
    by_cases hgt : 0x10FFFF < m
    · have hc : runTask p ExternOracle.never 95
          (.expr stEntry
            (.binop s100 .bool .gt (.local s100 0 Ty.u32)
              (.intLit s100 Ty.u32 0x10FFFF))) =
          .ev (.ok (.scalar (.bool true)) stEntry) := by
        simpa [hgt] using hcond
      have h := runTask_expr_ifE_true p ExternOracle.never 95 stEntry s100
        Ty.u32
        (.binop s100 .bool .gt (.local s100 0 Ty.u32)
          (.intLit s100 Ty.u32 0x10FFFF))
        (.intLit s100 Ty.u32 0x10FFFF)
        (.local s100 0 Ty.u32)
        stEntry stEntry (.scalar (.int false 32 0x10FFFF)) hc hthen
      simpa [result, unicodeWidthNat, hgt] using h
    · have hc : runTask p ExternOracle.never 95
          (.expr stEntry
            (.binop s100 .bool .gt (.local s100 0 Ty.u32)
              (.intLit s100 Ty.u32 0x10FFFF))) =
          .ev (.ok (.scalar (.bool false)) stEntry) := by
        simpa [hgt] using hcond
      have h := runTask_expr_ifE_false p ExternOracle.never 95 stEntry s100
        Ty.u32
        (.binop s100 .bool .gt (.local s100 0 Ty.u32)
          (.intLit s100 Ty.u32 0x10FFFF))
        (.intLit s100 Ty.u32 0x10FFFF)
        (.local s100 0 Ty.u32)
        stEntry stEntry (.scalar (.int false 32 m)) hc helse
      simpa [result, unicodeWidthNat, hgt, arg] using h
  have hret : runTask p ExternOracle.never 97
      (.stmt stEntry
        (.ret s100
          (.ifE s100 Ty.u32
            (.binop s100 .bool .gt (.local s100 0 Ty.u32)
              (.intLit s100 Ty.u32 0x10FFFF))
            (.intLit s100 Ty.u32 0x10FFFF)
            (.local s100 0 Ty.u32)))) =
      .ex (.returned result stEntry) :=
    runTask_stmt_ret p ExternOracle.never 96 stEntry s100 _ result stEntry hres
  have hbody : runTask p ExternOracle.never 98
      (.stmt stEntry (Stmt.block f.span f.body)) =
      .ex (.returned result stEntry) := by
    have hb : runTask p ExternOracle.never 97
        (.stmt { stEntry with defers := [] } f.body) =
        .ex (.returned result stEntry) := by
      simpa [f, unicodeWidthFunc, stEntry] using hret
    exact runTask_stmt_block_returned p ExternOracle.never 96 stEntry f.span f.body
      result stEntry hb rfl
  have hcall := runTask_call_returned p ExternOracle.never 98 0 [arg]
    initialState f result stEntry hfunc hlen
    (by simpa [stEntry] using hbody) hty
  have hcall' : runTask p ExternOracle.never 99 (.call 0 [arg] initialState) =
      .run (.ok result initialState) := by
    simpa [initialState, stEntry] using hcall
  have hres : call p ExternOracle.never 99 p.entry [arg] initialState =
      .ok result initialState := by
    change (runTask p ExternOracle.never 99
      (.call p.entry [arg] initialState)).asRun = .ok result initialState
    rw [show p.entry = 0 from rfl, hcall']
    rfl
  simpa [runRaw, p, unicodeWidthProgram] using hres

theorem witness_unicodeWidth_clamp :
    runRaw unicodeWidthProgram ExternOracle.never 99
      [Val.scalar (.int false 32 0x110000)] =
    .ok (.scalar (.int false 32 0x10FFFF)) initialState := by
  simpa [unicodeWidthNat] using
    (unicodeWidth_program_denotation 0x110000 (by decide))

theorem witness_unicodeWidth_ascii :
    runRaw unicodeWidthProgram ExternOracle.never 99
      [Val.scalar (.int false 32 0x41)] =
    .ok (.scalar (.int false 32 0x41)) initialState := by
  simpa [unicodeWidthNat] using
    (unicodeWidth_program_denotation 0x41 (by decide))

/-! ## `utf8SeqCp` -/

/-- The four-byte source heap for `utf8SeqCp`. -/
def utf8CpAlloc (b0 b1 b2 b3 : UInt8) : Alloc :=
  { extent := 4
    bytes := fun j =>
      if j = 0 then b0 else if j = 1 then b1 else
        if j = 2 then b2 else if j = 3 then b3 else 0
    init := fun j => decide (j < 4) }

def utf8CpPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def utf8CpHeap (b0 b1 b2 b3 : UInt8) : Heap :=
  Heap.empty.setAlloc 0 (utf8CpAlloc b0 b1 b2 b3)

def utf8CpArg (b0 b1 b2 b3 : UInt8) : Val :=
  .manyPtr utf8CpPtr Ty.u8

def utf8CpStartState (b0 b1 b2 b3 : UInt8) : State :=
  { initialState with heap := utf8CpHeap b0 b1 b2 b3 }

/-- A 32-bit left shift as the Z0 semantics computes it. -/
def shl32 (a k : Nat) : Nat := (a * 2 ^ k) % 2 ^ 32

/-- The source model of `utf8SeqCp`: the lead-byte dispatch and the masked
shifts/ORs over the first four validated bytes. -/
def utf8SeqCpNat (b0 b1 b2 b3 : UInt8) : Nat :=
  let n0 := b0.toNat
  let n1 := b1.toNat
  let n2 := b2.toNat
  let n3 := b3.toNat
  if n0 < 0x80 then n0
  else if n0 < 0xE0 then
    shl32 (n0 &&& 0x1F) 6 ||| (n1 &&& 0x3F)
  else if n0 < 0xF0 then
    (shl32 (n0 &&& 0x0F) 12 ||| shl32 (n1 &&& 0x3F) 6) ||| (n2 &&& 0x3F)
  else
    ((shl32 (n0 &&& 0x07) 18 ||| shl32 (n1 &&& 0x3F) 12) |||
      shl32 (n2 &&& 0x3F) 6) ||| (n3 &&& 0x3F)

private theorem utf8CpHeap_lookup0 (b0 b1 b2 b3 : UInt8) :
    (utf8CpHeap b0 b1 b2 b3).lookup 0 = some (utf8CpAlloc b0 b1 b2 b3) := by
  simp [utf8CpHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem utf8CpPtr_readByte (b0 b1 b2 b3 : UInt8) (i : Nat) (hi : i < 4) :
    PtrOps.readVal? utf8CpPtr Ty.u8 (utf8CpHeap b0 b1 b2 b3) i =
      .ok (.scalar (.int false 8
        (if i = 0 then b0 else if i = 1 then b1 else
          if i = 2 then b2 else b3).toNat)) := by
  have hlook := utf8CpHeap_lookup0 b0 b1 b2 b3
  have hptrBytes : utf8CpPtr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hun : Ptr.uninit? (utf8CpAlloc b0 b1 b2 b3) i 1 = none := by
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, utf8CpAlloc, hi]
  have hle : i + 1 ≤ (utf8CpAlloc b0 b1 b2 b3).extent := by
    simp [utf8CpAlloc]
    omega
  have hfault : Ptr.readFault? utf8CpPtr (utf8CpHeap b0 b1 b2 b3) i = none := by
    unfold Ptr.readFault?
    simp only [utf8CpPtr, hlook, Core.Ty.bytes_u8, Nat.zero_add, Nat.mul_one]
    have hd : decide (i + 1 ≤ (utf8CpAlloc b0 b1 b2 b3).extent) = true :=
      decide_eq_true hle
    rw [if_pos hd]
    exact hun
  have hbyte : (utf8CpAlloc b0 b1 b2 b3).bytes i =
      (if i = 0 then b0 else if i = 1 then b1 else
        if i = 2 then b2 else b3) := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [utf8CpAlloc]
  have hbytes : Ptr.bytesNat (utf8CpAlloc b0 b1 b2 b3) (0 + i * 1) 1 =
      (if i = 0 then b0 else if i = 1 then b1 else
        if i = 2 then b2 else b3).toNat := by
    have hidx : 0 + i * 1 = i := by omega
    rw [hidx]
    simp [Ptr.bytesNat, hbyte]
  have hbytes' : Ptr.bytesNat (utf8CpAlloc b0 b1 b2 b3) i 1 =
      (if i = 0 then b0 else if i = 1 then b1 else
        if i = 2 then b2 else b3).toNat := by
    simpa using hbytes
  have hread : Ptr.read? utf8CpPtr (utf8CpHeap b0 b1 b2 b3) i =
      .ok (if i = 0 then b0 else if i = 1 then b1 else
        if i = 2 then b2 else b3).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, utf8CpPtr, hbytes']
  have hval : Val.ofIntAt? Ty.u8
      (if i = 0 then b0 else if i = 1 then b1 else
        if i = 2 then b2 else b3).toNat =
      some (.scalar (.int false 8
        (if i = 0 then b0 else if i = 1 then b1 else
          if i = 2 then b2 else b3).toNat)) := by
    have hlt := (if i = 0 then b0 else if i = 1 then b1 else
      if i = 2 then b2 else b3).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem evalIndex_utf8Cp (b0 b1 b2 b3 : UInt8) (i : Nat) (hi : i < 4) :
    evalIndex (utf8CpHeap b0 b1 b2 b3) (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8
        (if i = 0 then b0 else if i = 1 then b1 else
          if i = 2 then b2 else b3).toNat)) := by
  have hrv := utf8CpPtr_readByte b0 b1 b2 b3 i hi
  simp [evalIndex, Val.asNat?, hrv, liftAccessExcept]

private theorem runCpCond (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (b m : Nat)
    (hl : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 8 b), .const⟩)
    (hm : m < 256) :
    runTask p o (K + 2) (.expr st
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 m))) =
      .ev (.ok (.scalar (.bool (decide (b < m)))) st) := by
  have hlE : runTask p o (K + 1) (.expr st (.local s100 1 Ty.u8)) =
      .ev (.ok (.scalar (.int false 8 b)) st) :=
    runTask_expr_local p o K st s100 1 Ty.u8
      ⟨1, .scalar (.int false 8 b), .const⟩ hl
  have hrE : runTask p o (K + 1)
      (.expr st (.intLit s100 Ty.u8 m)) =
      .ev (.ok (.scalar (.int false 8 m)) st) :=
    runTask_expr_intLit p o K st s100 Ty.u8 m
      (.scalar (.int false 8 m)) (by
        simp [Val.ofIntAt?, SVal.ofIntAt?, hm])
  exact runTask_expr_binop p o (K + 1) st s100 .bool .lt
    (.local s100 1 Ty.u8) (.intLit s100 Ty.u8 m)
    (.scalar (.int false 8 b)) (.scalar (.int false 8 m))
    (.scalar (.bool (decide (b < m)))) hlE hrE (evalBin_lt_u8 b m)

private theorem runCpPtrIndex (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (i byte : Nat)
    (hi : i < 2 ^ 64)
    (hlookP : Env.lookup st.env 0 =
      some ⟨0, .manyPtr utf8CpPtr Ty.u8, .const⟩)
    (hidx : evalIndex st.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 i)) = .ok (.scalar (.int false 8 byte))) :
    runTask p o (K + 2) (.expr st
      (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
        (.intLit s100 Ty.usize i))) =
      .ev (.ok (.scalar (.int false 8 byte)) st) := by
  have hbase : runTask p o (K + 1)
      (.expr st (.local s100 0 (.manyPtr true Ty.u8))) =
      .ev (.ok (.manyPtr utf8CpPtr Ty.u8) st) :=
    runTask_expr_local p o K st s100 0 (.manyPtr true Ty.u8)
      ⟨0, .manyPtr utf8CpPtr Ty.u8, .const⟩ hlookP
  have hidxE : runTask p o (K + 1)
      (.expr st (.intLit s100 Ty.usize i)) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runTask_expr_intLit p o K st s100 Ty.usize i
      (.scalar (.int false 64 i)) (by
        simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi])
  exact runTask_expr_index_same p o (K + 1) st s100 Ty.u8
    (.local s100 0 (.manyPtr true Ty.u8))
    (.intLit s100 Ty.usize i)
    (.manyPtr utf8CpPtr Ty.u8) (.scalar (.int false 64 i))
    (.scalar (.int false 8 byte)) hbase hidxE hidx

private theorem runCpMaskLocal (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (b m : Nat)
    (hl : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 8 b), .const⟩)
    (hm : m < 256) :
    runTask p o (K + 2) (.expr st
      (.binop s100 Ty.u8 .bitAnd (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 m))) =
      .ev (.ok (.scalar (.int false 8 (b &&& m))) st) := by
  have hlE : runTask p o (K + 1) (.expr st (.local s100 1 Ty.u8)) =
      .ev (.ok (.scalar (.int false 8 b)) st) :=
    runTask_expr_local p o K st s100 1 Ty.u8
      ⟨1, .scalar (.int false 8 b), .const⟩ hl
  have hrE : runTask p o (K + 1) (.expr st (.intLit s100 Ty.u8 m)) =
      .ev (.ok (.scalar (.int false 8 m)) st) :=
    runTask_expr_intLit p o K st s100 Ty.u8 m
      (.scalar (.int false 8 m)) (by
        simp [Val.ofIntAt?, SVal.ofIntAt?, hm])
  exact runTask_expr_binop p o (K + 1) st s100 Ty.u8 .bitAnd
    (.local s100 1 Ty.u8) (.intLit s100 Ty.u8 m)
    (.scalar (.int false 8 b)) (.scalar (.int false 8 m))
    (.scalar (.int false 8 (b &&& m))) hlE hrE (evalBin_bitAnd_u8 b m)

private theorem runCpMaskPtr (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (i byte m : Nat)
    (hi : i < 2 ^ 64)
    (hlookP : Env.lookup st.env 0 =
      some ⟨0, .manyPtr utf8CpPtr Ty.u8, .const⟩)
    (hidx : evalIndex st.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 i)) = .ok (.scalar (.int false 8 byte)))
    (hm : m < 256) :
    runTask p o (K + 3) (.expr st
      (.binop s100 Ty.u8 .bitAnd
        (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
          (.intLit s100 Ty.usize i))
        (.intLit s100 Ty.u8 m))) =
      .ev (.ok (.scalar (.int false 8 (byte &&& m))) st) := by
  have hIdxE := runCpPtrIndex p o K st i byte hi hlookP hidx
  have hLitE : runTask p o (K + 2)
      (.expr st (.intLit s100 Ty.u8 m)) =
      .ev (.ok (.scalar (.int false 8 m)) st) :=
    runTask_expr_intLit p o (K + 1) st s100 Ty.u8 m
      (.scalar (.int false 8 m)) (by
        simp [Val.ofIntAt?, SVal.ofIntAt?, hm])
  exact runTask_expr_binop p o (K + 2) st s100 Ty.u8 .bitAnd
    (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
      (.intLit s100 Ty.usize i))
    (.intLit s100 Ty.u8 m)
    (.scalar (.int false 8 byte)) (.scalar (.int false 8 m))
    (.scalar (.int false 8 (byte &&& m))) hIdxE hLitE
    (evalBin_bitAnd_u8 byte m)

private theorem runCpCastU32 (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (e : Expr) (v : Nat) (hv : v < 256)
    (he : runTask p o K (.expr st e) =
      .ev (.ok (.scalar (.int false 8 v)) st)) :
    runTask p o (K + 1) (.expr st
      (.cast s100 .ascribe Ty.u32 e)) =
      .ev (.ok (.scalar (.int false 32 v)) st) :=
  runTask_expr_cast p o K st s100 .ascribe Ty.u32 e
    (.scalar (.int false 8 v)) st (.scalar (.int false 32 v))
    he (evalCast_ascribe_u8_u32 v hv)

private theorem runCpU32CastLocal (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (b : Nat)
    (hl : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 8 b), .const⟩)
    (hb : b < 256) :
    runTask p o (K + 2) (.expr st
      (.cast s100 .ascribe Ty.u32 (.local s100 1 Ty.u8))) =
      .ev (.ok (.scalar (.int false 32 b)) st) := by
  have hlE : runTask p o (K + 1) (.expr st (.local s100 1 Ty.u8)) =
      .ev (.ok (.scalar (.int false 8 b)) st) :=
    runTask_expr_local p o K st s100 1 Ty.u8
      ⟨1, .scalar (.int false 8 b), .const⟩ hl
  exact runCpCastU32 p o (K + 1) st (.local s100 1 Ty.u8) b hb hlE

private theorem runCpU32MaskLocal (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (b m : Nat)
    (hl : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 8 b), .const⟩)
    (hb : b < 256) (hm : m < 256) :
    runTask p o (K + 3) (.expr st
      (.cast s100 .ascribe Ty.u32
        (.binop s100 Ty.u8 .bitAnd (.local s100 1 Ty.u8)
          (.intLit s100 Ty.u8 m)))) =
      .ev (.ok (.scalar (.int false 32 (b &&& m))) st) := by
  have hmask := runCpMaskLocal p o K st b m hl hm
  have hv : (b &&& m) < 256 := by
    have h8 : b < 2 ^ 8 := by simpa using hb
    have hm8 : m < 2 ^ 8 := by simpa using hm
    have h := and_lt_two_pow 8 b m h8 hm8
    simpa using h
  exact runCpCastU32 p o (K + 2) st
    (.binop s100 Ty.u8 .bitAnd (.local s100 1 Ty.u8)
      (.intLit s100 Ty.u8 m)) (b &&& m) hv hmask

private theorem runCpU32MaskPtr (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (i byte m : Nat)
    (hi : i < 2 ^ 64)
    (hlookP : Env.lookup st.env 0 =
      some ⟨0, .manyPtr utf8CpPtr Ty.u8, .const⟩)
    (hidx : evalIndex st.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 i)) = .ok (.scalar (.int false 8 byte)))
    (hbyte : byte < 256) (hm : m < 256) :
    runTask p o (K + 4) (.expr st
      (.cast s100 .ascribe Ty.u32
        (.binop s100 Ty.u8 .bitAnd
          (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
            (.intLit s100 Ty.usize i))
          (.intLit s100 Ty.u8 m)))) =
      .ev (.ok (.scalar (.int false 32 (byte &&& m))) st) := by
  have hmask := runCpMaskPtr p o K st i byte m hi hlookP hidx hm
  have hv : (byte &&& m) < 256 := by
    have h8 : byte < 2 ^ 8 := by simpa using hbyte
    have hm8 : m < 2 ^ 8 := by simpa using hm
    have h := and_lt_two_pow 8 byte m h8 hm8
    simpa using h
  exact runCpCastU32 p o (K + 3) st
    (.binop s100 Ty.u8 .bitAnd
      (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
        (.intLit s100 Ty.usize i))
      (.intLit s100 Ty.u8 m)) (byte &&& m) hv hmask

private theorem runCpU32ShlLocal (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (b m k : Nat)
    (hl : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 8 b), .const⟩)
    (hb : b < 256) (hm : m < 256) (hk : k < 32) :
    runTask p o (K + 4) (.expr st
      (.binop s100 Ty.u32 .shl
        (.cast s100 .ascribe Ty.u32
          (.binop s100 Ty.u8 .bitAnd (.local s100 1 Ty.u8)
            (.intLit s100 Ty.u8 m)))
        (.intLit s100 Ty.u32 k))) =
      .ev (.ok (.scalar (.int false 32 (shl32 (b &&& m) k))) st) := by
  have hcast := runCpU32MaskLocal p o K st b m hl hb hm
  have hlit : runTask p o (K + 3)
      (.expr st (.intLit s100 Ty.u32 k)) =
      .ev (.ok (.scalar (.int false 32 k)) st) :=
    runTask_expr_intLit p o (K + 2) st s100 Ty.u32 k
      (.scalar (.int false 32 k)) (by
        have hk32 : k < 2 ^ 32 := by omega
        simp [Val.ofIntAt?, SVal.ofIntAt?, hk32])
  exact runTask_expr_binop p o (K + 3) st s100 Ty.u32 .shl
    (.cast s100 .ascribe Ty.u32
      (.binop s100 Ty.u8 .bitAnd (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 m)))
    (.intLit s100 Ty.u32 k)
    (.scalar (.int false 32 (b &&& m))) (.scalar (.int false 32 k))
    (.scalar (.int false 32 (shl32 (b &&& m) k)))
    hcast hlit (evalBin_shl_u32 (b &&& m) k hk)

private theorem runCpU32ShlPtr (p : Program) (o : ExternOracle) (K : Nat)
    (st : State) (i byte m k : Nat)
    (hi : i < 2 ^ 64)
    (hlookP : Env.lookup st.env 0 =
      some ⟨0, .manyPtr utf8CpPtr Ty.u8, .const⟩)
    (hidx : evalIndex st.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 i)) = .ok (.scalar (.int false 8 byte)))
    (hbyte : byte < 256) (hm : m < 256) (hk : k < 32) :
    runTask p o (K + 5) (.expr st
      (.binop s100 Ty.u32 .shl
        (.cast s100 .ascribe Ty.u32
          (.binop s100 Ty.u8 .bitAnd
            (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
              (.intLit s100 Ty.usize i))
            (.intLit s100 Ty.u8 m)))
        (.intLit s100 Ty.u32 k))) =
      .ev (.ok (.scalar (.int false 32 (shl32 (byte &&& m) k))) st) := by
  have hcast := runCpU32MaskPtr p o K st i byte m hi hlookP hidx hbyte hm
  have hlit : runTask p o (K + 4)
      (.expr st (.intLit s100 Ty.u32 k)) =
      .ev (.ok (.scalar (.int false 32 k)) st) :=
    runTask_expr_intLit p o (K + 3) st s100 Ty.u32 k
      (.scalar (.int false 32 k)) (by
        have hk32 : k < 2 ^ 32 := by omega
        simp [Val.ofIntAt?, SVal.ofIntAt?, hk32])
  exact runTask_expr_binop p o (K + 4) st s100 Ty.u32 .shl
    (.cast s100 .ascribe Ty.u32
      (.binop s100 Ty.u8 .bitAnd
        (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
          (.intLit s100 Ty.usize i))
        (.intLit s100 Ty.u8 m)))
    (.intLit s100 Ty.u32 k)
    (.scalar (.int false 32 (byte &&& m))) (.scalar (.int false 32 k))
    (.scalar (.int false 32 (shl32 (byte &&& m) k)))
    hcast hlit (evalBin_shl_u32 (byte &&& m) k hk)

theorem utf8SeqCp_program_wf : utf8SeqCpProgram.wf = true := by decide

theorem utf8SeqCp_program_denotation (b0 b1 b2 b3 : UInt8) :
    call utf8SeqCpProgram ExternOracle.never 100 utf8SeqCpProgram.entry
        [utf8CpArg b0 b1 b2 b3] (utf8CpStartState b0 b1 b2 b3) =
      .ok (.scalar (.int false 32 (utf8SeqCpNat b0 b1 b2 b3)))
        (utf8CpStartState b0 b1 b2 b3) := by
  let p := utf8SeqCpProgram
  let o := ExternOracle.never
  let f := utf8SeqCpFunc
  let arg : Val := .manyPtr utf8CpPtr Ty.u8
  let st0 : State := utf8CpStartState b0 b1 b2 b3
  let stEntry : State :=
    { st0 with env := Env.ofParams f.params [arg], defers := [] }
  let cVal : Val := .scalar (.int false 8 b0.toNat)
  let stC : State := { stEntry with env := ⟨1, cVal, .const⟩ :: stEntry.env }
  let maskLocal (m : Nat) : Expr :=
    .binop s100 Ty.u8 .bitAnd (.local s100 1 Ty.u8)
      (.intLit s100 Ty.u8 m)
  let maskPtr (i m : Nat) : Expr :=
    .binop s100 Ty.u8 .bitAnd
      (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
        (.intLit s100 Ty.usize i))
      (.intLit s100 Ty.u8 m)
  let castU32 (e : Expr) : Expr := .cast s100 .ascribe Ty.u32 e
  let shlE (e : Expr) (k : Nat) : Expr :=
    .binop s100 Ty.u32 .shl (castU32 e) (.intLit s100 Ty.u32 k)
  let orE (a b : Expr) : Expr := .binop s100 Ty.u32 .bitOr a b
  let r1E : Expr := castU32 (.local s100 1 Ty.u8)
  let r2E : Expr :=
    orE (shlE (maskLocal 0x1F) 6) (castU32 (maskPtr 1 0x3F))
  let r3E : Expr :=
    orE (orE (shlE (maskLocal 0x0F) 12) (shlE (maskPtr 1 0x3F) 6))
      (castU32 (maskPtr 2 0x3F))
  let r4E : Expr :=
    orE (orE (orE (shlE (maskLocal 0x07) 18) (shlE (maskPtr 1 0x3F) 12))
      (shlE (maskPtr 2 0x3F) 6))
      (castU32 (maskPtr 3 0x3F))
  let ite1CE : Stmt :=
    .ite s100
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 0x80))
      (.ret s100 r1E) (.skip s100)
  let ite2CE : Stmt :=
    .ite s100
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 0xE0))
      (.ret s100 r2E) (.skip s100)
  let ite3CE : Stmt :=
    .ite s100
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 0xF0))
      (.ret s100 r3E) (.skip s100)
  let ret4CE : Stmt := .ret s100 r4E
  let cond1CE : Expr :=
    .binop s100 .bool .lt (.local s100 1 Ty.u8) (.intLit s100 Ty.u8 0x80)
  let cond2CE : Expr :=
    .binop s100 .bool .lt (.local s100 1 Ty.u8) (.intLit s100 Ty.u8 0xE0)
  let cond3CE : Expr :=
    .binop s100 .bool .lt (.local s100 1 Ty.u8) (.intLit s100 Ty.u8 0xF0)
  let ret1CE : Stmt := .ret s100 r1E
  let ret2CE : Stmt := .ret s100 r2E
  let ret3CE : Stmt := .ret s100 r3E
  let skipCE : Stmt := .skip s100
  let seq3CE : Stmt := .seq s100 ite3CE ret4CE
  let seq2CE : Stmt := .seq s100 ite2CE seq3CE
  let initCE : Expr :=
    .index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
      (.intLit s100 Ty.usize 0)
  let bodyCE : Stmt := .seq s100 ite1CE seq2CE
  have hlookP0 : Env.lookup stEntry.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stEntry, st0, f, utf8SeqCpFunc, Env.ofParams, Env.lookup, arg]
  have hlookC : Env.lookup stC.env 1 = some ⟨1, cVal, .const⟩ := by
    simp [stC, Env.lookup]
  have hlookP : Env.lookup stC.env 0 = some ⟨0, arg, .const⟩ := by
    simp [stC, stEntry, st0, f, utf8SeqCpFunc, Env.ofParams, Env.lookup, arg]
  have hheapC : stC.heap = utf8CpHeap b0 b1 b2 b3 := rfl
  have hheapEntry : stEntry.heap = utf8CpHeap b0 b1 b2 b3 := rfl
  have hidxEntry0 : evalIndex stEntry.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 0)) =
      .ok (.scalar (.int false 8 b0.toNat)) := by
    rw [hheapEntry]
    simpa using evalIndex_utf8Cp b0 b1 b2 b3 0 (by decide)
  have hidx1 : evalIndex stC.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 1)) =
      .ok (.scalar (.int false 8 b1.toNat)) := by
    rw [hheapC]
    simpa using evalIndex_utf8Cp b0 b1 b2 b3 1 (by decide)
  have hidx2 : evalIndex stC.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 2)) =
      .ok (.scalar (.int false 8 b2.toNat)) := by
    rw [hheapC]
    simpa using evalIndex_utf8Cp b0 b1 b2 b3 2 (by decide)
  have hidx3 : evalIndex stC.heap (.manyPtr utf8CpPtr Ty.u8)
      (.scalar (.int false 64 3)) =
      .ok (.scalar (.int false 8 b3.toNat)) := by
    rw [hheapC]
    simpa using evalIndex_utf8Cp b0 b1 b2 b3 3 (by decide)
  have hInit : runTask p o 97 (.expr stEntry
      (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
        (.intLit s100 Ty.usize 0))) =
      .ev (.ok cVal stEntry) := by
    have h := runCpPtrIndex p o 95 stEntry 0 b0.toNat (by decide)
      hlookP0 hidxEntry0
    simpa [cVal] using h
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hb2 : b2.toNat < 256 := b2.toNat_lt
  have hb3 : b3.toNat < 256 := b3.toNat_lt
  -- Return expressions at their branch levels.
  have hR1 : runTask p o 94 (.expr stC r1E) =
      .ev (.ok (.scalar (.int false 32 b0.toNat)) stC) :=
    runCpU32CastLocal p o 92 stC b0.toNat hlookC hb0
  have hL2 : runTask p o 92 (.expr stC (shlE (maskLocal 0x1F) 6)) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x1F) 6))) stC) :=
    runCpU32ShlLocal p o 88 stC b0.toNat 0x1F 6 hlookC hb0
      (by decide) (by decide)
  have hR2a : runTask p o 92 (.expr stC
      (castU32 (maskPtr 1 0x3F))) =
      .ev (.ok (.scalar (.int false 32
        (b1.toNat &&& 0x3F))) stC) :=
    runCpU32MaskPtr p o 88 stC 1 b1.toNat 0x3F (by decide)
      hlookP hidx1 hb1 (by decide)
  have hR2 : runTask p o 93 (.expr stC r2E) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))) stC) :=
    runTask_expr_binop p o 92 stC s100 Ty.u32 .bitOr
      (shlE (maskLocal 0x1F) 6) (castU32 (maskPtr 1 0x3F))
      (.scalar (.int false 32 (shl32 (b0.toNat &&& 0x1F) 6)))
      (.scalar (.int false 32 (b1.toNat &&& 0x3F)))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F))))
      hL2 hR2a (evalBin_bitOr_u32 _ _)
  have h31 : runTask p o 90 (.expr stC
      (shlE (maskLocal 0x0F) 12)) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12))) stC) :=
    runCpU32ShlLocal p o 86 stC b0.toNat 0x0F 12 hlookC hb0
      (by decide) (by decide)
  have h32 : runTask p o 90 (.expr stC
      (shlE (maskPtr 1 0x3F) 6)) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b1.toNat &&& 0x3F) 6))) stC) :=
    runCpU32ShlPtr p o 85 stC 1 b1.toNat 0x3F 6 (by decide)
      hlookP hidx1 hb1 (by decide) (by decide)
  have h3L : runTask p o 91 (.expr stC
      (orE (shlE (maskLocal 0x0F) 12) (shlE (maskPtr 1 0x3F) 6))) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12 |||
          shl32 (b1.toNat &&& 0x3F) 6))) stC) :=
    runTask_expr_binop p o 90 stC s100 Ty.u32 .bitOr
      (shlE (maskLocal 0x0F) 12) (shlE (maskPtr 1 0x3F) 6)
      (.scalar (.int false 32 (shl32 (b0.toNat &&& 0x0F) 12)))
      (.scalar (.int false 32 (shl32 (b1.toNat &&& 0x3F) 6)))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12 |||
          shl32 (b1.toNat &&& 0x3F) 6)))
      h31 h32 (evalBin_bitOr_u32 _ _)
  have h3R : runTask p o 91 (.expr stC
      (castU32 (maskPtr 2 0x3F))) =
      .ev (.ok (.scalar (.int false 32
        (b2.toNat &&& 0x3F))) stC) :=
    runCpU32MaskPtr p o 87 stC 2 b2.toNat 0x3F (by decide)
      hlookP hidx2 hb2 (by decide)
  have hR3 : runTask p o 92 (.expr stC r3E) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12 |||
          shl32 (b1.toNat &&& 0x3F) 6 |||
          (b2.toNat &&& 0x3F)))) stC) := by
    have h := runTask_expr_binop p o 91 stC s100 Ty.u32 .bitOr
      (orE (shlE (maskLocal 0x0F) 12) (shlE (maskPtr 1 0x3F) 6))
      (castU32 (maskPtr 2 0x3F))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12 |||
          shl32 (b1.toNat &&& 0x3F) 6)))
      (.scalar (.int false 32 (b2.toNat &&& 0x3F)))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12 |||
          shl32 (b1.toNat &&& 0x3F) 6 |||
          (b2.toNat &&& 0x3F))))
      h3L h3R (evalBin_bitOr_u32 _ _)
    simpa using h
  have h41 : runTask p o 90 (.expr stC
      (shlE (maskLocal 0x07) 18)) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18))) stC) :=
    runCpU32ShlLocal p o 86 stC b0.toNat 0x07 18 hlookC hb0
      (by decide) (by decide)
  have h42 : runTask p o 90 (.expr stC
      (shlE (maskPtr 1 0x3F) 12)) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b1.toNat &&& 0x3F) 12))) stC) :=
    runCpU32ShlPtr p o 85 stC 1 b1.toNat 0x3F 12 (by decide)
      hlookP hidx1 hb1 (by decide) (by decide)
  have h4a : runTask p o 91 (.expr stC
      (orE (shlE (maskLocal 0x07) 18) (shlE (maskPtr 1 0x3F) 12))) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12))) stC) :=
    runTask_expr_binop p o 90 stC s100 Ty.u32 .bitOr
      (shlE (maskLocal 0x07) 18) (shlE (maskPtr 1 0x3F) 12)
      (.scalar (.int false 32 (shl32 (b0.toNat &&& 0x07) 18)))
      (.scalar (.int false 32 (shl32 (b1.toNat &&& 0x3F) 12)))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12)))
      h41 h42 (evalBin_bitOr_u32 _ _)
  have h43 : runTask p o 91 (.expr stC
      (shlE (maskPtr 2 0x3F) 6)) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b2.toNat &&& 0x3F) 6))) stC) :=
    runCpU32ShlPtr p o 86 stC 2 b2.toNat 0x3F 6 (by decide)
      hlookP hidx2 hb2 (by decide) (by decide)
  have h4L : runTask p o 92 (.expr stC
      (orE (orE (shlE (maskLocal 0x07) 18) (shlE (maskPtr 1 0x3F) 12))
        (shlE (maskPtr 2 0x3F) 6))) =
      .ev (.ok (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12 |||
          shl32 (b2.toNat &&& 0x3F) 6))) stC) :=
    runTask_expr_binop p o 91 stC s100 Ty.u32 .bitOr
      (orE (shlE (maskLocal 0x07) 18) (shlE (maskPtr 1 0x3F) 12))
      (shlE (maskPtr 2 0x3F) 6)
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12)))
      (.scalar (.int false 32 (shl32 (b2.toNat &&& 0x3F) 6)))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12 |||
          shl32 (b2.toNat &&& 0x3F) 6)))
      h4a h43 (evalBin_bitOr_u32 _ _)
  have h4R : runTask p o 92 (.expr stC
      (castU32 (maskPtr 3 0x3F))) =
      .ev (.ok (.scalar (.int false 32
        (b3.toNat &&& 0x3F))) stC) :=
    runCpU32MaskPtr p o 88 stC 3 b3.toNat 0x3F (by decide)
      hlookP hidx3 hb3 (by decide)
  have hR4 : runTask p o 93 (.expr stC r4E) =
      .ev (.ok (.scalar (.int false 32
        ((shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12 |||
          shl32 (b2.toNat &&& 0x3F) 6) |||
          (b3.toNat &&& 0x3F)))) stC) := by
    have h := runTask_expr_binop p o 92 stC s100 Ty.u32 .bitOr
      (orE (orE (shlE (maskLocal 0x07) 18) (shlE (maskPtr 1 0x3F) 12))
        (shlE (maskPtr 2 0x3F) 6))
      (castU32 (maskPtr 3 0x3F))
      (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12 |||
          shl32 (b2.toNat &&& 0x3F) 6)))
      (.scalar (.int false 32 (b3.toNat &&& 0x3F)))
      (.scalar (.int false 32
        ((shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12 |||
          shl32 (b2.toNat &&& 0x3F) 6) |||
          (b3.toNat &&& 0x3F))))
      h4L h4R (evalBin_bitOr_u32 _ _)
    simpa using h
  -- Conditions.
  have hCond1 : runTask p o 95 (.expr stC
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 0x80))) =
      .ev (.ok (.scalar (.bool (decide (b0.toNat < 0x80)))) stC) :=
    runCpCond p o 93 stC b0.toNat 0x80 hlookC (by decide)
  have hCond2 : runTask p o 94 (.expr stC
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 0xE0))) =
      .ev (.ok (.scalar (.bool (decide (b0.toNat < 0xE0)))) stC) :=
    runCpCond p o 92 stC b0.toNat 0xE0 hlookC (by decide)
  have hCond3 : runTask p o 93 (.expr stC
      (.binop s100 .bool .lt (.local s100 1 Ty.u8)
        (.intLit s100 Ty.u8 0xF0))) =
      .ev (.ok (.scalar (.bool (decide (b0.toNat < 0xF0)))) stC) :=
    runCpCond p o 91 stC b0.toNat 0xF0 hlookC (by decide)
  have hskip95 : runTask p o 95 (.stmt stC (.skip s100)) =
      .ex (.normal stC) := runTask_stmt_skip p o 94 stC s100
  have hskip94 : runTask p o 94 (.stmt stC (.skip s100)) =
      .ex (.normal stC) := runTask_stmt_skip p o 93 stC s100
  have hskip93 : runTask p o 93 (.stmt stC (.skip s100)) =
      .ex (.normal stC) := runTask_stmt_skip p o 92 stC s100
  -- Branches.
  have hBr1 : runTask p o 95 (.stmt stC
      (.ret s100 r1E)) =
      .ex (.returned (.scalar (.int false 32 b0.toNat)) stC) :=
    runTask_stmt_ret p o 94 stC s100 r1E
      (.scalar (.int false 32 b0.toNat)) stC hR1
  have hBr2 : runTask p o 94 (.stmt stC
      (.ret s100 r2E)) =
      .ex (.returned (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))) stC) :=
    runTask_stmt_ret p o 93 stC s100 r2E _ stC hR2
  have hBr3 : runTask p o 93 (.stmt stC
      (.ret s100 r3E)) =
      .ex (.returned (.scalar (.int false 32
        (shl32 (b0.toNat &&& 0x0F) 12 |||
          shl32 (b1.toNat &&& 0x3F) 6 |||
          (b2.toNat &&& 0x3F)))) stC) :=
    runTask_stmt_ret p o 92 stC s100 r3E _ stC hR3
  have hRet4 : runTask p o 94 (.stmt stC
      (.ret s100 r4E)) =
      .ex (.returned (.scalar (.int false 32
        ((shl32 (b0.toNat &&& 0x07) 18 |||
          shl32 (b1.toNat &&& 0x3F) 12 |||
          shl32 (b2.toNat &&& 0x3F) 6) |||
          (b3.toNat &&& 0x3F)))) stC) :=
    runTask_stmt_ret p o 93 stC s100 r4E _ stC hR4
  have hfunc : p.func? 0 = some f := by
    simp [p, f, utf8SeqCpProgram, utf8SeqCpFunc, Program.func?]
  have hlen : ([arg] : List Val).length = f.params.length := rfl
  have finish : ∀ (v : Val)
      (hdecl : runTask p o 98 (.stmt stEntry
        (.decl s100 .const 1 Ty.u8
          (.index s100 Ty.u8 (.local s100 0 (.manyPtr true Ty.u8))
            (.intLit s100 Ty.usize 0))
          (.seq s100
            (.ite s100
              (.binop s100 .bool .lt (.local s100 1 Ty.u8)
                (.intLit s100 Ty.u8 0x80))
              (.ret s100 r1E) (.skip s100))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .lt (.local s100 1 Ty.u8)
                  (.intLit s100 Ty.u8 0xE0))
                (.ret s100 r2E) (.skip s100))
              (.seq s100
                (.ite s100
                  (.binop s100 .bool .lt (.local s100 1 Ty.u8)
                    (.intLit s100 Ty.u8 0xF0))
                  (.ret s100 r3E) (.skip s100))
                (.ret s100 r4E)))))) =
        .ex (.returned v stC))
      (htyV : v.hasTy f.ret = true),
      call p o 100 p.entry [arg] st0 = .ok v st0 := by
    intro v hdecl htyV
    have hblock := runTask_stmt_block_returned p o 97 stEntry f.span f.body
      v stC (by simpa [stEntry, f, utf8SeqCpFunc] using hdecl) rfl
    have hcall := runTask_call_returned p o 99 0 [arg] st0 f v _
      hfunc hlen hblock htyV
    have hcall' : runTask p o 100 (.call 0 [arg] st0) =
        .run (.ok v st0) := by
      simpa [stC, stEntry, st0, f, utf8SeqCpFunc, utf8CpStartState,
        initialState] using hcall
    have hres : call p o 100 p.entry [arg] st0 = .ok v st0 := by
      change (runTask p o 100 (.call p.entry [arg] st0)).asRun = .ok v st0
      rw [show p.entry = 0 from rfl, hcall']
      rfl
    exact hres
  by_cases h1 : b0.toNat < 0x80
  · -- lead byte is ASCII
    have hc1 : runTask p o 95 (.expr stC cond1CE) =
        .ev (.ok (.scalar (.bool true)) stC) := by
      simpa [cond1CE, h1] using hCond1
    have hite1 := runTask_stmt_ite_true p o 95 stC s100 cond1CE ret1CE skipCE
      (.ex (.returned (.scalar (.int false 32 b0.toNat)) stC)) hc1 hBr1
    have hrest := runTask_stmt_seq_returned p o 96 stC s100
      ite1CE seq2CE (.scalar (.int false 32 b0.toNat)) stC hite1
    have hdecl := runTask_stmt_decl p o 97 stEntry s100 .const 1 Ty.u8
      initCE bodyCE cVal stEntry
      (.ex (.returned (.scalar (.int false 32 b0.toNat)) stC))
      hInit (by simpa [stC, bodyCE] using hrest)
    have htyV : (Val.scalar (.int false 32 b0.toNat)).hasTy f.ret = true := by
      simp [f, utf8SeqCpFunc, Val.hasTy, Val.ty?, ty_beq_self]
    have hres := finish _ hdecl htyV
    simpa [p, o, f, arg, st0, utf8CpArg, utf8CpStartState,
      utf8SeqCpProgram, utf8SeqCpNat, h1] using hres
  · by_cases h2 : b0.toNat < 0xE0
    · -- two-byte lead
      have hc1 : runTask p o 95 (.expr stC cond1CE) =
          .ev (.ok (.scalar (.bool false)) stC) := by
        simpa [cond1CE, h1] using hCond1
      have hite1n := runTask_stmt_ite_false p o 95 stC s100 cond1CE ret1CE
        skipCE (.ex (.normal stC)) hc1 hskip95
      have hc2 : runTask p o 94 (.expr stC cond2CE) =
          .ev (.ok (.scalar (.bool true)) stC) := by
        simpa [cond2CE, h2] using hCond2
      have hite2 := runTask_stmt_ite_true p o 94 stC s100 cond2CE ret2CE
        skipCE (.ex (.returned (.scalar (.int false 32
          (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))) stC))
        hc2 hBr2
      have hseq2 := runTask_stmt_seq_returned p o 95 stC s100
        ite2CE seq3CE (.scalar (.int false 32
          (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))) stC hite2
      have hseq1 := runTask_stmt_seq p o 96 stC s100 ite1CE seq2CE stC
        (.ex (.returned (.scalar (.int false 32
          (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))) stC))
        hite1n hseq2
      have hdecl := runTask_stmt_decl p o 97 stEntry s100 .const 1 Ty.u8
        initCE bodyCE cVal stEntry
        (.ex (.returned (.scalar (.int false 32
          (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))) stC))
        hInit (by simpa [stC, bodyCE] using hseq1)
      have htyV : (Val.scalar (.int false 32
          (shl32 (b0.toNat &&& 0x1F) 6 ||| (b1.toNat &&& 0x3F)))).hasTy
          f.ret = true := by
        simp [f, utf8SeqCpFunc, Val.hasTy, Val.ty?, ty_beq_self]
      have hres := finish _ hdecl htyV
      simpa [p, o, f, arg, st0, utf8CpArg, utf8CpStartState,
        utf8SeqCpProgram, utf8SeqCpNat, h1, h2] using hres
    · by_cases h3 : b0.toNat < 0xF0
      · -- three-byte lead
        have hc1 : runTask p o 95 (.expr stC cond1CE) =
            .ev (.ok (.scalar (.bool false)) stC) := by
          simpa [cond1CE, h1] using hCond1
        have hite1n := runTask_stmt_ite_false p o 95 stC s100 cond1CE ret1CE
          skipCE (.ex (.normal stC)) hc1 hskip95
        have hc2 : runTask p o 94 (.expr stC cond2CE) =
            .ev (.ok (.scalar (.bool false)) stC) := by
          simpa [cond2CE, h2] using hCond2
        have hite2n := runTask_stmt_ite_false p o 94 stC s100 cond2CE ret2CE
          skipCE (.ex (.normal stC)) hc2 hskip94
        have hc3 : runTask p o 93 (.expr stC cond3CE) =
            .ev (.ok (.scalar (.bool true)) stC) := by
          simpa [cond3CE, h3] using hCond3
        have hite3 := runTask_stmt_ite_true p o 93 stC s100 cond3CE ret3CE
          skipCE (.ex (.returned (.scalar (.int false 32
            (shl32 (b0.toNat &&& 0x0F) 12 |||
              shl32 (b1.toNat &&& 0x3F) 6 |||
              (b2.toNat &&& 0x3F)))) stC)) hc3 hBr3
        have hseq3 := runTask_stmt_seq_returned p o 94 stC s100
          ite3CE ret4CE (.scalar (.int false 32
            (shl32 (b0.toNat &&& 0x0F) 12 |||
              shl32 (b1.toNat &&& 0x3F) 6 |||
              (b2.toNat &&& 0x3F)))) stC hite3
        have hseq2 := runTask_stmt_seq p o 95 stC s100 ite2CE seq3CE stC
          (.ex (.returned (.scalar (.int false 32
            (shl32 (b0.toNat &&& 0x0F) 12 |||
              shl32 (b1.toNat &&& 0x3F) 6 |||
              (b2.toNat &&& 0x3F)))) stC))
          hite2n hseq3
        have hseq1 := runTask_stmt_seq p o 96 stC s100 ite1CE seq2CE stC
          (.ex (.returned (.scalar (.int false 32
            (shl32 (b0.toNat &&& 0x0F) 12 |||
              shl32 (b1.toNat &&& 0x3F) 6 |||
              (b2.toNat &&& 0x3F)))) stC))
          hite1n hseq2
        have hdecl := runTask_stmt_decl p o 97 stEntry s100 .const 1 Ty.u8
          initCE bodyCE cVal stEntry
          (.ex (.returned (.scalar (.int false 32
            (shl32 (b0.toNat &&& 0x0F) 12 |||
              shl32 (b1.toNat &&& 0x3F) 6 |||
              (b2.toNat &&& 0x3F)))) stC))
          hInit (by simpa [stC, bodyCE] using hseq1)
        have htyV : (Val.scalar (.int false 32
            (shl32 (b0.toNat &&& 0x0F) 12 |||
              shl32 (b1.toNat &&& 0x3F) 6 |||
              (b2.toNat &&& 0x3F)))).hasTy f.ret = true := by
          simp [f, utf8SeqCpFunc, Val.hasTy, Val.ty?, ty_beq_self]
        have hres := finish _ hdecl htyV
        simpa [p, o, f, arg, st0, utf8CpArg, utf8CpStartState,
          utf8SeqCpProgram, utf8SeqCpNat, h1, h2, h3] using hres
      · -- four-byte lead
        have hc1 : runTask p o 95 (.expr stC cond1CE) =
            .ev (.ok (.scalar (.bool false)) stC) := by
          simpa [cond1CE, h1] using hCond1
        have hite1n := runTask_stmt_ite_false p o 95 stC s100 cond1CE ret1CE
          skipCE (.ex (.normal stC)) hc1 hskip95
        have hc2 : runTask p o 94 (.expr stC cond2CE) =
            .ev (.ok (.scalar (.bool false)) stC) := by
          simpa [cond2CE, h2] using hCond2
        have hite2n := runTask_stmt_ite_false p o 94 stC s100 cond2CE ret2CE
          skipCE (.ex (.normal stC)) hc2 hskip94
        have hc3 : runTask p o 93 (.expr stC cond3CE) =
            .ev (.ok (.scalar (.bool false)) stC) := by
          simpa [cond3CE, h3] using hCond3
        have hite3n := runTask_stmt_ite_false p o 93 stC s100 cond3CE ret3CE
          skipCE (.ex (.normal stC)) hc3 hskip93
        have hseq3 := runTask_stmt_seq p o 94 stC s100 ite3CE ret4CE stC
          (.ex (.returned (.scalar (.int false 32
            ((shl32 (b0.toNat &&& 0x07) 18 |||
              shl32 (b1.toNat &&& 0x3F) 12 |||
              shl32 (b2.toNat &&& 0x3F) 6) |||
              (b3.toNat &&& 0x3F)))) stC))
          hite3n hRet4
        have hseq2 := runTask_stmt_seq p o 95 stC s100 ite2CE seq3CE stC
          (.ex (.returned (.scalar (.int false 32
            ((shl32 (b0.toNat &&& 0x07) 18 |||
              shl32 (b1.toNat &&& 0x3F) 12 |||
              shl32 (b2.toNat &&& 0x3F) 6) |||
              (b3.toNat &&& 0x3F)))) stC))
          hite2n hseq3
        have hseq1 := runTask_stmt_seq p o 96 stC s100 ite1CE seq2CE stC
          (.ex (.returned (.scalar (.int false 32
            ((shl32 (b0.toNat &&& 0x07) 18 |||
              shl32 (b1.toNat &&& 0x3F) 12 |||
              shl32 (b2.toNat &&& 0x3F) 6) |||
              (b3.toNat &&& 0x3F)))) stC))
          hite1n hseq2
        have hdecl := runTask_stmt_decl p o 97 stEntry s100 .const 1 Ty.u8
          initCE bodyCE cVal stEntry
          (.ex (.returned (.scalar (.int false 32
            ((shl32 (b0.toNat &&& 0x07) 18 |||
              shl32 (b1.toNat &&& 0x3F) 12 |||
              shl32 (b2.toNat &&& 0x3F) 6) |||
              (b3.toNat &&& 0x3F)))) stC))
          hInit (by simpa [stC, bodyCE] using hseq1)
        have htyV : (Val.scalar (.int false 32
            ((shl32 (b0.toNat &&& 0x07) 18 |||
              shl32 (b1.toNat &&& 0x3F) 12 |||
              shl32 (b2.toNat &&& 0x3F) 6) |||
              (b3.toNat &&& 0x3F)))).hasTy f.ret = true := by
          simp [f, utf8SeqCpFunc, Val.hasTy, Val.ty?, ty_beq_self]
        have hres := finish _ hdecl htyV
        simpa [p, o, f, arg, st0, utf8CpArg, utf8CpStartState,
          utf8SeqCpProgram, utf8SeqCpNat, h1, h2, h3] using hres

theorem witness_utf8SeqCp_ascii :
    call utf8SeqCpProgram ExternOracle.never 100 utf8SeqCpProgram.entry
      [utf8CpArg 0x41 0x42 0x43 0x44]
      (utf8CpStartState 0x41 0x42 0x43 0x44) =
    .ok (.scalar (.int false 32 0x41))
      (utf8CpStartState 0x41 0x42 0x43 0x44) := by
  simpa [utf8SeqCpNat] using
    utf8SeqCp_program_denotation 0x41 0x42 0x43 0x44

theorem witness_utf8SeqCp_three :
    call utf8SeqCpProgram ExternOracle.never 100 utf8SeqCpProgram.entry
      [utf8CpArg 0xE2 0x82 0xAC 0x00]
      (utf8CpStartState 0xE2 0x82 0xAC 0x00) =
    .ok (.scalar (.int false 32 0x20AC))
      (utf8CpStartState 0xE2 0x82 0xAC 0x00) := by
  simpa [utf8SeqCpNat, shl32] using
    utf8SeqCp_program_denotation 0xE2 0x82 0xAC 0x00

end Zjson.Theory.ZigSubset.SourceClosure
