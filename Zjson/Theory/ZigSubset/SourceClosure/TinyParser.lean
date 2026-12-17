/-
Source denotation of the `tiny_ext` parser leaves: `isRunEnd` uses the
pinned `token_end` table, and `Tiny.skipWs` advances `self.i` over leading
whitespace and writes the result back through the `Tiny` pointer. The
`token_end` initializer itself remains the existing walled comptime-table
model (`tokenEndTable`); the pinned `tiny_ext:43-47` text is identical to the
fused `token_end` slice.
-/
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
namespace Zjson.Theory.ZigSubset.SourceClosure
open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model
private abbrev s := scSpan

theorem tinyIsRunEnd_program_denotation (b : UInt8) :
    ∃ v st, runRaw isRunEndProgram ExternOracle.never 63
        [Val.scalar (.int false 8 b.toNat)] = .ok v st ∧
      v = .scalar (.bool (Zjson.ParserProof.ModelFused.isRunEnd b)) :=
  isRunEnd_program_denotation b

private def tDocTy : Ty := .manyPtr true Ty.u8
private def tSelfTy : Ty := tinyPtrTy
private def tSelfVal : Val := .singlePtr tinyPtrDesc tinyTy
private def tVal (x : Nat) : Val := .scalar (.int false 64 x)
private def tEntryEnv : Env := [⟨0, tSelfVal, .const⟩]
private def tDEnv : Env :=
  [⟨1, docVal, .const⟩, ⟨0, tSelfVal, .const⟩]
private def tNEnv (n : Nat) : Env :=
  [⟨2, tVal n, .const⟩, ⟨1, docVal, .const⟩,
    ⟨0, tSelfVal, .const⟩]
private def tEnv (n i : Nat) : Env :=
  [⟨3, tVal i, .var⟩, ⟨2, tVal n, .const⟩,
    ⟨1, docVal, .const⟩, ⟨0, tSelfVal, .const⟩]
private def tEntryState (pbytes : Nat -> UInt8) (n i0 : Nat) : State :=
  { initialState with heap := tinyDocHeap pbytes n i0, env := tEntryEnv }
private def tDState (pbytes : Nat -> UInt8) (n i0 : Nat) : State :=
  { initialState with heap := tinyDocHeap pbytes n i0, env := tDEnv }
private def tNState (pbytes : Nat -> UInt8) (n i0 : Nat) : State :=
  { initialState with heap := tinyDocHeap pbytes n i0, env := tNEnv n }
private def tState (pbytes : Nat -> UInt8) (n i0 i : Nat) : State :=
  { initialState with heap := tinyDocHeap pbytes n i0, env := tEnv n i }
private def tFinalBody (pbytes : Nat -> UInt8) (n i0 : Nat) : State :=
  { tState pbytes n i0 (skipWsModel pbytes n i0) with heap := parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8 }

private theorem tEntryEnv_lookup0 :
    Env.lookup tEntryEnv 0 = some ⟨0, tSelfVal, .const⟩ := by
  simp [tEntryEnv, Env.lookup]
private theorem tDEnv_lookup0 :
    Env.lookup tDEnv 0 = some ⟨0, tSelfVal, .const⟩ := by
  simp [tDEnv, Env.lookup]
private theorem tNEnv_lookup0 (n : Nat) :
    Env.lookup (tNEnv n) 0 = some ⟨0, tSelfVal, .const⟩ := by
  simp [tNEnv, Env.lookup]
private theorem tEnv_lookup0 (n i : Nat) :
    Env.lookup (tEnv n i) 0 = some ⟨0, tSelfVal, .const⟩ := by
  simp [tEnv, Env.lookup]
private theorem tEnv_lookup1 (n i : Nat) :
    Env.lookup (tEnv n i) 1 = some ⟨1, docVal, .const⟩ := by
  simp [tEnv, Env.lookup]
private theorem tEnv_lookup2 (n i : Nat) :
    Env.lookup (tEnv n i) 2 = some ⟨2, tVal n, .const⟩ := by
  simp [tEnv, Env.lookup]
private theorem tEnv_lookup3 (n i : Nat) :
    Env.lookup (tEnv n i) 3 = some ⟨3, tVal i, .var⟩ := by
  simp [tEnv, Env.lookup]
private theorem tEnv_assign3 (n i j : Nat) :
    Env.assign? (tEnv n i) 3 (tVal j) = .ok (tEnv n j) := by
  simp [tEnv, Env.assign?]

private def tSelfE : Expr := .local s 0 tSelfTy
private def tDocE : Expr := .field s tDocTy tSelfE "doc"
private def tNE : Expr := .field s Ty.u64 tSelfE "n"
private def tIE : Expr := .field s Ty.u64 tSelfE "i"
private def tDLoc : Expr := .local s 1 tDocTy
private def tNLoc : Expr := .local s 2 Ty.u64
private def tILoc : Expr := .local s 3 Ty.u64
private def tDAt : Expr :=
  .index s Ty.u8 tDLoc (.cast s .intCast Ty.usize tILoc)
private def tCallIsWs : Expr := .call s 0 Ty.bool [tDAt]
private def tNotIsWs : Expr := .unop s Ty.bool .not tCallIsWs
private def tCond : Expr := .binop s Ty.bool .lt tILoc tNLoc
private def tAssignS : Stmt :=
  .seq s (.assign s 3 (.binop s Ty.u64 .add tILoc
    (.intLit s Ty.u64 1))) (.skip s)
private def tWhileBody : Stmt :=
  .seq s (.ite s tNotIsWs (.brk s) (.skip s)) tAssignS
private def tStoreSeq : Stmt :=
  .seq s (.storeField s tSelfE "i" tILoc) (.skip s)
private def tWhileRet : Stmt :=
  .seq s (.while s tCond none tWhileBody) tStoreSeq
private def tDeclI : Stmt := .decl s .var 3 Ty.u64 tIE tWhileRet
private def tDeclN : Stmt := .decl s .const 2 Ty.u64 tNE tDeclI
private def tDeclD : Stmt := .decl s .const 1 tDocTy tDocE tDeclN
private theorem tinySkipWsFunc_body_eq : tinySkipWsFunc.body = tDeclD := rfl

private theorem tModelAux_le (d : Nat -> UInt8) (n : Nat) :
    ∀ (f i : Nat), i ≤ n -> skipWsModelAux d n f i ≤ n
  | 0, i, hi => by simp [skipWsModelAux]; exact hi
  | f + 1, i, hi => by
      by_cases h : i < n ∧ Zjson.ParserProof.Core.isWsSpace (d i).toNat
      · have hlt : i < n := h.1
        have hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = true := h.2
        simp [skipWsModelAux, hlt, hw]
        exact tModelAux_le d n f (i + 1) (by omega)
      · have hnot := h
        simp [skipWsModelAux, hnot]
        exact hi
private theorem tModel_le (d : Nat -> UInt8) (n i : Nat) (hi : i ≤ n) :
    skipWsModel d n i ≤ n :=
  tModelAux_le d n _ i hi
private theorem tModel_step (d : Nat -> UInt8) (n i : Nat)
    (hlt : i < n) (hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = true) :
    skipWsModelAux d n (n - i + 1) i =
      skipWsModelAux d n (n - (i + 1) + 1) (i + 1) := by
  have h1 : skipWsModelAux d n (n - i + 1) i =
      skipWsModelAux d n (n - i) (i + 1) := by
    rw [show n - i + 1 = (n - i) + 1 by omega]
    simp [skipWsModelAux, hlt, hw]
  rw [h1, show n - i = n - (i + 1) + 1 by omega]
private theorem tModel_stop (d : Nat -> UInt8) (n i : Nat)
    (hlt : i < n) (hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = false) :
    skipWsModelAux d n (n - i + 1) i = i := by
  rw [show n - i + 1 = (n - i) + 1 by omega]
  simp [skipWsModelAux, hw]
private theorem tEvalUn_not_bool (b : Bool) :
    evalUn .not (.scalar (.bool b)) = .ok (.scalar (.bool (!b))) := by
  cases b <;> rfl

private theorem runTinyCond (p : Program) (o : ExternOracle)
    (pbytes : Nat -> UInt8) (n i0 i : Nat) (fuel : Nat)
    (hfuel : 20 ≤ fuel) :
    runTask p o fuel (.expr (tState pbytes n i0 i) tCond) =
      .ev (.ok (.scalar (.bool (decide (i < n))))
        (tState pbytes n i0 i)) := by
  let st := tState pbytes n i0 i
  have hI : runTask p o (fuel - 1) (.expr st tILoc) =
      .ev (.ok (tVal i) st) := by
    have h := sc_expr_local p o (fuel - 1) (by omega) st 3 Ty.u64
      ⟨3, tVal i, .var⟩ (by simpa [st, tState] using tEnv_lookup3 n i)
    simpa [tILoc, s] using h
  have hN : runTask p o (fuel - 1) (.expr st tNLoc) =
      .ev (.ok (tVal n) st) := by
    have h := sc_expr_local p o (fuel - 1) (by omega) st 2 Ty.u64
      ⟨2, tVal n, .const⟩ (by simpa [st, tState] using tEnv_lookup2 n i)
    simpa [tNLoc, s] using h
  have h := sc_expr_binop p o fuel (by omega) st Ty.bool .lt tILoc tNLoc
    (tVal i) (tVal n) (.scalar (.bool (decide (i < n))))
    hI hN (sc_evalBin_lt_int 64 i n)
  simpa [tCond, tILoc, tNLoc, s, tVal] using h

private theorem runTinyDAt (p : Program) (o : ExternOracle)
    (pbytes : Nat -> UInt8) (n i0 i : Nat)
    (hi64 : i < 2 ^ 64) (hlt : i < n) (G : Nat) (hG : 10 ≤ G) :
    runTask p o G (.expr (tState pbytes n i0 i) tDAt) =
      .ev (.ok (.scalar (.int false 8 (pbytes i).toNat))
        (tState pbytes n i0 i)) := by
  let st := tState pbytes n i0 i
  have hD : runTask p o (G - 1) (.expr st tDLoc) =
      .ev (.ok docVal st) := by
    have h := sc_expr_local p o (G - 1) (by omega) st 1 tDocTy
      ⟨1, docVal, .const⟩ (by simpa [st, tState] using tEnv_lookup1 n i)
    simpa [tDLoc, s] using h
  have hJ : runTask p o (G - 2) (.expr st tILoc) =
      .ev (.ok (tVal i) st) := by
    have h := sc_expr_local p o (G - 2) (by omega) st 3 Ty.u64
      ⟨3, tVal i, .var⟩ (by simpa [st, tState] using tEnv_lookup3 n i)
    simpa [tILoc, s] using h
  have hCast : runTask p o (G - 1)
      (.expr st (.cast s .intCast Ty.usize tILoc)) =
      .ev (.ok (.scalar (.int false 64 i)) st) := by
    have hJ' : runTask p o ((G - 1) - 1) (.expr st tILoc) =
        .ev (.ok (tVal i) st) := by
      simpa [show (G - 1) - 1 = G - 2 by omega] using hJ
    have h := sc_expr_cast p o (G - 1) (by omega) st .intCast Ty.usize
      tILoc (tVal i) (.scalar (.int false 64 i)) hJ'
      (sc_evalCast_intCast_usize i hi64)
    simpa [s, tVal] using h
  have hIdx : runTask p o G (.expr st tDAt) =
      .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
    have hD' : runTask p o (G - 1) (.expr st tDLoc) =
        .ev (.ok docVal st) := by
      simpa [show G - 1 = G - 1 by omega] using hD
    have hCast' : runTask p o (G - 1)
        (.expr st (.cast s .intCast Ty.usize tILoc)) =
        .ev (.ok (.scalar (.int false 64 i)) st) := hCast
    have hlook1 : st.heap.lookup 1 = some (docAlloc pbytes n) := by
      simpa [st, tState] using tinyDocHeap_lookup1 pbytes n i0
    have hev := evalIndex_docByte st.heap pbytes n i hlt hlook1
    have h := sc_expr_index p o G (by omega) st Ty.u8 tDLoc
      (.cast s .intCast Ty.usize tILoc) docVal
      (.scalar (.int false 64 i))
      (.scalar (.int false 8 (pbytes i).toNat)) hD' hCast' hev
    simpa [tDAt, s] using h
  simpa [st] using hIdx

private theorem runTinyBody_wsTrue (p : Program) (o : ExternOracle)
    (hfunc : p.func? 0 = some isWsFunc)
    (pbytes : Nat -> UInt8) (n i0 i : Nat)
    (hi64 : i < 2 ^ 64) (hlt : i < n) (hsafe : i + 1 < 2 ^ 64)
    (hws : Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat = true)
    (B : Nat) (hB : 50 ≤ B) :
    runTask p o B (.stmt (tState pbytes n i0 i) tWhileBody) =
      .ex (.normal (tState pbytes n i0 (i + 1))) := by
  let st := tState pbytes n i0 i
  let st1 := tState pbytes n i0 (i + 1)
  have hD := runTinyDAt p o pbytes n i0 i hi64 hlt (B - 5) (by omega)
  have hCall : runTask p o (B - 3) (.expr st tCallIsWs) =
      .ev (.ok (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
    have harg : runTask p o ((B - 3) - 2) (.expr st tDAt) =
        .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
      simpa [show (B - 3) - 2 = B - 5 by omega, st] using hD
    have h := isWsCallExpr_run p o (B - 3) (by omega) st tDAt
      (pbytes i).toNat (pbytes i).toNat_lt hfunc harg
    simpa [tCallIsWs, s] using h
  have hNot : runTask p o (B - 2) (.expr st tNotIsWs) =
      .ev (.ok (.scalar (.bool
        (!Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
    have hCall' : runTask p o ((B - 2) - 1) (.expr st tCallIsWs) =
        .ev (.ok (.scalar (.bool
          (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
      simpa [show (B - 2) - 1 = B - 3 by omega] using hCall
    have h := sc_expr_unop p o (B - 2) (by omega) st Ty.bool .not
      tCallIsWs (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat)))
      (.scalar (.bool (!Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat)))
      hCall' (tEvalUn_not_bool _)
    simpa [tNotIsWs, s] using h
  have hCondFalse : runTask p o (B - 2) (.expr st tNotIsWs) =
      .ev (.ok (.scalar (.bool false)) st) := by
    have h := hNot
    rw [hws] at h
    simpa using h
  have hSkip : runTask p o (B - 2) (.stmt st (.skip s)) =
      .ex (.normal st) := sc_stmt_skip p o (B - 2) (by omega) st
  have hIte : runTask p o (B - 1)
      (.stmt st (.ite s tNotIsWs (.brk s) (.skip s))) =
      .ex (.normal st) := by
    have hc : runTask p o ((B - 1) - 1) (.expr st tNotIsWs) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [show (B - 1) - 1 = B - 2 by omega] using hCondFalse
    have hsk : runTask p o ((B - 1) - 1)
        (.stmt st (.skip s)) = .ex (.normal st) := by
      simpa [show (B - 1) - 1 = B - 2 by omega] using hSkip
    exact sc_stmt_ite_false p o (B - 1) (by omega) st tNotIsWs
      (.brk s) (.skip s) (.ex (.normal st)) hc hsk
  have hIncRhs : runTask p o (B - 3)
      (.expr st (.binop s Ty.u64 .add tILoc (.intLit s Ty.u64 1))) =
      .ev (.ok (tVal (i + 1)) st) := by
    have hI : runTask p o (B - 4) (.expr st tILoc) =
        .ev (.ok (tVal i) st) := by
      have h := sc_expr_local p o (B - 4) (by omega) st 3 Ty.u64
        ⟨3, tVal i, .var⟩ (by simpa [st, tState] using tEnv_lookup3 n i)
      simpa [tILoc, s] using h
    have hOne : runTask p o (B - 4)
        (.expr st (.intLit s Ty.u64 1)) =
        .ev (.ok (.scalar (.int false 64 1)) st) := by
      have hof : Val.ofIntAt? Ty.u64 1 =
          some (.scalar (.int false 64 1)) := by
        simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
      exact sc_expr_intLit p o (B - 4) (by omega) st Ty.u64 1 _
        hof
    have hI' : runTask p o ((B - 3) - 1) (.expr st tILoc) =
        .ev (.ok (tVal i) st) := by
      simpa [show (B - 3) - 1 = B - 4 by omega] using hI
    have hOne' : runTask p o ((B - 3) - 1)
        (.expr st (.intLit s Ty.u64 1)) =
        .ev (.ok (.scalar (.int false 64 1)) st) := by
      simpa [show (B - 3) - 1 = B - 4 by omega] using hOne
    have h := sc_expr_binop p o (B - 3) (by omega) st Ty.u64 .add
      tILoc (.intLit s Ty.u64 1) (tVal i)
      (.scalar (.int false 64 1)) (tVal (i + 1)) hI' hOne'
      (sc_evalBin_add_u64 i 1 hsafe)
    simpa [tVal] using h
  have hAssign : runTask p o (B - 2)
      (.stmt st (.assign s 3 (.binop s Ty.u64 .add tILoc
        (.intLit s Ty.u64 1)))) =
      .ex (.normal st1) := by
    have hrhs : runTask p o ((B - 2) - 1)
        (.expr st (.binop s Ty.u64 .add tILoc (.intLit s Ty.u64 1))) =
        .ev (.ok (tVal (i + 1)) st) := by
      simpa [show (B - 2) - 1 = B - 3 by omega] using hIncRhs
    have h := sc_stmt_assign p o (B - 2) (by omega) st 3
      (.binop s Ty.u64 .add tILoc (.intLit s Ty.u64 1)) (tVal (i + 1))
      st (tEnv n (i + 1)) hrhs (tEnv_assign3 n i (i + 1))
    simpa [st1, tState, s, st] using h
  have hSkip2 : runTask p o (B - 2) (.stmt st1 (.skip s)) =
      .ex (.normal st1) := sc_stmt_skip p o (B - 2) (by omega) st1
  have hAssignS : runTask p o (B - 1)
      (.stmt st tAssignS) = .ex (.normal st1) := by
    have ha : runTask p o ((B - 1) - 1)
        (.stmt st (.assign s 3 (.binop s Ty.u64 .add tILoc
          (.intLit s Ty.u64 1)))) = .ex (.normal st1) := by
      simpa [show (B - 1) - 1 = B - 2 by omega] using hAssign
    have hb : runTask p o ((B - 1) - 1) (.stmt st1 (.skip s)) =
        .ex (.normal st1) := by
      simpa [show (B - 1) - 1 = B - 2 by omega] using hSkip2
    have h := sc_stmt_seq p o (B - 1) (by omega) st
      (.assign s 3 (.binop s Ty.u64 .add tILoc (.intLit s Ty.u64 1)))
      (.skip s) st1 (.ex (.normal st1)) ha hb
    simpa [tAssignS, s] using h
  have h := sc_stmt_seq p o B (by omega) st
    (.ite s tNotIsWs (.brk s) (.skip s)) tAssignS st
    (.ex (.normal st1)) hIte hAssignS
  simpa [tWhileBody, s, st1] using h

private theorem runTinyBody_wsFalse (p : Program) (o : ExternOracle)
    (hfunc : p.func? 0 = some isWsFunc)
    (pbytes : Nat -> UInt8) (n i0 i : Nat)
    (hi64 : i < 2 ^ 64) (hlt : i < n)
    (hws : Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat = false)
    (B : Nat) (hB : 50 ≤ B) :
    runTask p o B (.stmt (tState pbytes n i0 i) tWhileBody) =
      .ex (.broke (tState pbytes n i0 i)) := by
  let st := tState pbytes n i0 i
  have hD := runTinyDAt p o pbytes n i0 i hi64 hlt (B - 5) (by omega)
  have hCall : runTask p o (B - 3) (.expr st tCallIsWs) =
      .ev (.ok (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
    have harg : runTask p o ((B - 3) - 2) (.expr st tDAt) =
        .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
      simpa [show (B - 3) - 2 = B - 5 by omega, st] using hD
    have h := isWsCallExpr_run p o (B - 3) (by omega) st tDAt
      (pbytes i).toNat (pbytes i).toNat_lt hfunc harg
    simpa [tCallIsWs, s] using h
  have hNot : runTask p o (B - 2) (.expr st tNotIsWs) =
      .ev (.ok (.scalar (.bool
        (!Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
    have hCall' : runTask p o ((B - 2) - 1) (.expr st tCallIsWs) =
        .ev (.ok (.scalar (.bool
          (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
      simpa [show (B - 2) - 1 = B - 3 by omega] using hCall
    have h := sc_expr_unop p o (B - 2) (by omega) st Ty.bool .not
      tCallIsWs (.scalar (.bool
        (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat)))
      (.scalar (.bool (!Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat)))
      hCall' (tEvalUn_not_bool _)
    simpa [tNotIsWs, s] using h
  have hCondTrue : runTask p o (B - 2) (.expr st tNotIsWs) =
      .ev (.ok (.scalar (.bool true)) st) := by
    have h := hNot
    rw [hws] at h
    simpa using h
  have hBrk : runTask p o (B - 2) (.stmt st (.brk s)) =
      .ex (.broke st) := sc_stmt_break p o (B - 2) (by omega) st
  have hIte : runTask p o (B - 1)
      (.stmt st (.ite s tNotIsWs (.brk s) (.skip s))) =
      .ex (.broke st) := by
    have hc : runTask p o ((B - 1) - 1) (.expr st tNotIsWs) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [show (B - 1) - 1 = B - 2 by omega] using hCondTrue
    have hbk : runTask p o ((B - 1) - 1)
        (.stmt st (.brk s)) = .ex (.broke st) := by
      simpa [show (B - 1) - 1 = B - 2 by omega] using hBrk
    exact sc_stmt_ite_true p o (B - 1) (by omega) st tNotIsWs
      (.brk s) (.skip s) (.ex (.broke st)) hc hbk
  have h := sc_stmt_seq_broke p o B (by omega) st
    (.ite s tNotIsWs (.brk s) (.skip s)) tAssignS st hIte
  simpa [tWhileBody, s] using h

private theorem runTinyLoop (p : Program) (o : ExternOracle)
    (hfunc : p.func? 0 = some isWsFunc)
    (pbytes : Nat -> UInt8) (n i0 : Nat) (hn : n < 2 ^ 64) :
    ∀ (k i : Nat), i + k = n ->
      ∀ fuel, 150 + k ≤ fuel ->
      runTask p o fuel
        (.loop (tState pbytes n i0 i) tCond none tWhileBody) =
      .ex (.normal (tState pbytes n i0
        (skipWsModelAux pbytes n (n - i + 1) i))) := by
  intro k
  induction k with
  | zero =>
      intro i hik fuel hfuel
      have hin : i = n := by omega
      subst i
      have hCondRaw := runTinyCond p o pbytes n i0 n (fuel - 1) (by omega)
      have hCondFalse : runTask p o (fuel - 1)
          (.expr (tState pbytes n i0 n) tCond) =
          .ev (.ok (.scalar (.bool false)) (tState pbytes n i0 n)) := by
        have h := hCondRaw
        rw [show decide (n < n) = false by simp] at h
        simpa using h
      have hloop := sc_loop_false p o fuel (by omega)
        (tState pbytes n i0 n) tCond tWhileBody hCondFalse
      have hmodel : skipWsModelAux pbytes n 1 n = n := by
        simp [skipWsModelAux]
      simpa [show n - n + 1 = 1 by omega, hmodel] using hloop
  | succ k ih =>
      intro i hik fuel hfuel
      have hlt : i < n := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hCondRaw := runTinyCond p o pbytes n i0 i (fuel - 1) (by omega)
      have hCondTrue : runTask p o (fuel - 1)
          (.expr (tState pbytes n i0 i) tCond) =
          .ev (.ok (.scalar (.bool true)) (tState pbytes n i0 i)) := by
        have h := hCondRaw
        rw [decide_eq_true hlt] at h
        simpa using h
      cases hws : Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat with
      | true =>
          have hsafe : i + 1 < 2 ^ 64 := by omega
          have hbody := runTinyBody_wsTrue p o hfunc pbytes n i0 i
            hi64 hlt hsafe hws (fuel - 1) (by omega)
          have hloop := sc_loop_normal p o fuel (by omega)
            (tState pbytes n i0 i) (tState pbytes n i0 (i + 1))
            tCond tWhileBody hCondTrue hbody
          have hik' : i + 1 + k = n := by omega
          have hrec := ih (i + 1) hik' (fuel - 1) (by omega)
          have hmodel := tModel_step pbytes n i hlt hws
          have hloop' := hloop.trans hrec
          simpa [hmodel] using hloop'
      | false =>
          have hbody := runTinyBody_wsFalse p o hfunc pbytes n i0 i
            hi64 hlt hws (fuel - 1) (by omega)
          have hloop := sc_loop_broke p o fuel (by omega)
            (tState pbytes n i0 i) (tState pbytes n i0 i)
            tCond tWhileBody hCondTrue hbody
          have hmodel := tModel_stop pbytes n i hlt hws
          simpa [hmodel] using hloop

private theorem runTinyBody (p : Program) (o : ExternOracle)
    (hlayout : p.layout = tinyLayout)
    (hfunc : p.func? 0 = some isWsFunc)
    (pbytes : Nat -> UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∀ F, n + 200 ≤ F ->
      runTask p o F (.stmt (tEntryState pbytes n i0) tDeclD) =
        .ex (.normal (tFinalBody pbytes n i0)) := by
  intro F hF
  let st0 := tEntryState pbytes n i0
  let st1 := tDState pbytes n i0
  let st2 := tNState pbytes n i0
  let st3 := tState pbytes n i0 i0
  have hDocBase : runTask p o (F - 2)
      (.expr st0 (.local s 0 tSelfTy)) = .ev (.ok tSelfVal st0) := by
    have h := sc_expr_local p o (F - 2) (by omega) st0 0 tSelfTy
      ⟨0, tSelfVal, .const⟩ (by simpa [st0, tEntryState, tEntryEnv] using tEntryEnv_lookup0)
    simpa [s] using h
  have hDocExpr : runTask p o (F - 1) (.expr st0 tDocE) =
      .ev (.ok docVal st0) := by
    have hbase : runTask p o ((F - 1) - 1)
        (.expr st0 (.local scSpan 0 tSelfTy)) =
        .ev (.ok (.singlePtr tinyPtrDesc tinyTy) st0) := by
      simpa [show (F - 1) - 1 = F - 2 by omega, tSelfVal] using hDocBase
    have h := sc_expr_field_ptr p o (F - 1) (by omega) st0 tDocTy 0
      tSelfTy "doc" tinyPtrDesc tinyTy docVal hbase
      (tinyDField_read p hlayout pbytes n i0)
    simpa [tDocE, tSelfE, s] using h
  have hNBase : runTask p o (F - 3)
      (.expr st1 (.local s 0 tSelfTy)) = .ev (.ok tSelfVal st1) := by
    have h := sc_expr_local p o (F - 3) (by omega) st1 0 tSelfTy
      ⟨0, tSelfVal, .const⟩ (by simpa [st1, tDState] using tDEnv_lookup0)
    simpa [s] using h
  have hNExpr : runTask p o (F - 2) (.expr st1 tNE) =
      .ev (.ok (.scalar (.int false 64 n)) st1) := by
    have hbase : runTask p o ((F - 2) - 1)
        (.expr st1 (.local scSpan 0 tSelfTy)) =
        .ev (.ok (.singlePtr tinyPtrDesc tinyTy) st1) := by
      simpa [show (F - 2) - 1 = F - 3 by omega, tSelfVal] using hNBase
    have h := sc_expr_field_ptr p o (F - 2) (by omega) st1 Ty.u64 0
      tSelfTy "n" tinyPtrDesc tinyTy (.scalar (.int false 64 n)) hbase
      (tinyNField_read p hlayout pbytes n i0 hn)
    simpa [tNE, tSelfE, s] using h
  have hIBase : runTask p o (F - 4)
      (.expr st2 (.local s 0 tSelfTy)) = .ev (.ok tSelfVal st2) := by
    have h := sc_expr_local p o (F - 4) (by omega) st2 0 tSelfTy
      ⟨0, tSelfVal, .const⟩ (by simpa [st2, tNState] using tNEnv_lookup0 n)
    simpa [s] using h
  have hIExpr : runTask p o (F - 3) (.expr st2 tIE) =
      .ev (.ok (.scalar (.int false 64 i0)) st2) := by
    have hbase : runTask p o ((F - 3) - 1)
        (.expr st2 (.local scSpan 0 tSelfTy)) =
        .ev (.ok (.singlePtr tinyPtrDesc tinyTy) st2) := by
      simpa [show (F - 3) - 1 = F - 4 by omega, tSelfVal] using hIBase
    have h := sc_expr_field_ptr p o (F - 3) (by omega) st2 Ty.u64 0
      tSelfTy "i" tinyPtrDesc tinyTy (.scalar (.int false 64 i0)) hbase
      (tinyIField_read p hlayout pbytes n i0 hi)
    simpa [tIE, tSelfE, s] using h
  have hLoopNorm : runTask p o (F - 5)
      (.loop st3 tCond none tWhileBody) =
      .ex (.normal (tState pbytes n i0 (skipWsModel pbytes n i0))) := by
    by_cases hlt0 : i0 < n
    · have hk : i0 + (n - i0) = n := by omega
      have hfuel : 150 + (n - i0) ≤ F - 5 := by omega
      have h := runTinyLoop p o hfunc pbytes n i0 hn (n - i0) i0 hk
        (F - 5) hfuel
      simpa [st3, skipWsModel] using h
    · have hge : n ≤ i0 := by omega
      have hCondRaw := runTinyCond p o pbytes n i0 i0 (F - 6) (by omega)
      have hCondFalse : runTask p o (F - 6)
          (.expr st3 tCond) =
          .ev (.ok (.scalar (.bool false)) st3) := by
        have h := hCondRaw
        rw [show decide (i0 < n) = false by simp [hlt0]] at h
        simpa [st3] using h
      have hloop := sc_loop_false p o (F - 5) (by omega) st3
        tCond tWhileBody hCondFalse
      have hmodel : skipWsModel pbytes n i0 = i0 := by
        unfold skipWsModel
        have h1 : n - i0 + 1 = 1 := by omega
        rw [h1]
        simp [skipWsModelAux, show ¬ i0 < n by omega]
      simpa [st3, hmodel] using hloop
  have hWhileS : runTask p o (F - 4) (.stmt st3
      (.while s tCond none tWhileBody)) =
      .ex (.normal (tState pbytes n i0 (skipWsModel pbytes n i0))) := by
    have h := sc_stmt_while p o (F - 4) (by omega) st3
      tCond none tWhileBody
    have h' : runTask p o ((F - 4) - 1)
        (.loop st3 tCond none tWhileBody) =
        .ex (.normal (tState pbytes n i0 (skipWsModel pbytes n i0))) := by
      simpa [show (F - 4) - 1 = F - 5 by omega] using hLoopNorm
    simpa [s] using h.trans h'
  let stLoop := tState pbytes n i0 (skipWsModel pbytes n i0)
  let stFinal := tFinalBody pbytes n i0
  have hModelLt : skipWsModel pbytes n i0 < 2 ^ 64 := by
    by_cases hlt0 : i0 < n
    · have hle := tModel_le pbytes n i0 (by omega)
      omega
    · have hge : n ≤ i0 := by omega
      have hmodel : skipWsModel pbytes n i0 = i0 := by
        unfold skipWsModel
        have h1 : n - i0 + 1 = 1 := by omega
        rw [h1]
        simp [skipWsModelAux, show ¬ i0 < n by omega]
      rw [hmodel]
      exact hi
  have hSelfLook : Env.lookup stLoop.env 0 =
      some ⟨0, tSelfVal, .const⟩ := by
    simpa [stLoop, tState] using tEnv_lookup0 n (skipWsModel pbytes n i0)
  have hILook : Env.lookup stLoop.env 3 =
      some ⟨3, tVal (skipWsModel pbytes n i0), .var⟩ := by
    simpa [stLoop, tState] using tEnv_lookup3 n (skipWsModel pbytes n i0)
  have hStoreBase : runTask p o (F - 6)
      (.expr stLoop (.local s 0 tSelfTy)) = .ev (.ok tSelfVal stLoop) := by
    have h := sc_expr_local p o (F - 6) (by omega) stLoop 0 tSelfTy
      ⟨0, tSelfVal, .const⟩ hSelfLook
    simpa [s] using h
  have hStoreRhs : runTask p o (F - 6) (.expr stLoop tILoc) =
      .ev (.ok (tVal (skipWsModel pbytes n i0)) stLoop) := by
    have h := sc_expr_local p o (F - 6) (by omega) stLoop 3 Ty.u64
      ⟨3, tVal (skipWsModel pbytes n i0), .var⟩ hILook
    simpa [tILoc, s] using h
  have hStoreField : runTask p o (F - 5)
      (.stmt stLoop (.storeField s tSelfE "i" tILoc)) =
      .ex (.normal stFinal) := by
    have hb : runTask p o ((F - 5) - 1)
        (.expr stLoop (.local scSpan 0 tSelfTy)) =
        .ev (.ok (.singlePtr tinyPtrDesc tinyTy) stLoop) := by
      simpa [show (F - 5) - 1 = F - 6 by omega, tSelfVal] using hStoreBase
    have hr : runTask p o ((F - 5) - 1) (.expr stLoop tILoc) =
        .ev (.ok (tVal (skipWsModel pbytes n i0)) stLoop) := by
      simpa [show (F - 5) - 1 = F - 6 by omega] using hStoreRhs
    have h := sc_stmt_storeField_ptr p o (F - 5) (by omega) stLoop 0
      tSelfTy "i" tILoc tinyPtrDesc tinyTy
      (tVal (skipWsModel pbytes n i0)) stLoop stLoop
      ⟨0, tSelfVal, .const⟩
      (parserHeapWrite (tinyDocHeap pbytes n i0) 0 16
        (skipWsModel pbytes n i0) 8)
      hb hr hSelfLook (tinyIField_store p hlayout pbytes n i0
        (skipWsModel pbytes n i0) hModelLt)
    simpa [stFinal, tFinalBody, stLoop, tSelfE, s] using h
  have hSkip : runTask p o (F - 5) (.stmt stLoop (.skip s)) =
      .ex (.normal stLoop) := sc_stmt_skip p o (F - 5) (by omega) stLoop
  have hStoreSeq : runTask p o (F - 4) (.stmt stLoop tStoreSeq) =
      .ex (.normal stFinal) := by
    have hst : runTask p o ((F - 4) - 1)
        (.stmt stLoop (.storeField s tSelfE "i" tILoc)) =
        .ex (.normal stFinal) := by
      simpa [show (F - 4) - 1 = F - 5 by omega] using hStoreField
    have hsk : runTask p o ((F - 4) - 1)
        (.stmt stFinal (.skip s)) = .ex (.normal stFinal) :=
      sc_stmt_skip p o ((F - 4) - 1) (by omega) stFinal
    have hseq := sc_stmt_seq p o (F - 4) (by omega) stLoop
      (.storeField s tSelfE "i" tILoc) (.skip s)
      stFinal (.ex (.normal stFinal)) hst hsk
    simpa [tStoreSeq, s] using hseq
  have hWhileRet : runTask p o (F - 3) (.stmt st3 tWhileRet) =
      .ex (.normal stFinal) := by
    have hw : runTask p o ((F - 3) - 1)
        (.stmt st3 (.while s tCond none tWhileBody)) =
        .ex (.normal stLoop) := by
      simpa [show (F - 3) - 1 = F - 4 by omega, stLoop] using hWhileS
    have hs : runTask p o ((F - 3) - 1) (.stmt stLoop tStoreSeq) =
        .ex (.normal stFinal) := by
      simpa [show (F - 3) - 1 = F - 4 by omega] using hStoreSeq
    have h := sc_stmt_seq p o (F - 3) (by omega) st3
      (.while s tCond none tWhileBody) tStoreSeq stLoop
      (.ex (.normal stFinal)) hw hs
    simpa [tWhileRet, s] using h
  have hDeclI : runTask p o (F - 2) (.stmt st2 tDeclI) =
      .ex (.normal stFinal) := by
    have hinit : runTask p o ((F - 2) - 1) (.expr st2 tIE) =
        .ev (.ok (tVal i0) st2) := by
      simpa [show (F - 2) - 1 = F - 3 by omega, tVal] using hIExpr
    have hbody : runTask p o ((F - 2) - 1)
        (.stmt { st2 with env := ⟨3, tVal i0, .var⟩ :: st2.env }
          tWhileRet) = .ex (.normal stFinal) := by
      have heq : ({ st2 with env := ⟨3, tVal i0, .var⟩ :: st2.env } :
          State) = st3 := by
        simp [st2, st3, tNState, tState, tNEnv, tEnv, tVal]
      have h' : runTask p o ((F - 2) - 1) (.stmt st3 tWhileRet) =
          .ex (.normal stFinal) := by
        simpa [show (F - 2) - 1 = F - 3 by omega] using hWhileRet
      rw [heq]
      exact h'
    have h := sc_stmt_decl p o (F - 2) (by omega) st2 .var 3 Ty.u64
      tIE tWhileRet (tVal i0) st2 (.ex (.normal stFinal)) hinit hbody
    simpa [tDeclI, s] using h
  have hDeclN : runTask p o (F - 1) (.stmt st1 tDeclN) =
      .ex (.normal stFinal) := by
    have hinit : runTask p o ((F - 1) - 1) (.expr st1 tNE) =
        .ev (.ok (tVal n) st1) := by
      have h' : runTask p o (F - 2) (.expr st1 tNE) =
          .ev (.ok (tVal n) st1) := by
        simpa [tVal] using hNExpr
      simpa [show (F - 1) - 1 = F - 2 by omega] using h'
    have hbody : runTask p o ((F - 1) - 1)
        (.stmt { st1 with env := ⟨2, tVal n, .const⟩ :: st1.env }
          tDeclI) = .ex (.normal stFinal) := by
      have heq : ({ st1 with env := ⟨2, tVal n, .const⟩ :: st1.env } :
          State) = st2 := by
        simp [st1, st2, tDState, tNState, tDEnv, tNEnv, tVal]
      have h' : runTask p o ((F - 1) - 1) (.stmt st2 tDeclI) =
          .ex (.normal stFinal) := by
        simpa [show (F - 1) - 1 = F - 2 by omega] using hDeclI
      rw [heq]
      exact h'
    have h := sc_stmt_decl p o (F - 1) (by omega) st1 .const 2 Ty.u64
      tNE tDeclI (tVal n) st1 (.ex (.normal stFinal)) hinit hbody
    simpa [tDeclN, s] using h
  have hDeclD : runTask p o F (.stmt st0 tDeclD) =
      .ex (.normal stFinal) := by
    have hinit : runTask p o (F - 1) (.expr st0 tDocE) =
        .ev (.ok docVal st0) := hDocExpr
    have hbody : runTask p o (F - 1)
        (.stmt { st0 with env := ⟨1, docVal, .const⟩ :: st0.env }
          tDeclN) = .ex (.normal stFinal) := by
      have heq : ({ st0 with env := ⟨1, docVal, .const⟩ :: st0.env } :
          State) = st1 := by
        simp [st0, st1, tEntryState, tDState, tEntryEnv, tDEnv]
      have h' : runTask p o (F - 1) (.stmt st1 tDeclN) =
          .ex (.normal stFinal) := hDeclN
      rw [heq]
      exact h'
    have h := sc_stmt_decl p o F (by omega) st0 .const 1 tDocTy
      tDocE tDeclN docVal st0 (.ex (.normal stFinal)) hinit hbody
    simpa [tDeclD, s] using h
  simpa [st0, stFinal] using hDeclD

theorem tinySkipWs_program_wf : tinySkipWsProgram.wf = true := by decide

theorem tinySkipWs_program_denotation
    (pbytes : Nat -> UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∃ v st, call tinySkipWsProgram ExternOracle.never (skipWsFuel n) 1
        [.singlePtr parserPtr tinyTy]
        (tinyDocStartState pbytes n i0) = .ok v st ∧
      v = .scalar .unit ∧
      st = { initialState with heap := parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8 } := by
  let p : Program := tinySkipWsProgram
  let o : ExternOracle := ExternOracle.never
  let F : Nat := skipWsFuel n
  let stCall : State := tinyDocStartState pbytes n i0
  let selfArg : Val := .singlePtr parserPtr tinyTy
  let final : State := tFinalBody pbytes n i0
  let entry : State := { stCall with env := Env.ofParams tinySkipWsFunc.params [selfArg], defers := [] }
  have hfunc1 : tinySkipWsProgram.func? 1 = some tinySkipWsFunc := by
    simp [tinySkipWsProgram, tinySkipWsFunc, isWsFunc, Program.func?]
  have hfunc0 : tinySkipWsProgram.func? 0 = some isWsFunc := by
    simp [tinySkipWsProgram, tinySkipWsFunc, isWsFunc, Program.func?]
  have hlayout : tinySkipWsProgram.layout = tinyLayout := rfl
  have hbig : n + 512 ≤ F := by
    have h := le_skipWsFuel n 512 (by decide)
    simpa [F, skipWsFuel] using h
  have hbody := runTinyBody p o hlayout hfunc0 pbytes n i0 hn hi
    (F - 2) (by omega)
  have hentry : entry = tEntryState pbytes n i0 := by
    simp [entry, stCall, tinyDocStartState, Env.ofParams,
      tinySkipWsFunc, tEntryState, tEntryEnv, tSelfVal, selfArg,
      parserPtr, tinyPtrDesc, initialState]
  have hdef : final.defers = [] := rfl
  have hbody' : runTask p o (F - 2) (.stmt entry tinySkipWsFunc.body) =
      .ex (.normal final) := by
    have hbdy : tinySkipWsFunc.body = tDeclD := tinySkipWsFunc_body_eq
    have h := hbody
    rw [← hentry] at h
    simpa [hbdy] using h
  have hblock : runTask p o (F - 1)
      (.stmt entry (Stmt.block tinySkipWsFunc.span tinySkipWsFunc.body)) =
      .ex (.normal final) := by
    have hbb : runTask p o (F - 2)
        (.stmt { entry with defers := [] } tinySkipWsFunc.body) =
        .ex (.normal final) := by
      simpa [entry] using hbody'
    have h := sc_stmt_block_normal p o (F - 1) (by omega) entry
      tinySkipWsFunc.span tinySkipWsFunc.body final hbb hdef
    have hst : ({ final with defers := entry.defers } : State) = final := by
      simp [final, tFinalBody, tState, initialState, entry]
    simpa [entry, hst] using h
  have hlen : ([selfArg] : List Val).length =
      tinySkipWsFunc.params.length := rfl
  have hcallRun := sc_call_normal_unit p o F (by omega) 1 [selfArg]
    stCall tinySkipWsFunc final hfunc1 hlen rfl hblock
  let stFinalCall : State :=
    { final with env := stCall.env, defers := stCall.defers }
  have hstate : stFinalCall =
      { initialState with heap := parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8 } := by
    simp [stFinalCall, final, tFinalBody, tState, initialState,
      stCall, tinyDocStartState]
  have hcall : call tinySkipWsProgram ExternOracle.never (skipWsFuel n) 1
      [.singlePtr parserPtr tinyTy] (tinyDocStartState pbytes n i0) =
      .ok (.scalar .unit) (let __src := initialState;
        { env := __src.env, heap := parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8,
          defers := __src.defers, nextAlloc := __src.nextAlloc }) := by
    simp only [call]
    have hcallTask : runTask tinySkipWsProgram ExternOracle.never
        (skipWsFuel n)
        (.call 1 [.singlePtr parserPtr tinyTy]
          (tinyDocStartState pbytes n i0)) =
        .run (.ok (.scalar .unit) stFinalCall) := by
      simpa [p, o, F, stCall, selfArg, tinySkipWsFunc, stFinalCall]
        using hcallRun
    rw [hcallTask, hstate]
    rfl
  refine ⟨.scalar .unit,
    { initialState with heap := parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8 }, ?_, rfl, rfl⟩
  simpa [selfArg] using hcall

end Zjson.Theory.ZigSubset.SourceClosure
