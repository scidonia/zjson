/-
Source denotation of the shipped `Parser.skipWs` slice
(`python/src/zigolean_fused_ext.zig:222-231`): the source-encoded program
advances `self.i` over the leading whitespace bytes from the initial `i` and
writes the new index back through the parser pointer.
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

/-! ## Source model step lemmas -/

private theorem skipWsModelAux_step (d : Nat → UInt8) (n i : Nat)
    (hi : i < n)
    (hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = true) :
    skipWsModelAux d n (n - i + 1) i =
      skipWsModelAux d n (n - (i + 1) + 1) (i + 1) := by
  have h1 : skipWsModelAux d n (n - i + 1) i =
      skipWsModelAux d n (n - i) (i + 1) := by
    rw [show n - i + 1 = (n - i) + 1 by omega]
    simp [skipWsModelAux, hi, hw]
  rw [h1, show n - i = n - (i + 1) + 1 by omega]

private theorem skipWsModelAux_le (d : Nat → UInt8) (n : Nat) :
    ∀ (f i : Nat), i ≤ n → skipWsModelAux d n f i ≤ n
  | 0, i, hi => by simp [skipWsModelAux]; exact hi
  | f + 1, i, hi => by
      by_cases h : i < n ∧ Zjson.ParserProof.Core.isWsSpace (d i).toNat
      · have hlt : i < n := h.1
        have hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = true := h.2
        simp [skipWsModelAux, hlt, hw]
        exact skipWsModelAux_le d n f (i + 1) (by omega)
      · have hnot := h
        simp [skipWsModelAux, hnot]
        exact hi

private theorem skipWsModel_le (d : Nat → UInt8) (n i : Nat) (hi : i ≤ n) :
    skipWsModel d n i ≤ n := by
  unfold skipWsModel
  exact skipWsModelAux_le d n (n - i + 1) i hi

private theorem skipWsModel_step (d : Nat → UInt8) (n i : Nat)
    (hi : i < n)
    (hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = true) :
    skipWsModel d n i =
      skipWsModelAux d n (n - (i + 1) + 1) (i + 1) := by
  unfold skipWsModel
  exact skipWsModelAux_step d n i hi hw

private theorem skipWsModel_eq_self_of_lt_false (d : Nat → UInt8) (n i : Nat)
    (h : ¬ i < n) : skipWsModel d n i = i := by
  unfold skipWsModel
  have h1 : n - i + 1 = (n - i) + 1 := by omega
  rw [h1]
  simp [skipWsModelAux, h]

private theorem skipWsModel_eq_self_of_ws_false (d : Nat → UInt8) (n i : Nat)
    (hi : i < n)
    (hw : Zjson.ParserProof.Core.isWsSpace (d i).toNat = false) :
    skipWsModel d n i = i := by
  unfold skipWsModel
  have h1 : n - i + 1 = (n - i) + 1 := by omega
  rw [h1]
  simp [skipWsModelAux, hi, hw]

/-! ## Program pieces and environments -/

private abbrev s := scSpan
private def docTy : Ty := .manyPtr true Ty.u8
private def selfTy : Ty := parserPtrTy
private def selfVal : Val := .singlePtr parserPtr parserTy
private def selfE : Expr := .local s 0 selfTy
private def docE : Expr := .field s docTy selfE "doc"
private def nE : Expr := .field s Ty.u64 selfE "n"
private def iE : Expr := .field s Ty.u64 selfE "i"
private def dLoc : Expr := .local s 1 docTy
private def nLoc : Expr := .local s 2 Ty.u64
private def iLoc : Expr := .local s 3 Ty.u64
private def cond : Expr := .binop s .bool .lt iLoc nLoc
private def dAt : Expr :=
  .index s Ty.u8 dLoc (.cast s .intCast Ty.usize iLoc)
private def callIsWs : Expr := .call s 0 Ty.bool [dAt]
private def condWs : Expr := .binop s .bool .and cond callIsWs
private def incExpr : Expr :=
  .binop s Ty.u64 .add iLoc (.intLit s Ty.u64 1)
private def inc : Stmt := .assign s 3 incExpr
private def incSeq : Stmt := .seq s inc (.skip s)
private def whileS : Stmt := .while s condWs none incSeq
private def storeSeq : Stmt :=
  .seq s (.storeField s selfE "i" iLoc) (.skip s)
private def thenS : Stmt := .seq s inc (.seq s whileS storeSeq)
private def ifS : Stmt :=
  .seq s (.ite s condWs thenS (.skip s)) (.skip s)
private def declI : Stmt := .decl s .var 3 Ty.u64 iE ifS
private def declN : Stmt := .decl s .const 2 Ty.u64 nE declI
private def declD : Stmt := .decl s .const 1 docTy docE declN

private theorem skipWsFunc_body_eq : skipWsFunc.body = declD := rfl

private def skEntryEnv : Env := [⟨0, selfVal, .const⟩]
private def skEnv1 : Env := [⟨1, docVal, .const⟩, ⟨0, selfVal, .const⟩]
private def skEnv2 (n : Nat) : Env :=
  ⟨2, .scalar (.int false 64 n), .const⟩ :: skEnv1
private def skEnv3 (n i : Nat) : Env :=
  ⟨3, .scalar (.int false 64 i), .var⟩ :: skEnv2 n

private def skState (pbytes : Nat → UInt8) (n i0 : Nat) (env : Env) : State :=
  { initialState with heap := parserDocHeap pbytes n i0, env := env }

private def skFinalHeap (pbytes : Nat → UInt8) (n i0 : Nat) : Heap :=
  if i0 < n ∧ Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat then
    parserHeapWrite (parserDocHeap pbytes n i0) 0 16
      (skipWsModel pbytes n i0) 8
  else parserDocHeap pbytes n i0

private def skFinalState (pbytes : Nat → UInt8) (n i0 : Nat) : State :=
  { initialState with heap := skFinalHeap pbytes n i0, env := skEnv3 n (skipWsModel pbytes n i0) }

private theorem skEntryEnv_lookup0 :
    Env.lookup skEntryEnv 0 = some ⟨0, selfVal, .const⟩ := by
  simp [skEntryEnv, Env.lookup]

private theorem skEnv1_lookup0 :
    Env.lookup skEnv1 0 = some ⟨0, selfVal, .const⟩ := by
  simp [skEnv1, Env.lookup]

private theorem skEnv1_lookup1 :
    Env.lookup skEnv1 1 = some ⟨1, docVal, .const⟩ := by
  simp [skEnv1, Env.lookup]

private theorem skEnv2_lookup0 (n : Nat) :
    Env.lookup (skEnv2 n) 0 = some ⟨0, selfVal, .const⟩ := by
  simp [skEnv2, skEnv1, Env.lookup]

private theorem skEnv2_lookup1 (n : Nat) :
    Env.lookup (skEnv2 n) 1 = some ⟨1, docVal, .const⟩ := by
  simp [skEnv2, skEnv1, Env.lookup]

private theorem skEnv2_lookup2 (n : Nat) :
    Env.lookup (skEnv2 n) 2 =
      some ⟨2, .scalar (.int false 64 n), .const⟩ := by
  simp [skEnv2, Env.lookup]

private theorem skEnv3_lookup0 (n i : Nat) :
    Env.lookup (skEnv3 n i) 0 = some ⟨0, selfVal, .const⟩ := by
  simp [skEnv3, skEnv2, skEnv1, Env.lookup]

private theorem skEnv3_lookup1 (n i : Nat) :
    Env.lookup (skEnv3 n i) 1 = some ⟨1, docVal, .const⟩ := by
  simp [skEnv3, skEnv2, skEnv1, Env.lookup]

private theorem skEnv3_lookup2 (n i : Nat) :
    Env.lookup (skEnv3 n i) 2 =
      some ⟨2, .scalar (.int false 64 n), .const⟩ := by
  simp [skEnv3, skEnv2, Env.lookup]

private theorem skEnv3_lookup3 (n i : Nat) :
    Env.lookup (skEnv3 n i) 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩ := by
  simp [skEnv3, Env.lookup]

private theorem skEnv3_assign3 (n i j : Nat) :
    Env.assign? (skEnv3 n i) 3 (.scalar (.int false 64 j)) =
      .ok (skEnv3 n j) := by
  simp [skEnv3, Env.assign?]

/-! ## Condition and loop lemmas -/

private theorem runSkCondWs (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 i : Nat)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64)
    (hfunc : p.func? 0 = some isWsFunc)
    (G : Nat) (hG : 60 ≤ G) :
    runTask p o G
        (.expr (skState pbytes n i0 (skEnv3 n i)) condWs) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) &&
          Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat)))
        (skState pbytes n i0 (skEnv3 n i))) := by
  let st : State := skState pbytes n i0 (skEnv3 n i)
  have hIlook : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩ := by
    simpa [st, skState] using skEnv3_lookup3 n i
  have hNlook : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 n), .const⟩ := by
    simpa [st, skState] using skEnv3_lookup2 n i
  have hI : runTask p o (G - 2) (.expr st iLoc) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    sc_expr_local p o (G - 2) (by omega) st 3 Ty.u64
      ⟨3, .scalar (.int false 64 i), .var⟩ hIlook
  have hN : runTask p o (G - 2) (.expr st nLoc) =
      .ev (.ok (.scalar (.int false 64 n)) st) :=
    sc_expr_local p o (G - 2) (by omega) st 2 Ty.u64
      ⟨2, .scalar (.int false 64 n), .const⟩ hNlook
  have hcondRaw : runTask p o (G - 1) (.expr st cond) =
      .ev (.ok (.scalar (.bool (decide (i < n)))) st) :=
    sc_expr_binop p o (G - 1) (by omega) st .bool .lt iLoc nLoc
      (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
      (.scalar (.bool (decide (i < n)))) hI hN
      (sc_evalBin_lt_int 64 i n)
  by_cases hlt : i < n
  · have hcondTrue : runTask p o (G - 1) (.expr st cond) =
        .ev (.ok (.scalar (.bool true)) st) := by
      simpa [decide_eq_true hlt] using hcondRaw
    have hDlook : Env.lookup st.env 1 = some ⟨1, docVal, .const⟩ := by
      simpa [st, skState] using skEnv3_lookup1 n i
    have hD : runTask p o (G - 4) (.expr st dLoc) =
        .ev (.ok docVal st) :=
      sc_expr_local p o (G - 4) (by omega) st 1 docTy
        ⟨1, docVal, .const⟩ hDlook
    have hIcast : runTask p o (G - 5) (.expr st iLoc) =
        .ev (.ok (.scalar (.int false 64 i)) st) :=
      sc_expr_local p o (G - 5) (by omega) st 3 Ty.u64
        ⟨3, .scalar (.int false 64 i), .var⟩ hIlook
    have hCast : runTask p o (G - 4)
        (.expr st (.cast s .intCast Ty.usize iLoc)) =
        .ev (.ok (.scalar (.int false 64 i)) st) :=
      sc_expr_cast p o (G - 4) (by omega) st .intCast Ty.usize iLoc
        (.scalar (.int false 64 i)) (.scalar (.int false 64 i))
        hIcast (sc_evalCast_intCast_usize i hi)
    have hlookDoc : st.heap.lookup 1 = some (docAlloc pbytes n) := by
      simpa [st, skState] using parserDocHeap_lookup1 pbytes n i0
    have hByte : runTask p o (G - 3) (.expr st dAt) =
        .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
      have hidx := sc_expr_index p o (G - 3) (by omega) st Ty.u8 dLoc
        (.cast s .intCast Ty.usize iLoc) docVal
        (.scalar (.int false 64 i))
        (.scalar (.int false 8 (pbytes i).toNat)) hD hCast
        (evalIndex_docByte st.heap pbytes n i hlt hlookDoc)
      simpa [dAt, dLoc, s, scSpan] using hidx
    have hc : (pbytes i).toNat < 2 ^ 8 := (pbytes i).toNat_lt
    have hCallRaw := isWsCallExpr_run p o (G - 1) (by omega) st dAt
      (pbytes i).toNat hc hfunc
      (by
        have hArg : runTask p o ((G - 1) - 2) (.expr st dAt) =
            .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) := by
          simpa [show (G - 1) - 2 = G - 3 by omega] using hByte
        exact hArg)
    have hCall : runTask p o (G - 1)
        (.expr st callIsWs) =
        .ev (.ok (.scalar (.bool
          (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat))) st) := by
      simpa [callIsWs, s, scSpan] using hCallRaw
    have hand := sc_expr_and_true p o G (by omega) st st st .bool cond callIsWs
      (Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat)
      hcondTrue hCall
    simpa [condWs, decide_eq_true hlt] using hand
  · have hcondFalse : runTask p o (G - 1) (.expr st cond) =
        .ev (.ok (.scalar (.bool false)) st) := by
      simpa [decide_eq_false hlt] using hcondRaw
    have hand := sc_expr_and_false p o G (by omega) st st .bool cond callIsWs
      hcondFalse
    simpa [condWs, decide_eq_false hlt] using hand

private theorem runSkLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64)
    (hfunc : p.func? 0 = some isWsFunc) :
    ∀ (k i : Nat), i + k = n →
      ∀ (fuel : Nat), 100 + k ≤ fuel →
        runTask p o fuel
            (.loop (skState pbytes n i0 (skEnv3 n i)) condWs none incSeq) =
          .ex (.normal (skState pbytes n i0
            (skEnv3 n (skipWsModelAux pbytes n (n - i + 1) i)))) := by
  intro k
  induction k with
  | zero =>
      intro i hik fuel hfuel
      have hieq : i = n := by omega
      subst i
      have hi64 : n < 2 ^ 64 := hn
      let st : State := skState pbytes n i0 (skEnv3 n n)
      have hcondRaw := runSkCondWs p o pbytes n i0 n hn hi64 hfunc
        (fuel - 1) (by omega)
      have hcondFalse : runTask p o (fuel - 1) (.expr st condWs) =
          .ev (.ok (.scalar (.bool false)) st) := by
        have h' := hcondRaw
        simpa [st, decide_eq_false (by omega : ¬ n < n)] using h'
      have hloop := sc_loop_false p o fuel (by omega) st condWs incSeq
        hcondFalse
      have hmodel : skipWsModelAux pbytes n 1 n = n := by
        simp [skipWsModelAux]
      simpa [st, hmodel] using hloop
  | succ k ih =>
      intro i hik fuel hfuel
      have hlt : i < n := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hsafe : i + 1 < 2 ^ 64 := by omega
      let st : State := skState pbytes n i0 (skEnv3 n i)
      let st1 : State := skState pbytes n i0 (skEnv3 n (i + 1))
      have hcondRaw := runSkCondWs p o pbytes n i0 i hn hi64 hfunc
        (fuel - 1) (by omega)
      by_cases hws : Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat = true
      · have hcondTrue : runTask p o (fuel - 1) (.expr st condWs) =
            .ev (.ok (.scalar (.bool true)) st) := by
          have h' := hcondRaw
          simpa [st, decide_eq_true hlt, hws] using h'
        have hIlook : Env.lookup (skEnv3 n i) 3 =
            some ⟨3, .scalar (.int false 64 i), .var⟩ :=
          skEnv3_lookup3 n i
        have hIloc : runTask p o (fuel - 4)
            (.expr (skState pbytes n i0 (skEnv3 n i)) iLoc) =
            .ev (.ok (.scalar (.int false 64 i))
              (skState pbytes n i0 (skEnv3 n i))) :=
          sc_expr_local p o (fuel - 4) (by omega)
            (skState pbytes n i0 (skEnv3 n i)) 3 Ty.u64
            ⟨3, .scalar (.int false 64 i), .var⟩
            (by simpa [skState] using hIlook)
        have hInt1 : runTask p o (fuel - 4)
            (.expr (skState pbytes n i0 (skEnv3 n i))
              (.intLit s Ty.u64 1)) =
            .ev (.ok (.scalar (.int false 64 1))
              (skState pbytes n i0 (skEnv3 n i))) := by
          have hof : Val.ofIntAt? Ty.u64 1 =
              some (.scalar (.int false 64 1)) := by
            simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
          exact sc_expr_intLit p o (fuel - 4) (by omega) _ Ty.u64 1 _
            hof
        have hIncRhs : runTask p o (fuel - 3)
            (.expr (skState pbytes n i0 (skEnv3 n i)) incExpr) =
            .ev (.ok (.scalar (.int false 64 (i + 1)))
              (skState pbytes n i0 (skEnv3 n i))) :=
          sc_expr_binop p o (fuel - 3) (by omega)
            (skState pbytes n i0 (skEnv3 n i)) Ty.u64 .add iLoc
            (.intLit s Ty.u64 1)
            (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
            (.scalar (.int false 64 (i + 1)))
            (by
              have h : runTask p o ((fuel - 3) - 1)
                  (.expr (skState pbytes n i0 (skEnv3 n i)) iLoc) =
                  .ev (.ok (.scalar (.int false 64 i))
                    (skState pbytes n i0 (skEnv3 n i))) := by
                simpa [show (fuel - 3) - 1 = fuel - 4 by omega,
                  iLoc, s] using hIloc
              exact h)
            (by
              have h : runTask p o ((fuel - 3) - 1)
                  (.expr (skState pbytes n i0 (skEnv3 n i))
                    (.intLit s Ty.u64 1)) =
                  .ev (.ok (.scalar (.int false 64 1))
                    (skState pbytes n i0 (skEnv3 n i))) := by
                simpa [show (fuel - 3) - 1 = fuel - 4 by omega,
                  iLoc, s] using hInt1
              exact h)
            (sc_evalBin_add_u64 i 1 hsafe)
        have hIncStmt : runTask p o (fuel - 2)
            (.stmt (skState pbytes n i0 (skEnv3 n i)) inc) =
            .ex (.normal (skState pbytes n i0 (skEnv3 n (i + 1)))) := by
          have h := sc_stmt_assign p o (fuel - 2) (by omega)
            (skState pbytes n i0 (skEnv3 n i)) 3 incExpr
            (.scalar (.int false 64 (i + 1)))
            (skState pbytes n i0 (skEnv3 n i)) (skEnv3 n (i + 1))
            (by
              have h' : runTask p o (fuel - 2 - 1)
                  (.expr (skState pbytes n i0 (skEnv3 n i)) incExpr) =
                  .ev (.ok (.scalar (.int false 64 (i + 1)))
                    (skState pbytes n i0 (skEnv3 n i))) := by
                simpa [show fuel - 2 - 1 = fuel - 3 by omega,
                  incExpr] using hIncRhs
              exact h')
            (skEnv3_assign3 n i (i + 1))
          simpa [inc, skState] using h
        have hSkip : runTask p o (fuel - 2)
            (.stmt (skState pbytes n i0 (skEnv3 n (i + 1))) (.skip s)) =
            .ex (.normal (skState pbytes n i0 (skEnv3 n (i + 1)))) :=
          sc_stmt_skip p o (fuel - 2) (by omega) _
        have hBody : runTask p o (fuel - 1)
            (.stmt (skState pbytes n i0 (skEnv3 n i)) incSeq) =
            .ex (.normal (skState pbytes n i0 (skEnv3 n (i + 1)))) := by
          have h := sc_stmt_seq p o (fuel - 1) (by omega)
            (skState pbytes n i0 (skEnv3 n i)) inc (.skip s)
            (skState pbytes n i0 (skEnv3 n (i + 1)))
            (.ex (.normal (skState pbytes n i0 (skEnv3 n (i + 1)))))
            (by
              have h' : runTask p o (fuel - 1 - 1)
                  (.stmt (skState pbytes n i0 (skEnv3 n i)) inc) =
                  .ex (.normal (skState pbytes n i0 (skEnv3 n (i + 1)))) := by
                simpa [show fuel - 1 - 1 = fuel - 2 by omega,
                  incSeq, s] using hIncStmt
              exact h')
            (by
              have h' : runTask p o (fuel - 1 - 1)
                  (.stmt (skState pbytes n i0 (skEnv3 n (i + 1)))
                    (.skip s)) =
                  .ex (.normal (skState pbytes n i0 (skEnv3 n (i + 1)))) := by
                simpa [show fuel - 1 - 1 = fuel - 2 by omega] using hSkip
              exact h')
          simpa [incSeq] using h
        have hstep := sc_loop_normal p o fuel (by omega)
          (skState pbytes n i0 (skEnv3 n i))
          (skState pbytes n i0 (skEnv3 n (i + 1))) condWs incSeq
          hcondTrue hBody
        have hrec := ih (i + 1) (by omega) (fuel - 1) (by omega)
        have hmodel := skipWsModelAux_step pbytes n i hlt hws
        have hstep' := hstep
        rw [hrec] at hstep'
        simpa [hmodel, st] using hstep'
      · have hwsf : Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat = false := by
          cases h : Zjson.ParserProof.Core.isWsSpace (pbytes i).toNat <;>
            simp_all
        have hcondFalse : runTask p o (fuel - 1) (.expr st condWs) =
            .ev (.ok (.scalar (.bool false)) st) := by
          have h' := hcondRaw
          simpa [st, decide_eq_true hlt, hwsf] using h'
        have hloop := sc_loop_false p o fuel (by omega) st condWs incSeq
          hcondFalse
        have hmodel : skipWsModelAux pbytes n (n - i + 1) i = i := by
          have h1 : n - i + 1 = (n - i) + 1 := by omega
          rw [h1]
          simp [skipWsModelAux, hlt, hwsf]
        simpa [st, hmodel] using hloop

/-! ## Main body and denotation -/

private theorem runSkBody (p : Program) (o : ExternOracle)
    (hlayout : p.layout = parserErrorLayout)
    (hfunc : p.func? 0 = some isWsFunc)
    (pbytes : Nat → UInt8) (n i0 : Nat) (hn : n < 2 ^ 64)
    (hi : i0 < 2 ^ 64) :
    ∀ (F : Nat), 200 + n ≤ F →
      runTask p o F
          (.stmt (skState pbytes n i0 skEntryEnv) declD) =
        .ex (.normal (skFinalState pbytes n i0)) := by
  intro F hF
  let st0 : State := skState pbytes n i0 skEntryEnv
  let st1 : State := skState pbytes n i0 skEnv1
  let st2 : State := skState pbytes n i0 (skEnv2 n)
  let st3 : State := skState pbytes n i0 (skEnv3 n i0)
  let final := skFinalState pbytes n i0
  -- field `doc`
  have hself0 : Env.lookup st0.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [st0, skState, skEntryEnv, selfVal, Env.lookup]
  have hDocBase : runTask p o (F - 2)
      (.expr st0 (.local s 0 selfTy)) = .ev (.ok selfVal st0) := by
    have h := sc_expr_local p o (F - 2) (by omega) st0 0 selfTy
      ⟨0, selfVal, .const⟩ hself0
    simpa [selfTy, s] using h
  have hDocExpr : runTask p o (F - 1) (.expr st0 docE) =
      .ev (.ok docVal st0) := by
    have h := sc_expr_field_ptr p o (F - 1) (by omega) st0 docTy 0 selfTy
      "doc" parserPtr parserTy docVal
      (by
        have h' : runTask p o (F - 1 - 1)
            (.expr st0 (.local scSpan 0 selfTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) st0) := by
          simpa [show F - 1 - 1 = F - 2 by omega, selfVal, selfTy, s, scSpan]
            using hDocBase
        exact h')
      (parserDocField_read p hlayout pbytes n i0)
    simpa [docE, selfE, selfTy, s] using h
  -- field `n`
  have hself1 : Env.lookup st1.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [st1, skState, skEnv1, selfVal, Env.lookup]
  have hNBase : runTask p o (F - 3)
      (.expr st1 (.local s 0 selfTy)) = .ev (.ok selfVal st1) := by
    have h := sc_expr_local p o (F - 3) (by omega) st1 0 selfTy
      ⟨0, selfVal, .const⟩ hself1
    simpa [selfTy, s] using h
  have hNExpr : runTask p o (F - 2) (.expr st1 nE) =
      .ev (.ok (.scalar (.int false 64 n)) st1) := by
    have h := sc_expr_field_ptr p o (F - 2) (by omega) st1 Ty.u64 0 selfTy
      "n" parserPtr parserTy (.scalar (.int false 64 n))
      (by
        have h' : runTask p o (F - 2 - 1)
            (.expr st1 (.local scSpan 0 selfTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) st1) := by
          simpa [show F - 2 - 1 = F - 3 by omega, selfVal, selfTy, s, scSpan]
            using hNBase
        exact h')
      (parserNField_read p hlayout pbytes n i0 hn)
    simpa [nE, selfE, selfTy, s] using h
  -- field `i`
  have hself2 : Env.lookup st2.env 0 = some ⟨0, selfVal, .const⟩ := by
    simp [st2, skState, skEnv2, skEnv1, selfVal, Env.lookup]
  have hIBase : runTask p o (F - 4)
      (.expr st2 (.local s 0 selfTy)) = .ev (.ok selfVal st2) := by
    have h := sc_expr_local p o (F - 4) (by omega) st2 0 selfTy
      ⟨0, selfVal, .const⟩ hself2
    simpa [selfTy, s] using h
  have hIExpr : runTask p o (F - 3) (.expr st2 iE) =
      .ev (.ok (.scalar (.int false 64 i0)) st2) := by
    have h := sc_expr_field_ptr p o (F - 3) (by omega) st2 Ty.u64 0 selfTy
      "i" parserPtr parserTy (.scalar (.int false 64 i0))
      (by
        have h' : runTask p o (F - 3 - 1)
            (.expr st2 (.local scSpan 0 selfTy)) =
            .ev (.ok (.singlePtr parserPtr parserTy) st2) := by
          simpa [show F - 3 - 1 = F - 4 by omega, selfVal, selfTy, s, scSpan]
            using hIBase
        exact h')
      (parserIField_read p hlayout pbytes n i0 hi)
    simpa [iE, selfE, selfTy, s] using h

  -- condition at the top of `if`
  have hCondRaw := runSkCondWs p o pbytes n i0 i0 hn hi hfunc
    (F - 5) (by omega)
  have hIfBody : runTask p o (F - 4)
      (.stmt st3 (.ite s condWs thenS (.skip s))) =
      .ex (.normal final) := by
    by_cases hlt : i0 < n
    · by_cases hws : Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat = true
      · have hCondTrue : runTask p o (F - 5) (.expr st3 condWs) =
            .ev (.ok (.scalar (.bool true)) st3) := by
          have h' := hCondRaw
          simpa [st3, decide_eq_true hlt, hws] using h'
        -- loop from i0 + 1
        have hi64 : i0 + 1 < 2 ^ 64 := by omega
        have hIncRhs : runTask p o (F - 7)
            (.expr st3 incExpr) =
            .ev (.ok (.scalar (.int false 64 (i0 + 1))) st3) := by
          have hIloc : runTask p o (F - 8) (.expr st3 iLoc) =
              .ev (.ok (.scalar (.int false 64 i0)) st3) := by
            have h := sc_expr_local p o (F - 8) (by omega) st3 3 Ty.u64
              ⟨3, .scalar (.int false 64 i0), .var⟩
              (by simpa [st3, skState] using skEnv3_lookup3 n i0)
            simpa [iLoc, s] using h
          have hInt1 : runTask p o (F - 8)
              (.expr st3 (.intLit s Ty.u64 1)) =
              .ev (.ok (.scalar (.int false 64 1)) st3) := by
            have hof : Val.ofIntAt? Ty.u64 1 =
                some (.scalar (.int false 64 1)) := by
              simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
            exact sc_expr_intLit p o (F - 8) (by omega) st3 Ty.u64 1 _
              hof
          have h := sc_expr_binop p o (F - 7) (by omega) st3 Ty.u64 .add
            iLoc (.intLit s Ty.u64 1)
            (.scalar (.int false 64 i0)) (.scalar (.int false 64 1))
            (.scalar (.int false 64 (i0 + 1)))
            (by
              have h' : runTask p o ((F - 7) - 1) (.expr st3 iLoc) =
                  .ev (.ok (.scalar (.int false 64 i0)) st3) := by
                simpa [show (F - 7) - 1 = F - 8 by omega, iLoc, s]
                  using hIloc
              exact h')
            (by
              have h' : runTask p o ((F - 7) - 1)
                  (.expr st3 (.intLit s Ty.u64 1)) =
                  .ev (.ok (.scalar (.int false 64 1)) st3) := by
                simpa [show (F - 7) - 1 = F - 8 by omega, s]
                  using hInt1
              exact h')
            (sc_evalBin_add_u64 i0 1 (by omega))
          simpa [incExpr] using h
        let stInc : State := skState pbytes n i0 (skEnv3 n (i0 + 1))
        have hIncStmt : runTask p o (F - 6) (.stmt st3 inc) =
            .ex (.normal stInc) := by
          have h := sc_stmt_assign p o (F - 6) (by omega) st3 3 incExpr
            (.scalar (.int false 64 (i0 + 1))) st3 (skEnv3 n (i0 + 1))
            (by
              have h' : runTask p o (F - 6 - 1) (.expr st3 incExpr) =
                  .ev (.ok (.scalar (.int false 64 (i0 + 1))) st3) := by
                simpa [show F - 6 - 1 = F - 7 by omega] using hIncRhs
              exact h')
            (skEnv3_assign3 n i0 (i0 + 1))
          simpa [inc, st3, stInc, skState] using h
        -- while loop
        have hLoop : runTask p o (F - 7) (.stmt stInc whileS) =
            .ex (.normal (skState pbytes n i0
              (skEnv3 n (skipWsModel pbytes n i0)))) := by
          have hw := sc_stmt_while p o (F - 7) (by omega) stInc condWs none
            incSeq
          have hloop := runSkLoop p o pbytes n i0 hn hfunc
            (n - (i0 + 1)) (i0 + 1) (by omega) (F - 8) (by omega)
          have hmodel := skipWsModel_step pbytes n i0 hlt hws
          have hloop' : runTask p o (F - 7 - 1)
              (.loop stInc condWs none incSeq) =
              .ex (.normal (skState pbytes n i0
                (skEnv3 n (skipWsModelAux pbytes n
                  (n - (i0 + 1) + 1) (i0 + 1))))) := by
            simpa [show F - 7 - 1 = F - 8 by omega, stInc] using hloop
          have hw' := hw.trans hloop'
          simpa [whileS, stInc, hmodel] using hw'
        -- store `self.i = i`
        let stLoop : State := skState pbytes n i0
          (skEnv3 n (skipWsModel pbytes n i0))
        have hSelfLook : Env.lookup stLoop.env 0 =
            some ⟨0, selfVal, .const⟩ := by
          simpa [stLoop, skState] using skEnv3_lookup0 n
            (skipWsModel pbytes n i0)
        have hILook : Env.lookup stLoop.env 3 =
            some ⟨3, .scalar (.int false 64 (skipWsModel pbytes n i0)),
              .var⟩ := by
          simpa [stLoop, skState] using skEnv3_lookup3 n
            (skipWsModel pbytes n i0)
        have hBase : runTask p o (F - 9)
            (.expr stLoop (.local s 0 selfTy)) =
            .ev (.ok selfVal stLoop) := by
          have h := sc_expr_local p o (F - 9) (by omega) stLoop 0 selfTy
            ⟨0, selfVal, .const⟩ hSelfLook
          simpa [selfTy, s] using h
        have hValLocal : runTask p o (F - 9)
            (.expr stLoop iLoc) =
            .ev (.ok (.scalar
              (.int false 64 (skipWsModel pbytes n i0))) stLoop) := by
          have h := sc_expr_local p o (F - 9) (by omega) stLoop 3 Ty.u64
            ⟨3, .scalar (.int false 64 (skipWsModel pbytes n i0)), .var⟩
            hILook
          simpa [iLoc, s] using h
        have hFinalLe : skipWsModel pbytes n i0 ≤ n :=
          skipWsModel_le pbytes n i0 (by omega)
        have hStore : storePtrField? p parserPtr parserTy "i"
            (.scalar (.int false 64 (skipWsModel pbytes n i0)))
            stLoop.heap =
            .ok (parserHeapWrite (parserDocHeap pbytes n i0) 0 16
              (skipWsModel pbytes n i0) 8) := by
          have h := parserIField_store p hlayout pbytes n i0
            (skipWsModel pbytes n i0) (by omega)
          simpa [stLoop, skState] using h
        have hStoreStmt : runTask p o (F - 8)
            (.stmt stLoop (.storeField s selfE "i" iLoc)) =
            .ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }) := by
          have h := sc_stmt_storeField_ptr p o (F - 8) (by omega) stLoop
            0 selfTy "i" iLoc parserPtr parserTy
            (.scalar (.int false 64 (skipWsModel pbytes n i0)))
            stLoop stLoop ⟨0, selfVal, .const⟩ _
            (by
              have h' : runTask p o (F - 8 - 1)
                  (.expr stLoop (.local scSpan 0 selfTy)) =
                  .ev (.ok (.singlePtr parserPtr parserTy) stLoop) := by
                simpa [show F - 8 - 1 = F - 9 by omega, selfVal, selfTy, s, scSpan]
                  using hBase
              exact h')
            (by
              have h' : runTask p o (F - 8 - 1) (.expr stLoop iLoc) =
                  .ev (.ok (.scalar
                    (.int false 64 (skipWsModel pbytes n i0))) stLoop) := by
                simpa [show F - 8 - 1 = F - 9 by omega] using hValLocal
              exact h')
            hSelfLook hStore
          simpa [selfE, selfTy] using h
        have hSkipAfter : runTask p o (F - 8)
            (.stmt { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 } (.skip s)) =
            .ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }) :=
          sc_stmt_skip p o (F - 8) (by omega) _
        have hStoreSeq : runTask p o (F - 7) (.stmt stLoop storeSeq) =
            .ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }) := by
          have h := sc_stmt_seq p o (F - 7) (by omega) stLoop
            (.storeField s selfE "i" iLoc) (.skip s)
            { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }
            (.ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }))
            (by
              have h' : runTask p o (F - 7 - 1)
                  (.stmt stLoop (.storeField s selfE "i" iLoc)) =
                  .ex (.normal { stLoop with
                    heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                      (skipWsModel pbytes n i0) 8 }) := by
                simpa [show F - 7 - 1 = F - 8 by omega] using hStoreStmt
              exact h')
            (by
              have h' : runTask p o (F - 7 - 1)
                  (.stmt { stLoop with
                    heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                      (skipWsModel pbytes n i0) 8 } (.skip s)) =
                  .ex (.normal { stLoop with
                    heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                      (skipWsModel pbytes n i0) 8 }) := by
                simpa [show F - 7 - 1 = F - 8 by omega] using hSkipAfter
              exact h')
          simpa [storeSeq] using h
        have hWhileStore : runTask p o (F - 6)
            (.stmt stInc (.seq s whileS storeSeq)) =
            .ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }) :=
          sc_stmt_seq p o (F - 6) (by omega) stInc whileS storeSeq
            stLoop
            (.ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }))
            (by
              have h' : runTask p o (F - 6 - 1) (.stmt stInc whileS) =
                  .ex (.normal stLoop) := by
                simpa [show F - 6 - 1 = F - 7 by omega] using hLoop
              exact h')
            (by
              have h' : runTask p o (F - 6 - 1)
                  (.stmt stLoop storeSeq) =
                  .ex (.normal { stLoop with
                    heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                      (skipWsModel pbytes n i0) 8 }) := by
                simpa [show F - 6 - 1 = F - 7 by omega] using hStoreSeq
              exact h')
        have hThen : runTask p o (F - 5) (.stmt st3 thenS) =
            .ex (.normal { stLoop with
              heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                (skipWsModel pbytes n i0) 8 }) :=
          sc_stmt_seq p o (F - 5) (by omega) st3 inc
            (.seq s whileS storeSeq) stInc _
            (by
              have h' : runTask p o (F - 5 - 1) (.stmt st3 inc) =
                  .ex (.normal stInc) := by
                simpa [show F - 5 - 1 = F - 6 by omega] using hIncStmt
              exact h')
            (by
              have h' : runTask p o (F - 5 - 1)
                  (.stmt stInc (.seq s whileS storeSeq)) =
                  .ex (.normal { stLoop with
                    heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                      (skipWsModel pbytes n i0) 8 }) := by
                simpa [show F - 5 - 1 = F - 6 by omega] using hWhileStore
              exact h')
        have hIte := sc_stmt_ite_true p o (F - 4) (by omega) st3 condWs
          thenS (.skip s)
          (.ex (.normal { stLoop with
            heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
              (skipWsModel pbytes n i0) 8 }))
          (by
            have h' : runTask p o (F - 4 - 1) (.expr st3 condWs) =
                .ev (.ok (.scalar (.bool true)) st3) := by
              simpa [show F - 4 - 1 = F - 5 by omega] using hCondTrue
            exact h')
          (by
            have h' : runTask p o (F - 4 - 1) (.stmt st3 thenS) =
                .ex (.normal { stLoop with
                  heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
                    (skipWsModel pbytes n i0) 8 }) := by
              simpa [show F - 4 - 1 = F - 5 by omega] using hThen
            exact h')
        have hfinalEq : ({ stLoop with
            heap := parserHeapWrite (parserDocHeap pbytes n i0) 0 16
              (skipWsModel pbytes n i0) 8 } : State) = final := by
          simp [final, skFinalState, skFinalHeap, stLoop, skState,
            hlt, hws, initialState]
        simpa [hfinalEq] using hIte
      · have hwsf : Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat = false := by
          cases h : Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat <;>
            simp_all
        have hCondFalse : runTask p o (F - 5) (.expr st3 condWs) =
            .ev (.ok (.scalar (.bool false)) st3) := by
          have h' := hCondRaw
          simpa [st3, decide_eq_true hlt, hwsf] using h'
        have hSkip := sc_stmt_skip p o (F - 5) (by omega) st3
        have hIte := sc_stmt_ite_false p o (F - 4) (by omega) st3 condWs
          thenS (.skip s) (.ex (.normal st3))
          (by
            have h' : runTask p o (F - 4 - 1) (.expr st3 condWs) =
                .ev (.ok (.scalar (.bool false)) st3) := by
              simpa [show F - 4 - 1 = F - 5 by omega] using hCondFalse
            exact h')
          (by
            have h' : runTask p o (F - 4 - 1)
                (.stmt st3 (.skip s)) = .ex (.normal st3) := by
              simpa [show F - 4 - 1 = F - 5 by omega] using hSkip
            exact h')
        have hmodel : skipWsModel pbytes n i0 = i0 :=
          skipWsModel_eq_self_of_ws_false pbytes n i0 hlt hwsf
        have hfinalEq : st3 = final := by
          simp [final, skFinalState, skFinalHeap, st3, skState, hlt, hwsf,
            hmodel, initialState]
        simpa [hfinalEq] using hIte
    · have hCondFalse : runTask p o (F - 5) (.expr st3 condWs) =
          .ev (.ok (.scalar (.bool false)) st3) := by
        have h' := hCondRaw
        simpa [st3, decide_eq_false hlt] using h'
      have hSkip := sc_stmt_skip p o (F - 5) (by omega) st3
      have hIte := sc_stmt_ite_false p o (F - 4) (by omega) st3 condWs
        thenS (.skip s) (.ex (.normal st3))
        (by
          have h' : runTask p o (F - 4 - 1) (.expr st3 condWs) =
              .ev (.ok (.scalar (.bool false)) st3) := by
            simpa [show F - 4 - 1 = F - 5 by omega] using hCondFalse
          exact h')
        (by
          have h' : runTask p o (F - 4 - 1)
              (.stmt st3 (.skip s)) = .ex (.normal st3) := by
            simpa [show F - 4 - 1 = F - 5 by omega] using hSkip
          exact h')
      have hmodel : skipWsModel pbytes n i0 = i0 :=
        skipWsModel_eq_self_of_lt_false pbytes n i0 hlt
      have hfinalEq : st3 = final := by
        simp [final, skFinalState, skFinalHeap, st3, skState, hlt,
          hmodel, initialState]
      simpa [hfinalEq] using hIte
  -- ifS = seq (ite ...) skip
  have hSkipIf : runTask p o (F - 4)
      (.stmt final (.skip s)) = .ex (.normal final) :=
    sc_stmt_skip p o (F - 4) (by omega) final
  have hIfS : runTask p o (F - 3) (.stmt st3 ifS) =
      .ex (.normal final) := by
    have h := sc_stmt_seq p o (F - 3) (by omega) st3
      (.ite s condWs thenS (.skip s)) (.skip s) final (.ex (.normal final))
      (by
        have h' : runTask p o (F - 3 - 1)
            (.stmt st3 (.ite s condWs thenS (.skip s))) =
            .ex (.normal final) := by
          simpa [show F - 3 - 1 = F - 4 by omega, st3] using hIfBody
        exact h')
      (by
        have h' : runTask p o (F - 3 - 1)
            (.stmt final (.skip s)) = .ex (.normal final) := by
          simpa [show F - 3 - 1 = F - 4 by omega] using hSkipIf
        exact h')
    simpa [ifS] using h
  -- wrap the three declarations
  have hDeclI : runTask p o (F - 2) (.stmt st2 declI) =
      .ex (.normal final) := by
    have h := sc_stmt_decl p o (F - 2) (by omega) st2 .var 3 Ty.u64 iE
      ifS (.scalar (.int false 64 i0)) st2 (.ex (.normal final))
      (by
        have h' : runTask p o (F - 2 - 1) (.expr st2 iE) =
            .ev (.ok (.scalar (.int false 64 i0)) st2) := by
          simpa [show F - 2 - 1 = F - 3 by omega, st2] using hIExpr
        exact h')
      (by
        have heq : ({ st2 with
            env := ⟨3, .scalar (.int false 64 i0), .var⟩ :: st2.env } : State) =
            st3 := rfl
        rw [heq]
        have h' : runTask p o (F - 2 - 1) (.stmt st3 ifS) =
            .ex (.normal final) := by
          simpa [show F - 2 - 1 = F - 3 by omega] using hIfS
        exact h')
    simpa [declI] using h
  have hDeclN : runTask p o (F - 1) (.stmt st1 declN) =
      .ex (.normal final) := by
    have h := sc_stmt_decl p o (F - 1) (by omega) st1 .const 2 Ty.u64 nE
      declI (.scalar (.int false 64 n)) st1 (.ex (.normal final))
      (by
        have h' : runTask p o (F - 1 - 1) (.expr st1 nE) =
            .ev (.ok (.scalar (.int false 64 n)) st1) := by
          simpa [show F - 1 - 1 = F - 2 by omega, st1] using hNExpr
        exact h')
      (by
        have heq : ({ st1 with
            env := ⟨2, .scalar (.int false 64 n), .const⟩ :: st1.env } : State) =
            st2 := rfl
        rw [heq]
        have h' : runTask p o (F - 1 - 1) (.stmt st2 declI) =
            .ex (.normal final) := by
          simpa [show F - 1 - 1 = F - 2 by omega] using hDeclI
        exact h')
    simpa [declN] using h
  have hDeclD := sc_stmt_decl p o F (by omega) st0 .const 1 docTy docE
    declN docVal st0 (.ex (.normal final)) hDocExpr
    (by
      have heq : ({ st0 with
          env := ⟨1, docVal, .const⟩ :: st0.env } : State) = st1 := rfl
      rw [heq]
      simpa [st1] using hDeclN)
  simpa [declD, st0] using hDeclD

theorem skipWs_program_wf : skipWsProgram.wf = true := by
  decide

theorem skipWs_program_denotation
    (pbytes : Nat → UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∃ v st, call skipWsProgram ExternOracle.never (skipWsFuel n) 1
        [.singlePtr parserPtr parserTy]
        (parserDocStartState pbytes n i0) = .ok v st ∧
      v = .scalar .unit ∧
      st = { initialState with heap :=
        (if i0 < n ∧
            Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat
          then parserHeapWrite (parserDocHeap pbytes n i0) 0 16
            (skipWsModel pbytes n i0) 8
          else parserDocHeap pbytes n i0) } := by
  let p : Program := skipWsProgram
  let o : ExternOracle := ExternOracle.never
  let F : Nat := skipWsFuel n
  let stCall : State := parserDocStartState pbytes n i0
  let entry : State := skState pbytes n i0 skEntryEnv
  let final : State := skFinalState pbytes n i0
  have hfunc : skipWsProgram.func? 1 = some skipWsFunc := by
    simp [skipWsProgram, isWsFunc, skipWsFunc, Program.func?]
  have hfunc0 : skipWsProgram.func? 0 = some isWsFunc := by
    simp [skipWsProgram, isWsFunc, skipWsFunc, Program.func?]
  have hlayout : skipWsProgram.layout = parserErrorLayout := rfl
  have hbig : n + 512 ≤ F := by
    have h := le_skipWsFuel n 512 (by decide)
    simpa [F] using h
  have hbody := runSkBody p o hlayout hfunc0 pbytes n i0 hn hi
    (F - 2) (by omega)
  have hentryEq : entry =
      { stCall with env := Env.ofParams skipWsFunc.params [.singlePtr parserPtr parserTy], defers := [] } := by
    simp [entry, stCall, parserDocStartState, skState, skEntryEnv,
      selfVal, skipWsFunc, Env.ofParams, initialState]
  have hbody' : runTask p o (F - 2)
      (.stmt { stCall with env := Env.ofParams skipWsFunc.params [.singlePtr parserPtr parserTy], defers := [] }
        skipWsFunc.body) = .ex (.normal final) := by
    have hb : skipWsFunc.body = declD := skipWsFunc_body_eq
    have he : ({ stCall with env := Env.ofParams skipWsFunc.params [.singlePtr parserPtr parserTy], defers := [] } : State) = entry :=
      hentryEq.symm
    rw [hb, he]
    simpa [p, o, entry] using hbody
  have hblock : runTask p o (F - 1)
      (.stmt { stCall with env := Env.ofParams skipWsFunc.params [.singlePtr parserPtr parserTy], defers := [] }
        (Stmt.block skipWsFunc.span skipWsFunc.body)) =
      .ex (.normal final) := by
    have h := sc_stmt_block_normal p o (F - 1) (by omega)
      { stCall with env := Env.ofParams skipWsFunc.params [.singlePtr parserPtr parserTy], defers := [] }
      skipWsFunc.span skipWsFunc.body final hbody' (by simp [final, skFinalState, initialState])
    simpa [final, skFinalState, initialState] using h
  have hlen : ([.singlePtr parserPtr parserTy] : List Val).length =
      skipWsFunc.params.length := rfl
  have hret : skipWsFunc.ret = .unit := rfl
  have hcallTask := sc_call_normal_unit p o F (by omega) 1
    [.singlePtr parserPtr parserTy] stCall skipWsFunc final
    hfunc hlen hret hblock
  have hheap : skFinalHeap pbytes n i0 =
      if i0 < n ∧
          Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat then
        parserHeapWrite (parserDocHeap pbytes n i0) 0 16
          (skipWsModel pbytes n i0) 8
      else parserDocHeap pbytes n i0 := rfl
  have hfinalState : { final with env := stCall.env, defers := stCall.defers } =
      { initialState with heap := skFinalHeap pbytes n i0 } := by
    simp [final, skFinalState, stCall, parserDocStartState, initialState]
  refine ⟨.scalar .unit, { initialState with heap := skFinalHeap pbytes n i0 },
    ?_, rfl, ?_⟩
  · simp only [call]
    have hcallTask' : runTask skipWsProgram ExternOracle.never (skipWsFuel n)
        (.call 1 [.singlePtr parserPtr parserTy]
          (parserDocStartState pbytes n i0)) =
        .run (.ok (.scalar .unit)
          { final with env := stCall.env, defers := stCall.defers }) := by
      simpa [p, o, F, stCall] using hcallTask
    rw [hcallTask']
    simp [TaskRes.asRun, hfinalState]
  · rw [hheap]

end Zjson.Theory.ZigSubset.SourceClosure
