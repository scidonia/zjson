/-
The source denotation of the shipped `sink.hasNoncharByte` slice
(`python/src/zigolean_sink.zig:210-223`): the source encoder produces
`hasNoncharByteProgram` from the exact slice, and the program scans an
initialized byte buffer in 32-byte vector blocks for `0xB7`/`0xBF`, then scans
the remaining tail bytes one at a time.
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

/-! ## Source model -/

/-- The candidate byte test: `0xB7` or `0xBF`. -/
def hovNoncharByte (b : UInt8) : Bool :=
  decide (b.toNat = 0xB7) || decide (b.toNat = 0xBF)

/-- Whether a range of a byte function contains a candidate byte. -/
def hovRangeHit (pbytes : Nat → UInt8) (start len : Nat) : Bool :=
  (List.range len).any fun j => hovNoncharByte (pbytes (start + j))

/-- The source-level result of `hasNoncharByte`: whether any byte in the
document is `0xB7` or `0xBF`. -/
def hasNoncharByteModel (pbytes : Nat → UInt8) (n : Nat) : Bool :=
  hovRangeHit pbytes 0 n

/-! ## Concrete starting state -/

/-- An initialized byte allocation of extent `n`. -/
def hovAlloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n
    bytes := fun j => if j < n then pbytes j else 0
    init := fun j => decide (j < n) }

/-- The `[*]const u8` argument descriptor. -/
def hovPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

/-- The pointer descriptor after adding byte offset `off`. -/
def hovPtrAt (off : Nat) : PtrDesc :=
  { alloc := 0, offset := off, elem := .u8, isConst := true, many := true }

/-- The single-item pointer descriptor after casting to `*align(1) const
@Vector(32, u8)`. -/
def hovVecPtr (off : Nat) : PtrDesc :=
  { alloc := 0, offset := off, elem := .u8, isConst := true, many := false }

/-- The starting heap holding the document allocation at identity 0. -/
def hovHeap (pbytes : Nat → UInt8) (n : Nat) : Heap :=
  Heap.empty.setAlloc 0 (hovAlloc pbytes n)

/-- The starting state for the denotation theorem. -/
def hovStartState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { initialState with heap := hovHeap pbytes n }

/-- The `p` argument value. -/
def hovPVal : Val := .manyPtr hovPtr Ty.u8

/-- The `n` argument value. -/
def hovNVal (n : Nat) : Val := .scalar (.int false 64 n)

/-- The parameter environment of `hasNoncharByte`. -/
private def hovParams (n : Nat) : Env :=
  [⟨0, hovPVal, .const⟩, ⟨1, hovNVal n, .const⟩]

/-- The loop environment with the mutable index `i` and any bindings left by
loop-body declarations prepended in `extra`. -/
private def hovEnv (n : Nat) (extra : Env) (i : Nat) : Env :=
  extra ++ ⟨2, .scalar (.int false 64 i), .var⟩ :: hovParams n

/-- The loop state with index `i` and accumulated declarations `extra`. -/
private def hovState (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) : State :=
  { initialState with heap := hovHeap pbytes n, env := hovEnv n extra i }

private def hovExtraOk (extra : Env) : Prop :=
  Env.lookup extra 0 = none ∧ Env.lookup extra 1 = none ∧
    Env.lookup extra 2 = none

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

private theorem hovExtraOk_cons {id : LocalId} {v : Val} {m : Mutability}
    {extra : Env} (h : hovExtraOk extra)
    (h0 : id ≠ 0) (h1 : id ≠ 1) (h2 : id ≠ 2) :
    hovExtraOk (⟨id, v, m⟩ :: extra) := by
  obtain ⟨h0', h1', h2'⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [Env.lookup, *]

private theorem hovEnv_lookup0 (n : Nat) (extra : Env) (i : Nat)
    (h : hovExtraOk extra) :
    Env.lookup (hovEnv n extra i) 0 = some ⟨0, hovPVal, .const⟩ := by
  obtain ⟨h0, _, _⟩ := h
  simp [hovEnv, lookup_append, h0, hovParams, Env.lookup]

private theorem hovEnv_lookup1 (n : Nat) (extra : Env) (i : Nat)
    (h : hovExtraOk extra) :
    Env.lookup (hovEnv n extra i) 1 = some ⟨1, hovNVal n, .const⟩ := by
  obtain ⟨_, h1, _⟩ := h
  simp [hovEnv, lookup_append, h1, hovParams, Env.lookup]

private theorem hovEnv_lookup2 (n : Nat) (extra : Env) (i : Nat)
    (h : hovExtraOk extra) :
    Env.lookup (hovEnv n extra i) 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
  obtain ⟨_, _, h2⟩ := h
  simp [hovEnv, lookup_append, h2, hovParams, Env.lookup]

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

private theorem hovEnv_assign (n : Nat) (extra : Env) (i j : Nat)
    (h : hovExtraOk extra) :
    Env.assign? (hovEnv n extra i) 2 (.scalar (.int false 64 j)) =
      .ok (hovEnv n extra j) := by
  obtain ⟨_, _, h2⟩ := h
  have hbase :
      Env.assign? (hovEnv n extra i) 2
          (.scalar (.int false 64 j)) =
        match Env.assign?
            (⟨2, .scalar (.int false 64 i), .var⟩ :: hovParams n) 2
            (.scalar (.int false 64 j)) with
        | .ok b' => .ok (extra ++ b')
        | .error e => .error e := by
    unfold hovEnv
    exact env_assign_append extra
      (⟨2, .scalar (.int false 64 i), .var⟩ :: hovParams n) 2
      (.scalar (.int false 64 j)) h2
  rw [hbase]
  simp [hovParams, Env.assign?, hovEnv]

/-! ## Pure expression evaluation -/

private def hovExprDepth : Expr → Nat
  | .binop _ _ _ a b => 1 + max (hovExprDepth a) (hovExprDepth b)
  | .cast _ _ _ a => 1 + hovExprDepth a
  | .index _ _ a b => 1 + max (hovExprDepth a) (hovExprDepth b)
  | .deref _ _ a => 1 + hovExprDepth a
  | .builtin _ _ _ args =>
      2 + args.foldr (fun a acc => max (hovExprDepth a) acc) 0
  | _ => 1

private def evalHovExpr (p : Program) (st : State) :
    Expr → Option (Val × State)
  | .unitLit _ => some (.scalar .unit, st)
  | .boolLit _ b => some (.scalar (.bool b), st)
  | .intLit _ t n => (Val.ofIntAt? t n).map (fun v => (v, st))
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some (b.val, st)
      | none => none
  | .binop _ _ op a b =>
      match evalHovExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalHovExpr p st1 b with
          | none => none
          | some (vb, st2) =>
              match evalBin op va vb with
              | .ok v => some (v, st2)
              | .error _ => none
  | .cast _ k t a =>
      match evalHovExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalCast k t va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .index _ _ base idx =>
      match evalHovExpr p st base with
      | none => none
      | some (vb, st1) =>
          match evalHovExpr p st1 idx with
          | none => none
          | some (vi, st2) =>
              match evalIndex st2.heap vb vi with
              | .ok v => some (v, st2)
              | .error _ => none
  | .deref _ _ a =>
      match evalHovExpr p st a with
      | none => none
      | some (va, st1) =>
          match va with
          | .singlePtr d elem =>
              match PtrOps.readElem? d elem st1.heap with
              | .ok v => some (v, st1)
              | .error _ => none
          | .manyPtr d elem =>
              match PtrOps.readElem? d elem st1.heap with
              | .ok v => some (v, st1)
              | .error _ => none
          | _ => none
  | .builtin _ ty b args =>
      match b, args with
      | .splat, [a] =>
          match evalHovExpr p st a with
          | none => none
          | some (va, st1) =>
              match ty with
              | .vector n elem =>
                  if va.hasTy elem then
                    some (.vector elem (List.replicate n va), st1)
                  else none
              | _ => none
      | _, _ => none
  | _ => none

private def evalHovExpr_state_aux (p : Program) (e : Expr) :
    ∀ (st : State) (v : Val) (st' : State),
      evalHovExpr p st e = some (v, st') → st' = st :=
  match e with
  | .unitLit _ => by
      intro st v st' h
      simp only [evalHovExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .boolLit _ _ => by
      intro st v st' h
      simp only [evalHovExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .intLit _ t n => by
      intro st v st' h
      simp only [evalHovExpr] at h
      cases hv : Val.ofIntAt? t n with
      | none => simp [hv] at h
      | some x =>
          simp only [hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .local _ x _ => by
      intro st v st' h
      simp only [evalHovExpr] at h
      cases hl : Env.lookup st.env x with
      | none => simp [hl] at h
      | some b =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .binop _ _ op a b => by
      intro st v st' h
      simp only [evalHovExpr] at h
      cases ha : evalHovExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hb : evalHovExpr p st1 b with
          | none => simp [hb] at h
          | some rb =>
              obtain ⟨vb, st2⟩ := rb
              simp only [hb] at h
              cases ho : evalBin op va vb with
              | error f => simp [ho] at h
              | ok v0 =>
                  simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalHovExpr_state_aux p b st1 vb st2 hb).trans
                    (evalHovExpr_state_aux p a st va st1 ha)
  | .cast _ k t a => by
      intro st v st' h
      simp only [evalHovExpr] at h
      cases ha : evalHovExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hc : evalCast k t va with
          | error f => simp [hc] at h
          | ok v0 =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalHovExpr_state_aux p a st va st1 ha
  | .index _ _ base idx => by
      intro st v st' h
      simp only [evalHovExpr] at h
      cases hbase : evalHovExpr p st base with
      | none => simp [hbase] at h
      | some rb =>
          obtain ⟨vb, st1⟩ := rb
          simp only [hbase] at h
          cases hidx : evalHovExpr p st1 idx with
          | none => simp [hidx] at h
          | some ri =>
              obtain ⟨vi, st2⟩ := ri
              simp only [hidx] at h
              cases hev : evalIndex st2.heap vb vi with
              | error f => simp [hev] at h
              | ok v0 =>
                  simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalHovExpr_state_aux p idx st1 vi st2 hidx).trans
                    (evalHovExpr_state_aux p base st vb st1 hbase)
  | .deref _ _ a => by
      intro st v st' h
      simp only [evalHovExpr] at h
      cases ha : evalHovExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases va with
          | singlePtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalHovExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalHovExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalHovExpr_state_aux p a st (.singlePtr d elem) st1 ha
          | manyPtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalHovExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalHovExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalHovExpr_state_aux p a st (.manyPtr d elem) st1 ha
          | _ => simp [evalHovExpr, ha] at h
  | .builtin _ ty b args => by
      intro st v st' h
      cases b with
      | splat =>
          cases args with
          | nil => simp [evalHovExpr] at h
          | cons arg rest =>
              cases rest with
              | cons _ _ => simp [evalHovExpr] at h
              | nil =>
                  simp only [evalHovExpr] at h
                  cases ha : evalHovExpr p st arg with
                  | none => simp [ha] at h
                  | some ra =>
                      obtain ⟨va, st1⟩ := ra
                      simp only [ha] at h
                      cases ty with
                      | vector n elem =>
                          by_cases hty : va.hasTy elem = true
                          · simp only [evalHovExpr, ha, hty, if_true,
                              Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨_, rfl⟩ := h
                            exact evalHovExpr_state_aux p arg st va st1 ha
                          · have hty' : va.hasTy elem = false := by
                              cases hh : va.hasTy elem <;> simp_all
                            simp [evalHovExpr, ha, hty'] at h
                      | _ => simp [evalHovExpr, ha] at h
      | _ => simp [evalHovExpr] at h
  | .f64Lit _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .strLit _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .errLit _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .nullLit _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .undefinedLit _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .unop _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .len _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .subslice _ _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .field _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .unwrapOpt _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .orelseE _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .catchE _ _ _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .tryE _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .switchE _ _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .ifE _ _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .call _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .callExtern _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .callIndirect _ _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .typeRef _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .structLit _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .arrayLit _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .addrOf _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .comptimeConst _ _ _ => by intro st v st' h; simp [evalHovExpr] at h
  | .tableConst _ _ _ => by intro st v st' h; simp [evalHovExpr] at h

private theorem evalHovExpr_state (p : Program) (st st' : State) (e : Expr) (v : Val)
    (h : evalHovExpr p st e = some (v, st')) : st' = st :=
  evalHovExpr_state_aux p e st v st' h

private theorem runTask_expr_eval (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val) (st' : State),
      hovExprDepth e ≤ fuel →
      evalHovExpr p st e = some (v, st') →
      runTask p o fuel (.expr st e) = .ev (.ok v st') := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind F ih =>
      intro e st v st' hd he
      cases F with
      | zero =>
          have hpos : 0 < hovExprDepth e := by
            cases e <;> simp [hovExprDepth] <;> omega
          omega
      | succ K =>
          cases e with
          | unitLit s =>
              simp only [evalHovExpr, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
          | boolLit s b =>
              simp only [evalHovExpr, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
          | intLit s t n =>
              simp only [evalHovExpr] at he
              cases hv : Val.ofIntAt? t n with
              | none => simp [hv] at he
              | some x =>
                  simp only [hv, Option.map_some, Option.some.injEq,
                    Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  rw [runTask.eq_def]
                  simp [hv]
          | «local» s x t =>
              simp only [evalHovExpr] at he
              cases hl : Env.lookup st.env x with
              | none => simp [hl] at he
              | some b =>
                  simp only [hl, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  rw [runTask.eq_def]
                  simp [hl]
          | binop s ty op a b =>
              simp only [hovExprDepth] at hd
              have hmax : max (hovExprDepth a) (hovExprDepth b) ≤ K := by omega
              have hda : hovExprDepth a ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdb : hovExprDepth b ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalHovExpr] at he
              cases ha : evalHovExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases hb : evalHovExpr p st1 b with
                  | none => simp [hb] at he
                  | some rb =>
                      obtain ⟨vb, st2⟩ := rb
                      simp only [hb] at he
                      cases ho : evalBin op va vb with
                      | error f => simp [ho] at he
                      | ok v0 =>
                          simp only [ho, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hst1 : st1 = st := evalHovExpr_state p st st1 a va ha
                          have hst2 : st2 = st1 := evalHovExpr_state p st1 st2 b vb hb
                          subst st1
                          subst st2
                          have hRa := ih K (Nat.lt_succ_self K) a st va st hda ha
                          have hRb := ih K (Nat.lt_succ_self K) b st vb st hdb hb
                          exact runTask_expr_binop p o K st s ty op a b va vb v0
                            hRa hRb ho
          | cast s k t a =>
              simp only [hovExprDepth] at hd
              have hda : hovExprDepth a ≤ K := by omega
              simp only [evalHovExpr] at he
              cases ha : evalHovExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases hc : evalCast k t va with
                  | error f => simp [hc] at he
                  | ok v0 =>
                      simp only [hc, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRa := ih K (Nat.lt_succ_self K) a st va st1 hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, hc]
          | index s ty base idx =>
              simp only [hovExprDepth] at hd
              have hmax : max (hovExprDepth base) (hovExprDepth idx) ≤ K := by omega
              have hdb : hovExprDepth base ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdi : hovExprDepth idx ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalHovExpr] at he
              cases hb : evalHovExpr p st base with
              | none => simp [hb] at he
              | some rb =>
                  obtain ⟨vb, st1⟩ := rb
                  simp only [hb] at he
                  cases hi : evalHovExpr p st1 idx with
                  | none => simp [hi] at he
                  | some ri =>
                      obtain ⟨vi, st2⟩ := ri
                      simp only [hi] at he
                      cases hev : evalIndex st2.heap vb vi with
                      | error f => simp [hev] at he
                      | ok v0 =>
                          simp only [hev, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hRb := ih K (Nat.lt_succ_self K) base st vb st1 hdb hb
                          have hRi := ih K (Nat.lt_succ_self K) idx st1 vi st2 hdi hi
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRb, hRi, hev]
          | deref s ty a =>
              simp only [hovExprDepth] at hd
              have hda : hovExprDepth a ≤ K := by omega
              simp only [evalHovExpr] at he
              cases ha : evalHovExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases va with
                  | singlePtr d elem =>
                      cases hr : PtrOps.readElem? d elem st1.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.singlePtr d elem) st1 hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr,
                            liftAccessExcept]
                  | manyPtr d elem =>
                      cases hr : PtrOps.readElem? d elem st1.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.manyPtr d elem) st1 hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr,
                            liftAccessExcept]
                  | _ => simp at he
          | builtin s ty b args =>
              cases b with
              | splat =>
                  cases args with
                  | nil => simp [evalHovExpr] at he
                  | cons a rest =>
                      cases rest with
                      | nil =>
                          simp [evalHovExpr] at he
                          cases K with
                          | zero =>
                              simp [hovExprDepth] at hd
                              omega
                          | succ K' =>
                              have hda : hovExprDepth a ≤ K' := by
                                simp [hovExprDepth] at hd
                                omega
                              cases ha : evalHovExpr p st a with
                              | none => simp [ha] at he
                              | some ra =>
                                  obtain ⟨va, st1⟩ := ra
                                  simp only [ha] at he
                                  cases ty with
                                  | vector n elem =>
                                      by_cases hty : va.hasTy elem = true
                                      · simp only [hty, if_true,
                                          Option.some.injEq,
                                          Prod.mk.injEq] at he
                                        obtain ⟨rfl, rfl⟩ := he
                                        have hrun := ih K' (by omega) a st va st1
                                          hda ha
                                        have hs := runTask_expr_splat p o K' st s
                                          n elem a va st1 hrun hty
                                        simpa [Nat.add_assoc] using hs
                                      · simp [hty] at he
                                  | _ => simp at he
                      | cons _ _ => simp [evalHovExpr] at he
              | sizeOf => simp [evalHovExpr] at he
              | offsetOf => simp [evalHovExpr] at he
              | memset => simp [evalHovExpr] at he
              | memcpy => simp [evalHovExpr] at he
              | sliceToEnd => simp [evalHovExpr] at he
              | fieldSlice _ => simp [evalHovExpr] at he
              | max => simp [evalHovExpr] at he
              | min => simp [evalHovExpr] at he
              | ctz => simp [evalHovExpr] at he
              | clz => simp [evalHovExpr] at he
              | intFromBool => simp [evalHovExpr] at he
              | reduceOr => simp [evalHovExpr] at he
              | memOrder => simp [evalHovExpr] at he
              | atomicLoad _ => simp [evalHovExpr] at he
              | atomicStore _ => simp [evalHovExpr] at he
              | parseIntI32 => simp [evalHovExpr] at he
          | f64Lit s bits => simp [evalHovExpr] at he
          | strLit s str => simp [evalHovExpr] at he
          | errLit s t n => simp [evalHovExpr] at he
          | nullLit s t => simp [evalHovExpr] at he
          | undefinedLit s t => simp [evalHovExpr] at he
          | unop s t op a => simp [evalHovExpr] at he
          | len s a => simp [evalHovExpr] at he
          | subslice s t a lo hi => simp [evalHovExpr] at he
          | field s t a name => simp [evalHovExpr] at he
          | unwrapOpt s t a => simp [evalHovExpr] at he
          | orelseE s t a d => simp [evalHovExpr] at he
          | catchE s t errs a x d => simp [evalHovExpr] at he
          | tryE s t errs a => simp [evalHovExpr] at he
          | switchE s t scrut arms dflt => simp [evalHovExpr] at he
          | call s fid t args => simp [evalHovExpr] at he
          | callExtern s fid t args => simp [evalHovExpr] at he
          | callIndirect s t callee args => simp [evalHovExpr] at he
          | typeRef s ref => simp [evalHovExpr] at he
          | structLit s t fields => simp [evalHovExpr] at he
          | arrayLit s t elems => simp [evalHovExpr] at he
          | addrOf s t a => simp [evalHovExpr] at he
          | comptimeConst s t name => simp [evalHovExpr] at he
          | tableConst s t name => simp [evalHovExpr] at he
          | ifE s t cond thenE elseE => simp [evalHovExpr] at he

private theorem runTask_expr_eval' (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (e : Expr) (v : Val)
    (hf : hovExprDepth e ≤ fuel)
    (he : evalHovExpr p st e = some (v, st)) :
    runTask p o fuel (.expr st e) = .ev (.ok v st) :=
  runTask_expr_eval p o fuel e st v st hf he

/-! ## List and vector helpers -/

private theorem replicate_eq_map_range_val (n : Nat) (a : Val) :
    List.replicate n a = (List.range n).map (fun _ => a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.replicate_succ, ih]

private theorem zip_map_range (n : Nat) (f g : Nat → Val) :
    ((List.range n).map f).zip ((List.range n).map g) =
      (List.range n).map (fun i => (f i, g i)) := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def,
        ih (fun i => f (Nat.succ i)) (fun i => g (Nat.succ i))]

private theorem zip_map_range_replicate (n : Nat) (f : Nat → Val) (a : Val) :
    ((List.range n).map f).zip (List.replicate n a) =
      (List.range n).map (fun i => (f i, a)) := by
  rw [replicate_eq_map_range_val]
  exact zip_map_range n f (fun _ => a)

private theorem mapM_range_map (n : Nat) (q : Nat → Val × Val)
    (h : Val × Val → Option Val) (out : Nat → Val)
    (hh : ∀ i < n, h (q i) = some (out i)) :
    ((List.range n).map q).mapM h = some ((List.range n).map out) := by
  induction n generalizing q out with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      rw [List.map_cons]
      have htailMap : ((List.range k).map Nat.succ).map q =
          (List.range k).map (fun i => q (Nat.succ i)) := by
        rw [List.map_map]
        rfl
      rw [htailMap]
      have h0 := hh 0 (by omega)
      have htail : ∀ i < k,
          h (q (Nat.succ i)) = some (out (Nat.succ i)) := by
        intro i hi
        exact hh (Nat.succ i) (by omega)
      have ih' := ih (fun i => q (Nat.succ i))
        (fun i => out (Nat.succ i)) htail
      simp only [List.mapM_cons, List.map_cons, h0, ih', Option.bind_some]
      simp

private theorem vectorLaneMap2_bitOr_bool (n : Nat) (f g : Nat → Bool) :
    vectorLaneMap2 (vectorBitLane .bitOr)
      ((List.range n).map fun i => Val.scalar (.bool (f i)))
      ((List.range n).map fun i => Val.scalar (.bool (g i))) =
    some ((List.range n).map fun i => Val.scalar (.bool (f i || g i))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.bool (f i))).length =
      ((List.range n).map fun i => Val.scalar (.bool (g i))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range n (fun i => Val.scalar (.bool (f i)))
    (fun i => Val.scalar (.bool (g i)))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.bool (f i)), Val.scalar (.bool (g i))))
    (fun p => vectorBitLane .bitOr p.1 p.2)
    (fun i => Val.scalar (.bool (f i || g i)))
  intro i hi
  simp [vectorBitLane]

private theorem vectorLaneMap2_ge_u8 (n : Nat) (g : Nat → Nat) (c : Nat) :
    vectorLaneMap2 (vectorCmpLane .ge)
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i)))
      (List.replicate n (Val.scalar (.int false 8 c))) =
    some ((List.range n).map fun i => Val.scalar (.bool (decide (c ≤ g i)))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))).length =
      (List.replicate n (Val.scalar (.int false 8 c))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range_replicate n (fun i => Val.scalar (.int false 8 (g i)))
    (Val.scalar (.int false 8 c))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.int false 8 (g i)), Val.scalar (.int false 8 c)))
    (fun p => vectorCmpLane .ge p.1 p.2)
    (fun i => Val.scalar (.bool (decide (c ≤ g i))))
  intro i hi
  simp [vectorCmpLane, Val.asNat?]

private theorem vectorLaneMap2_le_u8 (n : Nat) (g : Nat → Nat) (c : Nat) :
    vectorLaneMap2 (vectorCmpLane .le)
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i)))
      (List.replicate n (Val.scalar (.int false 8 c))) =
    some ((List.range n).map fun i => Val.scalar (.bool (decide (g i ≤ c)))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))).length =
      (List.replicate n (Val.scalar (.int false 8 c))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range_replicate n (fun i => Val.scalar (.int false 8 (g i)))
    (Val.scalar (.int false 8 c))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.int false 8 (g i)), Val.scalar (.int false 8 c)))
    (fun p => vectorCmpLane .le p.1 p.2)
    (fun i => Val.scalar (.bool (decide (g i ≤ c))))
  intro i hi
  simp [vectorCmpLane, Val.asNat?]

private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true :=
      Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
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

private theorem vectorLaneMap2_eq_u8 (n : Nat) (g : Nat → Nat) (c : Nat) :
    (((List.range n).map fun i => Val.scalar (.int false 8 (g i))).zip
        (List.replicate n (Val.scalar (.int false 8 c)))).map
        (fun p => Val.scalar (.bool (p.1 == p.2))) =
    (List.range n).map fun i => Val.scalar (.bool (decide (g i = c))) := by
  rw [zip_map_range_replicate, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [Function.comp_def, val_int_eq_decide]

private theorem vectorBoolNatAux_range_bool (offset n : Nat) (f : Nat → Bool) :
    vectorBoolNatAux offset
        ((List.range n).map (fun i => Val.scalar (.bool (f i)))) =
      some (((List.range n).map
        fun i => if f i then 2 ^ (offset + i) else 0).sum) := by
  induction n generalizing offset f with
  | zero => simp [vectorBoolNatAux]
  | succ k ih =>
      have hmapL :
          ((List.range (k + 1)).map (fun i => Val.scalar (.bool (f i)))) =
          Val.scalar (.bool (f 0)) ::
            ((List.range k).map fun i => Val.scalar (.bool (f (i + 1)))) := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hsumR :
          ((List.range (k + 1)).map
            (fun i => if f i then 2 ^ (offset + i) else 0)).sum =
          (if f 0 then 2 ^ offset else 0) +
            ((List.range k).map
              (fun i => if f (i + 1) then 2 ^ (offset + (i + 1)) else 0)).sum := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hih := ih (offset + 1) (fun i => f (i + 1))
      have htailEq :
          ((List.range k).map
            (fun i => if f (i + 1) then 2 ^ (offset + (i + 1)) else 0)) =
          ((List.range k).map
            (fun i => if f (i + 1) then 2 ^ (offset + 1 + i) else 0)) := by
        apply List.map_congr_left
        intro i hi
        have hp : offset + (i + 1) = offset + 1 + i := by omega
        rw [hp]
      rw [hmapL, hsumR]
      simp only [vectorBoolNatAux]
      rw [hih]
      cases f 0 <;> simp [htailEq]

private theorem hovRangeHit_false_iff (pbytes : Nat → UInt8) (off len : Nat) :
    hovRangeHit pbytes off len = false ↔
      ∀ j < len, hovNoncharByte (pbytes (off + j)) = false := by
  unfold hovRangeHit
  constructor
  · intro h j hj
    cases hb : hovNoncharByte (pbytes (off + j))
    · rfl
    · exfalso
      have htrue : (List.range len).any
          (fun j => hovNoncharByte (pbytes (off + j))) = true :=
        List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, hb⟩
      rw [h] at htrue
      exact Bool.noConfusion htrue
  · intro h
    cases hb : (List.range len).any
        (fun j => hovNoncharByte (pbytes (off + j))) with
    | false => rfl
    | true =>
        obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp hb
        have hj' : j < len := List.mem_range.mp hj
        have := h j hj'
        rw [hp] at this
        exact Bool.noConfusion this

/-! ## Pointer and vector load facts -/

private def hovLanes (pbytes : Nat → UInt8) (off : Nat) : List Val :=
  (List.range 32).map fun j =>
    .scalar (.int false 8 (pbytes (off + j)).toNat)

private theorem hovHeap_lookup (pbytes : Nat → UInt8) (n : Nat) :
    (hovHeap pbytes n).lookup 0 = some (hovAlloc pbytes n) := by
  simp [hovHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem hovReadByte (pbytes : Nat → UInt8) (n : Nat) (off k : Nat)
    (hk : off + k < n) :
    Ptr.read? (hovVecPtr off) (hovHeap pbytes n) k =
      .ok (pbytes (off + k)).toNat := by
  have hlook := hovHeap_lookup pbytes n
  have hun : Ptr.uninit? (hovAlloc pbytes n) (off + k) 1 = none := by
    have hlt : off + k < n := hk
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, hovAlloc, hlt]
  have hfault : Ptr.readFault? (hovVecPtr off) (hovHeap pbytes n) k = none := by
    unfold Ptr.readFault?
    simp only [hovVecPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one]
    have hb : decide (off + k + 1 ≤ (hovAlloc pbytes n).extent) = true := by
      have hle : off + k + 1 ≤ n := by omega
      simp [hovAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (hovAlloc pbytes n) (off + k) 1 =
      (pbytes (off + k)).toNat := by
    have hlt : off + k < n := hk
    simp [Ptr.bytesNat, hovAlloc, hlt]
  have hread : Ptr.read? (hovVecPtr off) (hovHeap pbytes n) k =
      .ok (pbytes (off + k)).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, hovVecPtr, hbytes]
  exact hread

private theorem readVecU8Aux_spec (pbytes : Nat → UInt8) (n off lanes : Nat)
    (hbound : off + lanes ≤ n) :
    ∀ k, k ≤ lanes →
      PtrOps.readVecU8Aux (hovVecPtr off) (hovHeap pbytes n) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
  have key : ∀ d k, d = lanes - k → k ≤ lanes →
      PtrOps.readVecU8Aux (hovVecPtr off) (hovHeap pbytes n) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
    intro d
    induction d with
    | zero =>
        intro k hd hk
        have hnot : ¬ k < lanes := by omega
        have hzero : lanes - k = 0 := by omega
        rw [PtrOps.readVecU8Aux.eq_def]
        simp [hnot, hzero]
    | succ d ih =>
        intro k hd hk
        have hklt : k < lanes := by omega
        have hk' : k + 1 ≤ lanes := by omega
        have hd' : d = lanes - (k + 1) := by omega
        rw [PtrOps.readVecU8Aux.eq_def]
        simp only [if_pos hklt]
        rw [hovReadByte pbytes n off k]
        · simp only [Except.ok.injEq]
          rw [ih (k + 1) hd' hk']
          simp only [Except.ok.injEq]
          rw [show lanes - k = (lanes - (k + 1)) + 1 by omega,
            List.range_succ_eq_map]
          simp only [List.map_cons]
          have hhead :
              Val.scalar (.int false 8 (pbytes (off + k)).toNat) =
                Val.scalar (.int false 8 (pbytes (off + k + 0)).toNat) := by
            simp
          rw [hhead]
          congr 1
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro j hj
          have hidx : off + k + (Nat.succ j) = off + (k + 1) + j := by omega
          rw [hidx]
        · omega
  intro k hk
  exact key (lanes - k) k rfl hk

private theorem hovReadVec (pbytes : Nat → UInt8) (n off : Nat)
    (hbound : off + 32 ≤ n) :
    PtrOps.readVec? (hovVecPtr off) 32 Ty.u8 (hovHeap pbytes n) =
      .ok (.vector Ty.u8 (hovLanes pbytes off)) := by
  simp only [PtrOps.readVec?]
  have hbp : ({ hovVecPtr off with elem := Zjson.Core.Ty.u8 } : PtrDesc) =
      hovVecPtr off := rfl
  rw [hbp, readVecU8Aux_spec pbytes n off 32 hbound 0 (by omega)]
  simp [hovLanes]

/-! ## Program pieces and named expressions -/

private def hovEWhile1 : Stmt :=
  .while s100
    (.binop s100 .bool .le
      (.binop s100 Ty.u64 .add (.local s100 2 Ty.u64) (.intLit s100 Ty.u64 32))
      (.local s100 1 Ty.u64))
    none
    (.seq s100
      (.decl s100 .const 3 (.vector 32 Ty.u8)
        (.deref s100 (.vector 32 Ty.u8)
          (.cast s100 .ascribe (.ptr true (.vector 32 Ty.u8))
            (.cast s100 .ptrCast (.ptr true (.vector 32 Ty.u8))
              (.binop s100 (.manyPtr true Ty.u8) .add
                (.local s100 0 (.manyPtr true Ty.u8))
                (.cast s100 .ascribe Ty.usize
                  (.cast s100 .intCast Ty.usize
                    (.local s100 2 Ty.u64)))))))
        (.decl s100 .const 4 (.vector 32 .bool)
          (.binop s100 (.vector 32 .bool) .bitOr
            (.binop s100 (.vector 32 .bool) .eq
              (.local s100 3 (.vector 32 Ty.u8))
              (.cast s100 .ascribe (.vector 32 Ty.u8)
                (.builtin s100 (.vector 32 Ty.u8) .splat
                  [.intLit s100 Ty.u8 0xB7])))
            (.binop s100 (.vector 32 .bool) .eq
              (.local s100 3 (.vector 32 Ty.u8))
              (.cast s100 .ascribe (.vector 32 Ty.u8)
                (.builtin s100 (.vector 32 Ty.u8) .splat
                  [.intLit s100 Ty.u8 0xBF]))))
          (.decl s100 .const 5 Ty.u32
            (.cast s100 .bitCast Ty.u32
              (.local s100 4 (.vector 32 .bool)))
            (.seq s100
              (.ite s100
                (.binop s100 .bool .ne
                  (.local s100 5 Ty.u32) (.intLit s100 Ty.u32 0))
                (.ret s100 (.boolLit s100 true))
                (.skip s100))
              (.skip s100)))))
      (.seq s100
        (.assign s100 2
          (.binop s100 Ty.u64 .add
            (.local s100 2 Ty.u64) (.intLit s100 Ty.u64 32)))
        (.skip s100)))

private def hovEWhile2 : Stmt :=
  .while s100
    (.binop s100 .bool .lt
      (.local s100 2 Ty.u64) (.local s100 1 Ty.u64))
    none
    (.seq s100
      (.seq s100
        (.ite s100
          (.binop s100 .bool .or
            (.binop s100 .bool .eq
              (.index s100 Ty.u8
                (.local s100 0 (.manyPtr true Ty.u8))
                (.cast s100 .intCast Ty.usize (.local s100 2 Ty.u64)))
              (.intLit s100 Ty.u8 0xB7))
            (.binop s100 .bool .eq
              (.index s100 Ty.u8
                (.local s100 0 (.manyPtr true Ty.u8))
                (.cast s100 .intCast Ty.usize (.local s100 2 Ty.u64)))
              (.intLit s100 Ty.u8 0xBF)))
          (.ret s100 (.boolLit s100 true))
          (.skip s100))
        (.skip s100))
      (.seq s100
        (.assign s100 2
          (.binop s100 Ty.u64 .add
            (.local s100 2 Ty.u64) (.intLit s100 Ty.u64 1)))
        (.skip s100)))

private def hovEBody : Stmt :=
  .decl s100 .var 2 Ty.u64 (.intLit s100 Ty.u64 0)
    (.seq s100 hovEWhile1
      (.seq s100 hovEWhile2 (.ret s100 (.boolLit s100 false))))

private theorem hovBody_eq : hasNoncharByteFunc.body = hovEBody := rfl

/-! ## Small evaluation lemmas -/

private theorem evalCast_intCast_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi]

private theorem evalCast_ascribe_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .ascribe Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Ty.usize, hi]

private theorem evalCast_ascribe_u64_u64 (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Ty.u64, hi]

private theorem evalCast_ascribe_u32_u32 (i : Nat) (hi : i < 2 ^ 32) :
    evalCast .ascribe Ty.u32 (.scalar (.int false 32 i)) =
      .ok (.scalar (.int false 32 i)) := by
  simp [evalCast, Ty.u32, hi]

private theorem evalCast_ascribe_u8_u8 (i : Nat) (hi : i < 2 ^ 8) :
    evalCast .ascribe Ty.u8 (.scalar (.int false 8 i)) =
      .ok (.scalar (.int false 8 i)) := by
  simp [evalCast, Ty.u8, hi]

private theorem evalCast_ptrCast_vec32 (i : Nat) :
    evalCast .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.manyPtr (hovPtrAt i) Ty.u8) =
      .ok (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8)) := by
  simp [evalCast, Ty.toCoreTy?, hovPtrAt, hovVecPtr]

private theorem evalCast_ascribe_vec32Ptr (i : Nat) :
    evalCast .ascribe (.ptr true (.vector 32 Ty.u8))
        (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8)) =
      .ok (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8)) := by
  have hty : (Ty.vector 32 Ty.u8 == Ty.vector 32 Ty.u8) = true :=
    ty_beq_self (.vector 32 Ty.u8)
  simp [evalCast, hovVecPtr, hty]

private theorem vec32_beq (xs : List Val) :
    (Ty.vector xs.length Ty.u8 == Ty.vector 32 Ty.u8) =
      decide (xs.length = 32) := by
  by_cases h : xs.length = 32
  · rw [h]
    simp [ty_beq_self]
  · have hfalse : (Ty.vector xs.length Ty.u8 == Ty.vector 32 Ty.u8) = false := by
      cases hb : (Ty.vector xs.length Ty.u8 == Ty.vector 32 Ty.u8) with
      | false => rfl
      | true =>
          have hpair := (Ty.vector_eq_iff xs.length 32 Ty.u8 Ty.u8).mp hb
          exact absurd hpair.1 h
    rw [hfalse, decide_eq_false h]

private theorem evalCast_ascribe_vec32 (xs : List Val) :
    evalCast .ascribe (.vector 32 Ty.u8) (.vector Ty.u8 xs) =
      if xs.length = 32 then .ok (.vector Ty.u8 xs) else .error .typeMismatch := by
  by_cases h : xs.length = 32
  · simpa [evalCast, Val.hasTy, Val.ty?, h, ty_beq_self] using
      (show evalCast .ascribe (.vector 32 Ty.u8) (.vector Ty.u8 xs) =
        .ok (.vector Ty.u8 xs) from by
          simp [evalCast, Val.hasTy, Val.ty?, h, ty_beq_self])
  · have hfalse : (Ty.vector xs.length Ty.u8 == Ty.vector 32 Ty.u8) = false := by
      cases hb : (Ty.vector xs.length Ty.u8 == Ty.vector 32 Ty.u8) with
      | false => rfl
      | true =>
          have hpair := (Ty.vector_eq_iff xs.length 32 Ty.u8 Ty.u8).mp hb
          exact absurd hpair.1 h
    simp [evalCast, Val.hasTy, Val.ty?, h, hfalse]

private theorem evalCast_ascribe_vecSelf (xs : List Val) (hxs : xs.length = 32) :
    evalCast .ascribe (.vector 32 Ty.u8) (.vector Ty.u8 xs) =
      .ok (.vector Ty.u8 xs) := by
  simp [evalCast_ascribe_vec32, hxs]

private theorem evalBin_add_ptr_many (d : PtrDesc) (e : Ty) (n : Nat)
    (he : e.elemAddOK = true) (hs : e.byteSize? = some d.elem.bytes) :
    evalBin .add (.manyPtr d e) (.scalar (.int false 64 n)) =
      match PtrOps.add? d n with
      | some d' => .ok (.manyPtr d' e)
      | none => .error .overflow := by
  unfold evalBin
  simp [he, hs]
  cases h : PtrOps.add? d n <;> rfl

private theorem add_hovPtr (i : Nat) (hi : i < 2 ^ 64) :
    PtrOps.add? hovPtr i = some (hovPtrAt i) := by
  have hle : i ≤ Zjson.Core.SliceDesc.maxUsize := by
    have hm : Zjson.Core.SliceDesc.maxUsize = 2 ^ 64 - 1 := rfl
    rw [hm]
    omega
  simp [PtrOps.add?, hovPtr, hovPtrAt, hle]

private theorem evalBin_eq_u8 (a b : Nat) :
    evalBin .eq (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

private theorem evalBin_ne_u8 (a b : Nat) :
    evalBin .ne (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]

private theorem evalBin_lt_u64 (a b : Nat) :
    evalBin .lt (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_le_u64 (a b : Nat) :
    evalBin .le (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (a ≤ b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalBin_ne_u32 (a b : Nat) :
    evalBin .ne (.scalar (.int false 32 a)) (.scalar (.int false 32 b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]

private theorem evalBin_eq_u8_packed (a b : Nat) :
    evalBin .eq (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a = b)))) := evalBin_eq_u8 a b

private theorem evalHov_local (p : Program) (st : State) (x : LocalId) (ty : Ty)
    (b : Binding) (h : Env.lookup st.env x = some b) :
    evalHovExpr p st (.local s100 x ty) = some (b.val, st) := by
  simp [evalHovExpr, h]

private theorem evalHov_intLit (p : Program) (st : State) (ty : Ty) (n : Nat)
    (v : Val) (hv : Val.ofIntAt? ty n = some v) :
    evalHovExpr p st (.intLit s100 ty n) = some (v, st) := by
  simp [evalHovExpr, hv]

private theorem evalHov_boolLit (p : Program) (st : State) (b : Bool) :
    evalHovExpr p st (.boolLit s100 b) = some (.scalar (.bool b), st) := by
  simp [evalHovExpr]

private theorem evalHov_cast (p : Program) (st : State) (k : CastKind)
    (ty : Ty) (a : Expr) (va v : Val) (st1 : State)
    (ha : evalHovExpr p st a = some (va, st1))
    (hc : evalCast k ty va = .ok v) :
    evalHovExpr p st (.cast s100 k ty a) = some (v, st1) := by
  simp [evalHovExpr, ha, hc]

private theorem evalHov_binop (p : Program) (st : State) (ty : Ty) (op : BinOp)
    (a b : Expr) (va vb v : Val) (st1 st2 : State)
    (ha : evalHovExpr p st a = some (va, st1))
    (hb : evalHovExpr p st1 b = some (vb, st2))
    (ho : evalBin op va vb = .ok v) :
    evalHovExpr p st (.binop s100 ty op a b) = some (v, st2) := by
  simp [evalHovExpr, ha, hb, ho]

private theorem evalHov_deref (p : Program) (st : State) (ty : Ty)
    (a : Expr) (va v : Val) (st1 : State)
    (ha : evalHovExpr p st a = some (va, st1))
    (hr : (match va with
      | .singlePtr d elem =>
          match PtrOps.readElem? d elem st1.heap with
          | .ok x => some x
          | .error _ => none
      | .manyPtr d elem =>
          match PtrOps.readElem? d elem st1.heap with
          | .ok x => some x
          | .error _ => none
      | _ => none) = some v) :
    evalHovExpr p st (.deref s100 ty a) = some (v, st1) := by
  cases va with
  | singlePtr d elem =>
      cases hr' : PtrOps.readElem? d elem st1.heap with
      | error f => simp [hr'] at hr
      | ok v' =>
          simp [hr'] at hr
          subst hr
          simp [evalHovExpr, ha, hr']
  | manyPtr d elem =>
      cases hr' : PtrOps.readElem? d elem st1.heap with
      | error f => simp [hr'] at hr
      | ok v' =>
          simp [hr'] at hr
          subst hr
          simp [evalHovExpr, ha, hr']
  | _ => simp at hr

private theorem evalHov_splat (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 8) :
    evalHovExpr p st
        (.builtin s100 (.vector 32 Ty.u8) .splat
          [.intLit s100 Ty.u8 b]) =
      some (.vector Ty.u8 (List.replicate 32 (.scalar (.int false 8 b))), st) := by
  have hval : Val.ofIntAt? Ty.u8 b = some (.scalar (.int false 8 b)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hb]
  have hty : (Val.scalar (.int false 8 b)).hasTy Ty.u8 = true := by
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  simp [evalHovExpr, hval, hty]

private theorem evalHov_index (p : Program) (st : State) (ty : Ty)
    (base idx : Expr) (vb vi v : Val) (st1 st2 : State)
    (hb : evalHovExpr p st base = some (vb, st1))
    (hi : evalHovExpr p st1 idx = some (vi, st2))
    (hev : evalIndex st2.heap vb vi = .ok v) :
    evalHovExpr p st (.index s100 ty base idx) = some (v, st2) := by
  simp [evalHovExpr, hb, hi, hev]

/-! ## Named expression pieces -/

private def hovEPExpr : Expr := .local s100 0 (.manyPtr true Ty.u8)
private def hovENExpr : Expr := .local s100 1 Ty.u64
private def hovEIExpr : Expr := .local s100 2 Ty.u64
private def hovESkip : Stmt := .skip s100
private def hovERetTrue : Stmt := .ret s100 (.boolLit s100 true)
private def hovERetFalse : Stmt := .ret s100 (.boolLit s100 false)
private def hovEIdxUsize : Expr :=
  .cast s100 .ascribe Ty.usize
    (.cast s100 .intCast Ty.usize hovEIExpr)
private def hovEAt : Expr :=
  .binop s100 (.manyPtr true Ty.u8) .add hovEPExpr hovEIdxUsize
private def hovEVecPtrTy : Ty := .ptr true (.vector 32 Ty.u8)
private def hovEVecExpr : Expr :=
  .deref s100 (.vector 32 Ty.u8)
    (.cast s100 .ascribe hovEVecPtrTy
      (.cast s100 .ptrCast hovEVecPtrTy hovEAt))
private def hovESplatCast (b : Nat) : Expr :=
  .cast s100 .ascribe (.vector 32 Ty.u8)
    (.builtin s100 (.vector 32 Ty.u8) .splat [.intLit s100 Ty.u8 b])
private def hovEEqExpr : Expr :=
  .binop s100 (.vector 32 .bool) .bitOr
    (.binop s100 (.vector 32 .bool) .eq
      (.local s100 3 (.vector 32 Ty.u8))
      (hovESplatCast 0xB7))
    (.binop s100 (.vector 32 .bool) .eq
      (.local s100 3 (.vector 32 Ty.u8))
      (hovESplatCast 0xBF))
private def hovEBitsExpr : Expr :=
  .cast s100 .bitCast Ty.u32
    (.local s100 4 (.vector 32 .bool))
private def hovEIfCond : Expr :=
  .binop s100 .bool .ne
    (.local s100 5 Ty.u32) (.intLit s100 Ty.u32 0)
private def hovEIfStmt : Stmt :=
  .seq s100 (.ite s100 hovEIfCond hovERetTrue hovESkip) hovESkip
private def hovEBody1 : Stmt :=
  .decl s100 .const 3 (.vector 32 Ty.u8) hovEVecExpr
    (.decl s100 .const 4 (.vector 32 .bool) hovEEqExpr
      (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt))
private def hovECond1 : Expr :=
  .binop s100 .bool .le
    (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32))
    hovENExpr
private def hovECont1 : Stmt :=
  .seq s100
    (.assign s100 2
      (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32)))
    hovESkip
private def hovEFullBody1 : Stmt := .seq s100 hovEBody1 hovECont1
private def hovEIdxExpr : Expr :=
  .index s100 Ty.u8 hovEPExpr
    (.cast s100 .intCast Ty.usize hovEIExpr)
private def hovECondL : Expr :=
  .binop s100 .bool .eq hovEIdxExpr (.intLit s100 Ty.u8 0xB7)
private def hovECondR : Expr :=
  .binop s100 .bool .eq hovEIdxExpr (.intLit s100 Ty.u8 0xBF)
private def hovEIf2Cond : Expr := .binop s100 .bool .or hovECondL hovECondR
private def hovEIf2Stmt : Stmt :=
  .seq s100 (.ite s100 hovEIf2Cond hovERetTrue hovESkip) hovESkip
private def hovECond2 : Expr :=
  .binop s100 .bool .lt hovEIExpr hovENExpr
private def hovECont2 : Stmt :=
  .seq s100
    (.assign s100 2
      (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 1)))
    hovESkip
private def hovEFullBody2 : Stmt := .seq s100 hovEIf2Stmt hovECont2

private theorem hovEWhile1_eq : hovEWhile1 =
    .while s100 hovECond1 none hovEFullBody1 := rfl

private theorem hovEWhile2_eq : hovEWhile2 =
    .while s100 hovECond2 none hovEFullBody2 := rfl

private def hovBoolLanes (f : Nat → Bool) : List Val :=
  (List.range 32).map fun j => .scalar (.bool (f j))

private def hovLanePred (pbytes : Nat → UInt8) (off : Nat) (j : Nat) : Bool :=
  hovNoncharByte (pbytes (off + j))

private def hovBits (pbytes : Nat → UInt8) (off : Nat) : Nat :=
  ((List.range 32).map fun j =>
    if hovLanePred pbytes off j then 2 ^ j else 0).sum

private theorem vectorBoolNat_hovBoolLanes (f : Nat → Bool) :
    vectorBoolNat (hovBoolLanes f) =
      some ((List.range 32).map
        fun j => if f j then 2 ^ j else 0).sum := by
  unfold vectorBoolNat hovBoolLanes
  simpa [Nat.zero_add] using vectorBoolNatAux_range_bool 0 32 f

private theorem hovBits_vectorBoolNat (pbytes : Nat → UInt8) (off : Nat) :
    vectorBoolNat (hovBoolLanes (hovLanePred pbytes off)) =
      some (hovBits pbytes off) := by
  simpa [hovBits] using vectorBoolNat_hovBoolLanes (hovLanePred pbytes off)

private theorem sum_range_eq_zero_iff (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = 0 ↔ ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_map]
      have hcomp :
          ((List.range k).map (f ∘ Nat.succ)).sum = 0 ↔
            ∀ i < k, f (i + 1) = 0 := by
        have hi := ih (fun i => f (i + 1))
        simpa [Function.comp_def] using hi
      rw [Nat.add_eq_zero_iff, hcomp]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => exact h0
        | succ j => exact hrest j (by omega)
      · intro h
        constructor
        · exact h 0 (by omega)
        · intro i hi
          exact h (i + 1) (by omega)

private theorem hovBits_eq_zero_iff (pbytes : Nat → UInt8) (off : Nat) :
    hovBits pbytes off = 0 ↔
      (List.range 32).any (hovLanePred pbytes off) = false := by
  unfold hovBits
  rw [sum_range_eq_zero_iff]
  have hany : ((List.range 32).any (hovLanePred pbytes off) = false) ↔
      ∀ j < 32, hovLanePred pbytes off j = false := by
    have hhit : (List.range 32).any (hovLanePred pbytes off) =
        hovRangeHit pbytes off 32 := rfl
    rw [hhit, hovRangeHit_false_iff]
    rfl
  rw [hany]
  constructor
  · intro h j hj
    have hz := h j hj
    by_cases hp : hovLanePred pbytes off j
    · simp [hp] at hz
    · simpa [hp]
  · intro h j hj
    have := h j hj
    simp [this]

/-! ## Expression evaluations -/

private theorem evalBin_or_bool (a b : Bool) :
    evalBin .or (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a || b))) := by
  simp [evalBin, Val.asBool?]

private theorem hovReadVal_u8_index (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) :
    PtrOps.readVal? hovPtr Ty.u8 (hovHeap pbytes n) i =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hlook := hovHeap_lookup pbytes n
  have hptrBytes : hovPtr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hun : Ptr.uninit? (hovAlloc pbytes n) i 1 = none := by
    have hlt : i < n := hi
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, hovAlloc, hlt]
  have hfault : Ptr.readFault? hovPtr (hovHeap pbytes n) i = none := by
    unfold Ptr.readFault?
    simp only [hovPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one, Nat.zero_add]
    have hb : decide (i + 1 ≤ (hovAlloc pbytes n).extent) = true := by
      have hle : i + 1 ≤ n := by omega
      simp [hovAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (hovAlloc pbytes n) i 1 = (pbytes i).toNat := by
    have hlt : i < n := hi
    simp [Ptr.bytesNat, hovAlloc, hlt]
  have hread : Ptr.read? hovPtr (hovHeap pbytes n) i = .ok (pbytes i).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, hovPtr, hbytes]
  have hval : Val.ofIntAt? Ty.u8 (pbytes i).toNat =
      some (.scalar (.int false 8 (pbytes i).toNat)) := by
    have hlt := (pbytes i).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem evalHov_idxUsize (p : Program) (st : State) (i : Nat)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) :
    evalHovExpr p st hovEIdxUsize = some (.scalar (.int false 64 i), st) := by
  have hloc : evalHovExpr p st hovEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [hovEIExpr] using
      evalHov_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hcast : evalHovExpr p st
      (.cast s100 .intCast Ty.usize hovEIExpr) =
      some (.scalar (.int false 64 i), st) :=
    evalHov_cast p st .intCast Ty.usize hovEIExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hloc (evalCast_intCast_u64_usize i hi64)
  have hasc := evalHov_cast p st .ascribe Ty.usize
      (.cast s100 .intCast Ty.usize hovEIExpr)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hcast (evalCast_ascribe_u64_usize i hi64)
  simpa [hovEIdxUsize] using hasc

private theorem evalHov_vecExpr (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hi32 : i + 32 ≤ n) :
    evalHovExpr p st hovEVecExpr =
      some (.vector Ty.u8 (hovLanes pbytes i), st) := by
  have hp : evalHovExpr p st hovEPExpr = some (hovPVal, st) := by
    simpa [hovEPExpr] using
      evalHov_local p st 0 (.manyPtr true Ty.u8)
        ⟨0, hovPVal, .const⟩ h0
  have hiu := evalHov_idxUsize p st i h2 hi64
  have haddBin : evalBin .add hovPVal (.scalar (.int false 64 i)) =
      .ok (.manyPtr (hovPtrAt i) Ty.u8) := by
    have h := evalBin_add_ptr_many hovPtr Ty.u8 i (by decide) (by decide)
    rw [add_hovPtr i hi64] at h
    simpa [hovPVal] using h
  have hat := evalHov_binop p st (.manyPtr true Ty.u8) .add hovEPExpr hovEIdxUsize
    hovPVal (.scalar (.int false 64 i)) (.manyPtr (hovPtrAt i) Ty.u8) st st
    hp hiu haddBin
  have hcast1 : evalHovExpr p st
      (.cast s100 .ptrCast hovEVecPtrTy hovEAt) =
      some (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8), st) :=
    evalHov_cast p st .ptrCast hovEVecPtrTy hovEAt
      (.manyPtr (hovPtrAt i) Ty.u8)
      (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8)) st
      hat (evalCast_ptrCast_vec32 i)
  have hasc : evalHovExpr p st
      (.cast s100 .ascribe hovEVecPtrTy
        (.cast s100 .ptrCast hovEVecPtrTy hovEAt)) =
      some (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8), st) :=
    evalHov_cast p st .ascribe hovEVecPtrTy
      (.cast s100 .ptrCast hovEVecPtrTy hovEAt)
      (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8))
      (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8)) st
      hcast1 (evalCast_ascribe_vec32Ptr i)
  have hread : PtrOps.readElem? (hovVecPtr i) (.vector 32 Ty.u8) st.heap =
      .ok (.vector Ty.u8 (hovLanes pbytes i)) := by
    rw [hheap]
    simp [PtrOps.readElem?, hovReadVec pbytes n i hi32]
  have hr : (match (Val.singlePtr (hovVecPtr i) (.vector 32 Ty.u8) : Val) with
      | .singlePtr d elem =>
          match PtrOps.readElem? d elem st.heap with
          | .ok x => some x
          | .error _ => none
      | .manyPtr d elem =>
          match PtrOps.readElem? d elem st.heap with
          | .ok x => some x
          | .error _ => none
      | _ => none) = some (.vector Ty.u8 (hovLanes pbytes i)) := by
    simp [hread]
  have hd := evalHov_deref p st (.vector 32 Ty.u8)
    (.cast s100 .ascribe hovEVecPtrTy
      (.cast s100 .ptrCast hovEVecPtrTy hovEAt))
    (.singlePtr (hovVecPtr i) (.vector 32 Ty.u8))
    (.vector Ty.u8 (hovLanes pbytes i)) st hasc hr
  simpa [hovEVecExpr] using hd

private theorem evalHov_splatCast (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 8) :
    evalHovExpr p st (hovESplatCast b) =
      some (.vector Ty.u8 (List.replicate 32 (.scalar (.int false 8 b))), st) := by
  have hs := evalHov_splat p st b hb
  have hcast := evalHov_cast p st .ascribe (.vector 32 Ty.u8)
    (.builtin s100 (.vector 32 Ty.u8) .splat [.intLit s100 Ty.u8 b])
    (.vector Ty.u8 (List.replicate 32 (.scalar (.int false 8 b))))
    (.vector Ty.u8 (List.replicate 32 (.scalar (.int false 8 b)))) st
    hs (evalCast_ascribe_vecSelf (List.replicate 32 _
      ) (by simp))
  simpa [hovESplatCast] using hcast

private theorem evalHov_eqCmp (p : Program) (pbytes : Nat → UInt8)
    (i b : Nat) (st : State)
    (hv : evalHovExpr p st (.local s100 3 (.vector 32 Ty.u8)) =
      some (.vector Ty.u8 (hovLanes pbytes i), st))
    (hb : b < 2 ^ 8) :
    evalHovExpr p st
        (.binop s100 (.vector 32 .bool) .eq
          (.local s100 3 (.vector 32 Ty.u8)) (hovESplatCast b)) =
      some (.vector .bool
        (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = b))), st) := by
  have hs := evalHov_splatCast p st b hb
  have hlen : (hovLanes pbytes i).length =
      (List.replicate 32 (Val.scalar (.int false 8 b))).length := by
    simp [hovLanes]
  have heqTy : (Ty.u8 == Ty.u8) = true := ty_beq_self Ty.u8
  have hzip : ((hovLanes pbytes i).zip
        (List.replicate 32 (Val.scalar (.int false 8 b)))).map
        (fun p => Val.scalar (.bool (p.1 == p.2))) =
      hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = b)) := by
    simpa [hovLanes, hovBoolLanes] using
      vectorLaneMap2_eq_u8 32 (fun j => (pbytes (i + j)).toNat) b
  have hbin : evalBin .eq (.vector Ty.u8 (hovLanes pbytes i))
      (.vector Ty.u8 (List.replicate 32 (Val.scalar (.int false 8 b)))) =
      .ok (.vector .bool
        (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = b)))) := by
    have h := evalBin_vector_eq Ty.u8 Ty.u8 (hovLanes pbytes i)
      (List.replicate 32 (Val.scalar (.int false 8 b))) heqTy hlen
    rw [h]
    rw [hzip]
  exact evalHov_binop p st (.vector 32 .bool) .eq
    (.local s100 3 (.vector 32 Ty.u8)) (hovESplatCast b)
    (.vector Ty.u8 (hovLanes pbytes i))
    (.vector Ty.u8 (List.replicate 32 (Val.scalar (.int false 8 b))))
    (.vector .bool
      (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = b))))
    st st hv hs hbin

private theorem evalHov_eqExpr (p : Program) (pbytes : Nat → UInt8)
    (i : Nat) (st : State)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .vector Ty.u8 (hovLanes pbytes i), .const⟩) :
    evalHovExpr p st hovEEqExpr =
      some (.vector .bool (hovBoolLanes (hovLanePred pbytes i)), st) := by
  have hv : evalHovExpr p st (.local s100 3 (.vector 32 Ty.u8)) =
      some (.vector Ty.u8 (hovLanes pbytes i), st) := by
    simpa using evalHov_local p st 3 (.vector 32 Ty.u8)
      ⟨3, .vector Ty.u8 (hovLanes pbytes i), .const⟩ h3
  have hL := evalHov_eqCmp p pbytes i 0xB7 st hv (by decide)
  have hR := evalHov_eqCmp p pbytes i 0xBF st hv (by decide)
  have hlen : (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xB7))).length =
      (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xBF))).length := by
    simp [hovBoolLanes]
  have hmap := vectorLaneMap2_bitOr_bool 32
    (fun j => decide ((pbytes (i + j)).toNat = 0xB7))
    (fun j => decide ((pbytes (i + j)).toNat = 0xBF))
  have hbin : evalBin .bitOr
      (.vector .bool (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xB7))))
      (.vector .bool (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xBF)))) =
      .ok (.vector .bool (hovBoolLanes (hovLanePred pbytes i))) := by
    have h := evalBin_vector_bitwise .bitOr (Or.inr (Or.inl rfl)) .bool
      (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xB7)))
      (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xBF)))
      (hovBoolLanes (hovLanePred pbytes i)) hlen (by
        simpa [hovBoolLanes, hovLanePred, hovNoncharByte] using hmap)
    exact h
  have houter := evalHov_binop p st (.vector 32 .bool) .bitOr
    (.binop s100 (.vector 32 .bool) .eq
      (.local s100 3 (.vector 32 Ty.u8)) (hovESplatCast 0xB7))
    (.binop s100 (.vector 32 .bool) .eq
      (.local s100 3 (.vector 32 Ty.u8)) (hovESplatCast 0xBF))
    (.vector .bool (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xB7))))
    (.vector .bool (hovBoolLanes (fun j => decide ((pbytes (i + j)).toNat = 0xBF))))
    (.vector .bool (hovBoolLanes (hovLanePred pbytes i)))
    st st hL hR hbin
  simpa [hovEEqExpr] using houter

private theorem evalHov_bitsExpr (p : Program) (pbytes : Nat → UInt8)
    (i : Nat) (st : State)
    (h4 : Env.lookup st.env 4 =
      some ⟨4, .vector .bool (hovBoolLanes (hovLanePred pbytes i)), .const⟩) :
    evalHovExpr p st hovEBitsExpr =
      some (.scalar (.int false 32 (hovBits pbytes i)), st) := by
  have hloc : evalHovExpr p st (.local s100 4 (.vector 32 .bool)) =
      some (.vector .bool (hovBoolLanes (hovLanePred pbytes i)), st) := by
    simpa using evalHov_local p st 4 (.vector 32 .bool)
      ⟨4, .vector .bool (hovBoolLanes (hovLanePred pbytes i)), .const⟩ h4
  have hlen : (hovBoolLanes (hovLanePred pbytes i)).length = 32 := by
    simp [hovBoolLanes]
  have hbits := hovBits_vectorBoolNat pbytes i
  have hcast := evalHov_cast p st .bitCast Ty.u32
    (.local s100 4 (.vector 32 .bool))
    (.vector .bool (hovBoolLanes (hovLanePred pbytes i)))
    (.scalar (.int false 32 (hovBits pbytes i))) st hloc
    (evalCast_bitCast_vector_bool 32 (hovBoolLanes (hovLanePred pbytes i))
      (hovBits pbytes i) hlen hbits)
  simpa [hovEBitsExpr] using hcast

private theorem evalHov_ifCond (p : Program) (st : State) (m : Nat)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 32 m), .const⟩) :
    evalHovExpr p st hovEIfCond =
      some (.scalar (.bool (decide (m ≠ 0))), st) := by
  have hl : evalHovExpr p st (.local s100 5 Ty.u32) =
      some (.scalar (.int false 32 m), st) := by
    simpa using evalHov_local p st 5 Ty.u32
      ⟨5, .scalar (.int false 32 m), .const⟩ h5
  have hzero : Val.ofIntAt? Ty.u32 0 = some (.scalar (.int false 32 0)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u32]
  have hr : evalHovExpr p st (.intLit s100 Ty.u32 0) =
      some (.scalar (.int false 32 0), st) :=
    evalHov_intLit p st Ty.u32 0 _ hzero
  have hbin := evalHov_binop p st .bool .ne
    (.local s100 5 Ty.u32) (.intLit s100 Ty.u32 0)
    (.scalar (.int false 32 m)) (.scalar (.int false 32 0))
    (.scalar (.bool (decide (m ≠ 0)))) st st hl hr
    (evalBin_ne_u32 m 0)
  simpa [hovEIfCond] using hbin

private theorem evalHov_cond1 (p : Program) (st : State) (n i : Nat)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    evalHovExpr p st hovECond1 =
      some (.scalar (.bool (decide (i + 32 ≤ n))), st) := by
  have hi : evalHovExpr p st hovEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [hovEIExpr] using
      evalHov_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hl : Val.ofIntAt? Ty.u64 32 = some (.scalar (.int false 64 32)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have h32 : evalHovExpr p st (.intLit s100 Ty.u64 32) =
      some (.scalar (.int false 64 32), st) :=
    evalHov_intLit p st Ty.u64 32 _ hl
  have hadd := evalHov_binop p st Ty.u64 .add
    hovEIExpr (.intLit s100 Ty.u64 32)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 32))
    (.scalar (.int false 64 (i + 32))) st st hi h32
    (evalBin_add_u64 i 32 hsafe)
  have hn : evalHovExpr p st hovENExpr =
      some (.scalar (.int false 64 n), st) := by
    simpa [hovENExpr] using
      evalHov_local p st 1 Ty.u64 ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hle := evalHov_binop p st .bool .le
    (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32)) hovENExpr
    (.scalar (.int false 64 (i + 32))) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i + 32 ≤ n)))) st st hadd hn
    (evalBin_le_u64 (i + 32) n)
  simpa [hovECond1] using hle

private theorem evalHov_cond2 (p : Program) (st : State) (n i : Nat)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩) :
    evalHovExpr p st hovECond2 =
      some (.scalar (.bool (decide (i < n))), st) := by
  have hi : evalHovExpr p st hovEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [hovEIExpr] using
      evalHov_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hn : evalHovExpr p st hovENExpr =
      some (.scalar (.int false 64 n), st) := by
    simpa [hovENExpr] using
      evalHov_local p st 1 Ty.u64 ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalHov_binop p st .bool .lt hovEIExpr hovENExpr
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn
    (evalBin_lt_u64 i n)
  simpa [hovECond2] using hlt

private theorem evalHov_idxExpr (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    evalHovExpr p st hovEIdxExpr =
      some (.scalar (.int false 8 (pbytes i).toNat), st) := by
  have hp : evalHovExpr p st hovEPExpr = some (hovPVal, st) := by
    simpa [hovEPExpr] using
      evalHov_local p st 0 (.manyPtr true Ty.u8)
        ⟨0, hovPVal, .const⟩ h0
  have hloc : evalHovExpr p st hovEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [hovEIExpr] using
      evalHov_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hidxCast : evalHovExpr p st
      (.cast s100 .intCast Ty.usize hovEIExpr) =
      some (.scalar (.int false 64 i), st) :=
    evalHov_cast p st .intCast Ty.usize hovEIExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hloc (evalCast_intCast_u64_usize i hi64)
  have hev : evalIndex st.heap hovPVal (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
    rw [hheap]
    have hrv := hovReadVal_u8_index pbytes n i hin
    simp [evalIndex, Val.asNat?, hovPVal, hrv, liftAccessExcept]
  have hindex := evalHov_index p st Ty.u8 hovEPExpr
    (.cast s100 .intCast Ty.usize hovEIExpr)
    hovPVal (.scalar (.int false 64 i))
    (.scalar (.int false 8 (pbytes i).toNat)) st st hp hidxCast hev
  simpa [hovEIdxExpr] using hindex

private theorem evalHov_condL (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    evalHovExpr p st hovECondL =
      some (.scalar (.bool (decide ((pbytes i).toNat = 0xB7))), st) := by
  have hidx := evalHov_idxExpr p pbytes n i st hheap h0 h2 hi64 hin
  have hl : Val.ofIntAt? Ty.u8 0xB7 = some (.scalar (.int false 8 0xB7)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have hc : evalHovExpr p st (.intLit s100 Ty.u8 0xB7) =
      some (.scalar (.int false 8 0xB7), st) :=
    evalHov_intLit p st Ty.u8 0xB7 _ hl
  have hbin := evalHov_binop p st .bool .eq hovEIdxExpr
    (.intLit s100 Ty.u8 0xB7)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0xB7))
    (.scalar (.bool (decide ((pbytes i).toNat = 0xB7)))) st st hidx hc
    (evalBin_eq_u8 (pbytes i).toNat 0xB7)
  simpa [hovECondL] using hbin

private theorem evalHov_condR (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    evalHovExpr p st hovECondR =
      some (.scalar (.bool (decide ((pbytes i).toNat = 0xBF))), st) := by
  have hidx := evalHov_idxExpr p pbytes n i st hheap h0 h2 hi64 hin
  have hl : Val.ofIntAt? Ty.u8 0xBF = some (.scalar (.int false 8 0xBF)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have hc : evalHovExpr p st (.intLit s100 Ty.u8 0xBF) =
      some (.scalar (.int false 8 0xBF), st) :=
    evalHov_intLit p st Ty.u8 0xBF _ hl
  have hbin := evalHov_binop p st .bool .eq hovEIdxExpr
    (.intLit s100 Ty.u8 0xBF)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0xBF))
    (.scalar (.bool (decide ((pbytes i).toNat = 0xBF)))) st st hidx hc
    (evalBin_eq_u8 (pbytes i).toNat 0xBF)
  simpa [hovECondR] using hbin

private theorem evalHov_if2Cond (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    evalHovExpr p st hovEIf2Cond =
      some (.scalar (.bool (hovNoncharByte (pbytes i))), st) := by
  have hL := evalHov_condL p pbytes n i st hheap h0 h2 hi64 hin
  have hR := evalHov_condR p pbytes n i st hheap h0 h2 hi64 hin
  have hor := evalHov_binop p st .bool .or hovECondL hovECondR
    (.scalar (.bool (decide ((pbytes i).toNat = 0xB7))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0xBF))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0xB7) ||
      decide ((pbytes i).toNat = 0xBF)))) st st hL hR
    (evalBin_or_bool _ _)
  simpa [hovEIf2Cond, hovNoncharByte] using hor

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

private theorem runTask_stmt_assign (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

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

private theorem runTask_stmt_ret_hov (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) = .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

private theorem runTask_stmt_while (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr)
    (cont : Option Expr) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.while s cond cont body)) =
      runTask p o fuel (.loop st cond cont body) := by
  rw [runTask.eq_def]

private theorem runTask_loop_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st)) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.normal st) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond]

private theorem runTask_loop_returned (p : Program) (o : ExternOracle)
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

private theorem runTask_loop_normal (p : Program) (o : ExternOracle)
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

private theorem runSkip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 1 ≤ fuel) :
    runTask p o fuel (.stmt st hovESkip) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  exact runTask_stmt_skip p o F st s100

private theorem runRetTrue (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st hovERetTrue) =
      .ex (.returned (.scalar (.bool true)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 1 ≤ F := by omega
  have hexpr : runTask p o F (.expr st (.boolLit s100 true)) =
      .ev (.ok (.scalar (.bool true)) st) := by
    apply runTask_expr_eval'
    · simp [hovExprDepth]
      omega
    · simp [evalHovExpr]
  have hret := runTask_stmt_ret_hov p o F st s100 (.boolLit s100 true)
    (.scalar (.bool true)) st hexpr
  simpa [hovERetTrue] using hret

private theorem runRetFalse (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st hovERetFalse) =
      .ex (.returned (.scalar (.bool false)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 1 ≤ F := by omega
  have hexpr : runTask p o F (.expr st (.boolLit s100 false)) =
      .ev (.ok (.scalar (.bool false)) st) := by
    apply runTask_expr_eval'
    · simp [hovExprDepth]
      omega
    · simp [evalHovExpr]
  have hret := runTask_stmt_ret_hov p o F st s100 (.boolLit s100 false)
    (.scalar (.bool false)) st hexpr
  simpa [hovERetFalse] using hret

/-! ## Expression run wrappers -/

private theorem depth_vecExpr : hovExprDepth hovEVecExpr ≤ 100 := by
  simp [hovExprDepth, hovEVecExpr, hovEAt, hovEPExpr, hovEIdxUsize, hovEIExpr]
private theorem depth_eqExpr : hovExprDepth hovEEqExpr ≤ 100 := by
  simp [hovExprDepth, hovEEqExpr, hovESplatCast]
private theorem depth_bitsExpr : hovExprDepth hovEBitsExpr ≤ 100 := by
  simp [hovExprDepth, hovEBitsExpr]
private theorem depth_ifCond : hovExprDepth hovEIfCond ≤ 100 := by
  simp [hovExprDepth, hovEIfCond]
private theorem depth_cond1 : hovExprDepth hovECond1 ≤ 100 := by
  simp [hovExprDepth, hovECond1, hovEIExpr, hovENExpr]
private theorem depth_cond2 : hovExprDepth hovECond2 ≤ 100 := by
  simp [hovExprDepth, hovECond2, hovEIExpr, hovENExpr]
private theorem depth_if2Cond : hovExprDepth hovEIf2Cond ≤ 100 := by
  simp [hovExprDepth, hovEIf2Cond, hovECondL, hovECondR, hovEIdxExpr,
    hovEPExpr, hovEIExpr]
private theorem depth_idxExpr : hovExprDepth hovEIdxExpr ≤ 100 := by
  simp [hovExprDepth, hovEIdxExpr, hovEPExpr, hovEIExpr]
private theorem depth_rhs1 :
    hovExprDepth (.binop s100 Ty.u64 .add hovEIExpr
      (.intLit s100 Ty.u64 32)) ≤ 100 := by
  simp [hovExprDepth, hovEIExpr]
private theorem depth_rhs2 :
    hovExprDepth (.binop s100 Ty.u64 .add hovEIExpr
      (.intLit s100 Ty.u64 1)) ≤ 100 := by
  simp [hovExprDepth, hovEIExpr]

private theorem runHov_vecExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hi32 : i + 32 ≤ n) :
    runTask p o fuel (.expr st hovEVecExpr) =
      .ev (.ok (.vector Ty.u8 (hovLanes pbytes i)) st) :=
  runTask_expr_eval' p o fuel st hovEVecExpr _
    (Nat.le_trans depth_vecExpr hfuel)
    (evalHov_vecExpr p pbytes n i st hheap h0 h2 hi64 hi32)

private theorem runHov_eqExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .vector Ty.u8 (hovLanes pbytes i), .const⟩) :
    runTask p o fuel (.expr st hovEEqExpr) =
      .ev (.ok (.vector .bool (hovBoolLanes (hovLanePred pbytes i))) st) :=
  runTask_expr_eval' p o fuel st hovEEqExpr _
    (Nat.le_trans depth_eqExpr hfuel)
    (evalHov_eqExpr p pbytes i st h3)

private theorem runHov_bitsExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (h4 : Env.lookup st.env 4 =
      some ⟨4, .vector .bool (hovBoolLanes (hovLanePred pbytes i)), .const⟩) :
    runTask p o fuel (.expr st hovEBitsExpr) =
      .ev (.ok (.scalar (.int false 32 (hovBits pbytes i))) st) :=
  runTask_expr_eval' p o fuel st hovEBitsExpr _
    (Nat.le_trans depth_bitsExpr hfuel)
    (evalHov_bitsExpr p pbytes i st h4)

private theorem runHov_ifCond (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (m : Nat) (hfuel : 100 ≤ fuel)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .scalar (.int false 32 m), .const⟩) :
    runTask p o fuel (.expr st hovEIfCond) =
      .ev (.ok (.scalar (.bool (decide (m ≠ 0)))) st) :=
  runTask_expr_eval' p o fuel st hovEIfCond _
    (Nat.le_trans depth_ifCond hfuel)
    (evalHov_ifCond p st m h5)

private theorem runHov_cond1 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n i : Nat) (hfuel : 100 ≤ fuel)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    runTask p o fuel (.expr st hovECond1) =
      .ev (.ok (.scalar (.bool (decide (i + 32 ≤ n)))) st) :=
  runTask_expr_eval' p o fuel st hovECond1 _
    (Nat.le_trans depth_cond1 hfuel)
    (evalHov_cond1 p st n i h1 h2 hsafe)

private theorem runHov_cond2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n i : Nat) (hfuel : 100 ≤ fuel)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st hovECond2) =
      .ev (.ok (.scalar (.bool (decide (i < n)))) st) :=
  runTask_expr_eval' p o fuel st hovECond2 _
    (Nat.le_trans depth_cond2 hfuel)
    (evalHov_cond2 p st n i h1 h2)

private theorem runHov_if2Cond (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    runTask p o fuel (.expr st hovEIf2Cond) =
      .ev (.ok (.scalar (.bool (hovNoncharByte (pbytes i)))) st) :=
  runTask_expr_eval' p o fuel st hovEIf2Cond _
    (Nat.le_trans depth_if2Cond hfuel)
    (evalHov_if2Cond p pbytes n i st hheap h0 h2 hi64 hin)

private theorem runHov_idxExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = hovHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, hovPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    runTask p o fuel (.expr st hovEIdxExpr) =
      .ev (.ok (.scalar (.int false 8 (pbytes i).toNat)) st) :=
  runTask_expr_eval' p o fuel st hovEIdxExpr _
    (Nat.le_trans depth_idxExpr hfuel)
    (evalHov_idxExpr p pbytes n i st hheap h0 h2 hi64 hin)

private theorem evalHov_rhs1 (p : Program) (st : State) (i : Nat)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    evalHovExpr p st
        (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32)) =
      some (.scalar (.int false 64 (i + 32)), st) := by
  have hi : evalHovExpr p st hovEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [hovEIExpr] using
      evalHov_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hl : Val.ofIntAt? Ty.u64 32 = some (.scalar (.int false 64 32)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have h32 : evalHovExpr p st (.intLit s100 Ty.u64 32) =
      some (.scalar (.int false 64 32), st) :=
    evalHov_intLit p st Ty.u64 32 _ hl
  exact evalHov_binop p st Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 32))
    (.scalar (.int false 64 (i + 32))) st st hi h32
    (evalBin_add_u64 i 32 hsafe)

private theorem runHov_rhs1 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat) (hfuel : 100 ≤ fuel)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    runTask p o fuel (.expr st
      (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32))) =
      .ev (.ok (.scalar (.int false 64 (i + 32))) st) :=
  runTask_expr_eval' p o fuel st _ _
    (Nat.le_trans depth_rhs1 hfuel)
    (evalHov_rhs1 p st i h2 hsafe)

private theorem evalHov_rhs2 (p : Program) (st : State) (i : Nat)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 1 < 2 ^ 64) :
    evalHovExpr p st
        (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 1)) =
      some (.scalar (.int false 64 (i + 1)), st) := by
  have hi : evalHovExpr p st hovEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [hovEIExpr] using
      evalHov_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hl : Val.ofIntAt? Ty.u64 1 = some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have h1 : evalHovExpr p st (.intLit s100 Ty.u64 1) =
      some (.scalar (.int false 64 1), st) :=
    evalHov_intLit p st Ty.u64 1 _ hl
  exact evalHov_binop p st Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (i + 1))) st st hi h1
    (evalBin_add_u64 i 1 hsafe)

private theorem runHov_rhs2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat) (hfuel : 100 ≤ fuel)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 1 < 2 ^ 64) :
    runTask p o fuel (.expr st
      (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) :=
  runTask_expr_eval' p o fuel st _ _
    (Nat.le_trans depth_rhs2 hfuel)
    (evalHov_rhs2 p st i h2 hsafe)

/-! ## Loop body values and lookup helpers -/

private def hovVecVal (pbytes : Nat → UInt8) (i : Nat) : Val :=
  .vector Ty.u8 (hovLanes pbytes i)

private def hovEqVal (pbytes : Nat → UInt8) (i : Nat) : Val :=
  .vector .bool (hovBoolLanes (hovLanePred pbytes i))

private def hovBitsVal (pbytes : Nat → UInt8) (i : Nat) : Val :=
  .scalar (.int false 32 (hovBits pbytes i))

private def hovExtra3 (extra : Env) (pbytes : Nat → UInt8) (i : Nat) : Env :=
  ⟨3, hovVecVal pbytes i, .const⟩ :: extra

private def hovExtra4 (extra : Env) (pbytes : Nat → UInt8) (i : Nat) : Env :=
  ⟨4, hovEqVal pbytes i, .const⟩ :: hovExtra3 extra pbytes i

private def hovExtra5 (extra : Env) (pbytes : Nat → UInt8) (i : Nat) : Env :=
  ⟨5, hovBitsVal pbytes i, .const⟩ :: hovExtra4 extra pbytes i

private theorem hovExtra3_ok (extra) (pbytes i) (h : hovExtraOk extra) :
    hovExtraOk (hovExtra3 extra pbytes i) :=
  hovExtraOk_cons h (by decide) (by decide) (by decide)

private theorem hovExtra4_ok (extra) (pbytes i) (h : hovExtraOk extra) :
    hovExtraOk (hovExtra4 extra pbytes i) :=
  hovExtraOk_cons (hovExtra3_ok extra pbytes i h)
    (by decide) (by decide) (by decide)

private theorem hovExtra5_ok (extra) (pbytes i) (h : hovExtraOk extra) :
    hovExtraOk (hovExtra5 extra pbytes i) :=
  hovExtraOk_cons (hovExtra4_ok extra pbytes i h)
    (by decide) (by decide) (by decide)

private theorem hovEnv_lookup_front3 (n : Nat) (extra : Env) (i : Nat)
    (v : Val) :
    Env.lookup (hovEnv n (⟨3, v, .const⟩ :: extra) i) 3 =
      some ⟨3, v, .const⟩ := by
  simp [hovEnv, lookup_append, Env.lookup]

private theorem hovEnv_lookup_front4 (n : Nat) (extra : Env) (i : Nat)
    (v : Val) :
    Env.lookup (hovEnv n (⟨4, v, .const⟩ :: extra) i) 4 =
      some ⟨4, v, .const⟩ := by
  simp [hovEnv, lookup_append, Env.lookup]

private theorem hovEnv_lookup_front5 (n : Nat) (extra : Env) (i : Nat)
    (v : Val) :
    Env.lookup (hovEnv n (⟨5, v, .const⟩ :: extra) i) 5 =
      some ⟨5, v, .const⟩ := by
  simp [hovEnv, lookup_append, Env.lookup]

private theorem hovState_lookup0 (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (i : Nat) (h : hovExtraOk extra) :
    Env.lookup (hovState pbytes n extra i).env 0 =
      some ⟨0, hovPVal, .const⟩ := by
  simpa [hovState] using hovEnv_lookup0 n extra i h

private theorem hovState_lookup1 (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (i : Nat) (h : hovExtraOk extra) :
    Env.lookup (hovState pbytes n extra i).env 1 =
      some ⟨1, hovNVal n, .const⟩ := by
  simpa [hovState] using hovEnv_lookup1 n extra i h

private theorem hovState_lookup2 (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (i : Nat) (h : hovExtraOk extra) :
    Env.lookup (hovState pbytes n extra i).env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
  simpa [hovState] using hovEnv_lookup2 n extra i h

private theorem hovState_lookup3 (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (i : Nat) (h : hovExtraOk extra) :
    Env.lookup (hovState pbytes n (hovExtra3 extra pbytes i) i).env 3 =
      some ⟨3, hovVecVal pbytes i, .const⟩ := by
  simpa [hovState, hovExtra3, hovVecVal] using
    hovEnv_lookup_front3 n extra i (hovVecVal pbytes i)

private theorem hovState_lookup4 (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (i : Nat) (h : hovExtraOk extra) :
    Env.lookup (hovState pbytes n (hovExtra4 extra pbytes i) i).env 4 =
      some ⟨4, hovEqVal pbytes i, .const⟩ := by
  simpa [hovState, hovExtra4, hovEqVal] using
    hovEnv_lookup_front4 n (hovExtra3 extra pbytes i) i
      (hovEqVal pbytes i)

private theorem hovState_lookup5 (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (i : Nat) (h : hovExtraOk extra) :
    Env.lookup (hovState pbytes n (hovExtra5 extra pbytes i) i).env 5 =
      some ⟨5, hovBitsVal pbytes i, .const⟩ := by
  simpa [hovState, hovExtra5, hovBitsVal] using
    hovEnv_lookup_front5 n (hovExtra4 extra pbytes i) i
      (hovBitsVal pbytes i)

private theorem hovBlockAny (pbytes : Nat → UInt8) (i : Nat) :
    (List.range 32).any (hovLanePred pbytes i) = hovRangeHit pbytes i 32 := rfl

private theorem runHovBody1_decls (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hF : 100 ≤ F) (hextra : hovExtraOk extra)
    (hi32 : i + 32 ≤ n) (hbound : n + 32 < 2 ^ 64)
    (r : TaskRes)
    (hif : runTask p o (F + 4)
      (.stmt (hovState pbytes n (hovExtra5 extra pbytes i) i)
        hovEIfStmt) = r) :
    runTask p o (F + 7)
        (.stmt (hovState pbytes n extra i) hovEBody1) = r := by
  let st0 : State := hovState pbytes n extra i
  let st3 : State := hovState pbytes n (hovExtra3 extra pbytes i) i
  let st4 : State := hovState pbytes n (hovExtra4 extra pbytes i) i
  let st5 : State := hovState pbytes n (hovExtra5 extra pbytes i) i
  have hi64 : i < 2 ^ 64 := by omega
  have hExtra3 := hovExtra3_ok extra pbytes i hextra
  have hExtra4 := hovExtra4_ok extra pbytes i hextra
  have hExtra5 := hovExtra5_ok extra pbytes i hextra
  have hvec : runTask p o (F + 6) (.expr st0 hovEVecExpr) =
      .ev (.ok (hovVecVal pbytes i) st0) := by
    have h := runHov_vecExpr p o (F + 6) pbytes n i st0 (by omega)
      (by rfl)
      (hovState_lookup0 pbytes n extra i hextra)
      (hovState_lookup2 pbytes n extra i hextra)
      hi64 hi32
    simpa [st0, hovVecVal] using h
  have heqRun : runTask p o (F + 5) (.expr st3 hovEEqExpr) =
      .ev (.ok (hovEqVal pbytes i) st3) := by
    have h3 : Env.lookup st3.env 3 =
        some ⟨3, .vector Ty.u8 (hovLanes pbytes i), .const⟩ := by
      simpa [st3, hovState, hovExtra3, hovVecVal] using
        hovEnv_lookup_front3 n extra i (hovVecVal pbytes i)
    have h := runHov_eqExpr p o (F + 5) pbytes i st3 (by omega) h3
    simpa [st3, hovEqVal] using h
  have hbitsRun : runTask p o (F + 4) (.expr st4 hovEBitsExpr) =
      .ev (.ok (hovBitsVal pbytes i) st4) := by
    have h4 : Env.lookup st4.env 4 =
        some ⟨4, .vector .bool (hovBoolLanes (hovLanePred pbytes i)), .const⟩ := by
      simpa [st4, hovState, hovExtra4, hovExtra3, hovEqVal] using
        hovEnv_lookup_front4 n (hovExtra3 extra pbytes i) i
          (hovEqVal pbytes i)
    have h := runHov_bitsExpr p o (F + 4) pbytes i st4 (by omega) h4
    simpa [st4, hovBitsVal] using h
  have hst5eq : ({ st4 with
      env := ⟨5, hovBitsVal pbytes i, .const⟩ :: st4.env } : State) = st5 := rfl
  have hdecl5 : runTask p o (F + 5)
      (.stmt st4 (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt)) = r := by
    have hbody : runTask p o (F + 4)
        (.stmt { st4 with
          env := ⟨5, hovBitsVal pbytes i, .const⟩ :: st4.env }
          hovEIfStmt) = r := by
      simpa [hst5eq] using hif
    have h := runTask_stmt_decl p o (F + 4) st4 s100 .const 5 Ty.u32
      hovEBitsExpr hovEIfStmt (hovBitsVal pbytes i) st4 r hbitsRun hbody
    simpa using h
  have hst4eq : ({ st3 with
      env := ⟨4, hovEqVal pbytes i, .const⟩ :: st3.env } : State) = st4 := rfl
  have hdecl4 : runTask p o (F + 6)
      (.stmt st3
        (.decl s100 .const 4 (.vector 32 .bool) hovEEqExpr
          (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt))) = r := by
    have hbody : runTask p o (F + 5)
        (.stmt { st3 with
          env := ⟨4, hovEqVal pbytes i, .const⟩ :: st3.env }
          (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt)) = r := by
      simpa [hst4eq] using hdecl5
    have h := runTask_stmt_decl p o (F + 5) st3 s100 .const 4
      (.vector 32 .bool) hovEEqExpr
      (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt)
      (hovEqVal pbytes i) st3 r heqRun hbody
    simpa using h
  have hst3eq : ({ st0 with
      env := ⟨3, hovVecVal pbytes i, .const⟩ :: st0.env } : State) = st3 := rfl
  have hdecl3 : runTask p o (F + 7)
      (.stmt st0 hovEBody1) = r := by
    have hbody : runTask p o (F + 6)
        (.stmt { st0 with
          env := ⟨3, hovVecVal pbytes i, .const⟩ :: st0.env }
          (.decl s100 .const 4 (.vector 32 .bool) hovEEqExpr
            (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt))) = r := by
      simpa [hst3eq] using hdecl4
    have h := runTask_stmt_decl p o (F + 6) st0 s100 .const 3
      (.vector 32 Ty.u8) hovEVecExpr
      (.decl s100 .const 4 (.vector 32 .bool) hovEEqExpr
        (.decl s100 .const 5 Ty.u32 hovEBitsExpr hovEIfStmt))
      (hovVecVal pbytes i) st0 r hvec hbody
    rw [show F + 7 = (F + 6) + 1 by omega]
    simpa [hovEBody1] using h
  simpa [st0] using hdecl3

private theorem runHovFullBody1_return (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hF : 100 ≤ F) (hextra : hovExtraOk extra)
    (hi32 : i + 32 ≤ n) (hbound : n + 32 < 2 ^ 64)
    (hhit : hovRangeHit pbytes i 32 = true) :
    runTask p o (F + 8)
        (.stmt (hovState pbytes n extra i) hovEFullBody1) =
      .ex (.returned (.scalar (.bool true))
        (hovState pbytes n (hovExtra5 extra pbytes i) i)) := by
  let st0 : State := hovState pbytes n extra i
  let st5 : State := hovState pbytes n (hovExtra5 extra pbytes i) i
  have hExtra5 := hovExtra5_ok extra pbytes i hextra
  have hbitsNe : hovBits pbytes i ≠ 0 := by
    intro hz
    have hfalse := (hovBits_eq_zero_iff pbytes i).mp hz
    rw [hovBlockAny pbytes i, hhit] at hfalse
    exact Bool.noConfusion hfalse
  have hcond : runTask p o (F + 2) (.expr st5 hovEIfCond) =
      .ev (.ok (.scalar (.bool true)) st5) := by
    have h5 : Env.lookup st5.env 5 =
        some ⟨5, .scalar (.int false 32 (hovBits pbytes i)), .const⟩ := by
      simpa [st5, hovState, hovExtra5, hovBitsVal] using
        hovEnv_lookup_front5 n (hovExtra4 extra pbytes i) i
          (hovBitsVal pbytes i)
    have h := runHov_ifCond p o (F + 2) st5 (hovBits pbytes i) (by omega) h5
    simpa [decide_eq_true hbitsNe] using h
  have hbranch : runTask p o (F + 2) (.stmt st5 hovERetTrue) =
      .ex (.returned (.scalar (.bool true)) st5) :=
    runRetTrue p o (F + 2) st5 (by omega)
  have hite : runTask p o (F + 3)
      (.stmt st5 (.ite s100 hovEIfCond hovERetTrue hovESkip)) =
      .ex (.returned (.scalar (.bool true)) st5) :=
    runTask_stmt_ite_true p o (F + 2) st5 s100 hovEIfCond hovERetTrue hovESkip
      (.ex (.returned (.scalar (.bool true)) st5)) hcond hbranch
  have hif : runTask p o (F + 4) (.stmt st5 hovEIfStmt) =
      .ex (.returned (.scalar (.bool true)) st5) := by
    have h := runTask_stmt_seq_returned p o (F + 3) st5 s100
      (.ite s100 hovEIfCond hovERetTrue hovESkip) hovESkip
      (.scalar (.bool true)) st5 (by simpa using hite)
    simpa [hovEIfStmt] using h
  have hbody1 := runHovBody1_decls p o F pbytes n extra i hF hextra hi32
    hbound (.ex (.returned (.scalar (.bool true)) st5)) (by simpa [st5] using hif)
  have hseq := runTask_stmt_seq_returned p o (F + 7) st0 s100
    hovEBody1 hovECont1 (.scalar (.bool true)) st5
    (by simpa [st0, st5] using hbody1)
  rw [show F + 8 = (F + 7) + 1 by omega]
  simpa [hovEFullBody1, st0, st5] using hseq

private theorem runHovFullBody1_normal (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hF : 100 ≤ F) (hextra : hovExtraOk extra)
    (hi32 : i + 32 ≤ n) (hbound : n + 32 < 2 ^ 64)
    (hhit : hovRangeHit pbytes i 32 = false) :
    runTask p o (F + 8)
        (.stmt (hovState pbytes n extra i) hovEFullBody1) =
      .ex (.normal
        (hovState pbytes n (hovExtra5 extra pbytes i) (i + 32))) := by
  let st0 : State := hovState pbytes n extra i
  let st5 : State := hovState pbytes n (hovExtra5 extra pbytes i) i
  let st6 : State := hovState pbytes n (hovExtra5 extra pbytes i) (i + 32)
  have hExtra5 := hovExtra5_ok extra pbytes i hextra
  have hi64 : i < 2 ^ 64 := by omega
  have hsafe : i + 32 < 2 ^ 64 := by omega
  have hbitsZero : hovBits pbytes i = 0 := by
    apply (hovBits_eq_zero_iff pbytes i).mpr
    rw [hovBlockAny pbytes i, hhit]
  have hcond : runTask p o (F + 2) (.expr st5 hovEIfCond) =
      .ev (.ok (.scalar (.bool false)) st5) := by
    have h5 : Env.lookup st5.env 5 =
        some ⟨5, .scalar (.int false 32 (hovBits pbytes i)), .const⟩ := by
      simpa [st5, hovState, hovExtra5, hovBitsVal] using
        hovEnv_lookup_front5 n (hovExtra4 extra pbytes i) i
          (hovBitsVal pbytes i)
    have h := runHov_ifCond p o (F + 2) st5 (hovBits pbytes i) (by omega) h5
    have hdec : decide (hovBits pbytes i ≠ 0) = false := by
      simp [hbitsZero]
    simpa [hdec] using h
  have hbranch : runTask p o (F + 2) (.stmt st5 hovESkip) =
      .ex (.normal st5) := runSkip p o (F + 2) st5 (by omega)
  have hite : runTask p o (F + 3)
      (.stmt st5 (.ite s100 hovEIfCond hovERetTrue hovESkip)) =
      .ex (.normal st5) :=
    runTask_stmt_ite_false p o (F + 2) st5 s100 hovEIfCond hovERetTrue hovESkip
      (.ex (.normal st5)) hcond hbranch
  have hif : runTask p o (F + 4) (.stmt st5 hovEIfStmt) =
      .ex (.normal st5) := by
    have hsk := runSkip p o (F + 3) st5 (by omega)
    have h := runTask_stmt_seq p o (F + 3) st5 s100
      (.ite s100 hovEIfCond hovERetTrue hovESkip) hovESkip st5
      (.ex (.normal st5)) (by simpa using hite) hsk
    simpa [hovEIfStmt] using h
  have hbody1 := runHovBody1_decls p o F pbytes n extra i hF hextra hi32
    hbound (.ex (.normal st5)) (by simpa [st5] using hif)
  have hbody1' : runTask p o (F + 7) (.stmt st0 hovEBody1) =
      .ex (.normal st5) := by simpa [st0, st5] using hbody1
  have h2 : Env.lookup st5.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ :=
    hovState_lookup2 pbytes n (hovExtra5 extra pbytes i) i hExtra5
  have hrhs := runHov_rhs1 p o (F + 5) st5 i (by omega) h2 hsafe
  have hassign : Env.assign? st5.env 2 (.scalar (.int false 64 (i + 32))) =
      .ok (hovEnv n (hovExtra5 extra pbytes i) (i + 32)) := by
    simpa [st5, hovState] using
      hovEnv_assign n (hovExtra5 extra pbytes i) i (i + 32) hExtra5
  have hass := runTask_stmt_assign p o (F + 5) st5 s100 2
    (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32))
    (.scalar (.int false 64 (i + 32))) st5
    (hovEnv n (hovExtra5 extra pbytes i) (i + 32)) hrhs hassign
  have hasseq : ({ st5 with
      env := hovEnv n (hovExtra5 extra pbytes i) (i + 32) } : State) = st6 := rfl
  have hsk := runSkip p o (F + 6) st6 (by omega)
  have hcont : runTask p o (F + 7)
      (.stmt st5 hovECont1) = .ex (.normal st6) := by
    have h := runTask_stmt_seq p o (F + 6) st5 s100
      (.assign s100 2
        (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 32)))
      hovESkip st6 (.ex (.normal st6)) (by simpa [hasseq] using hass) hsk
    simpa [hovECont1] using h
  have hseq := runTask_stmt_seq p o (F + 7) st0 s100
    hovEBody1 hovECont1 st5 (.ex (.normal st6)) hbody1' hcont
  rw [show F + 8 = (F + 7) + 1 by omega]
  simpa [hovEFullBody1, st0, st6] using hseq

private theorem runHovFullBody2_return (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hF : 100 ≤ F) (hextra : hovExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hhit : hovNoncharByte (pbytes i) = true) :
    runTask p o (F + 6)
        (.stmt (hovState pbytes n extra i) hovEFullBody2) =
      .ex (.returned (.scalar (.bool true))
        (hovState pbytes n extra i)) := by
  let st : State := hovState pbytes n extra i
  have hi64 : i < 2 ^ 64 := by omega
  have hcond : runTask p o (F + 3) (.expr st hovEIf2Cond) =
      .ev (.ok (.scalar (.bool true)) st) := by
    have h := runHov_if2Cond p o (F + 3) pbytes n i st (by omega)
      (by rfl)
      (hovState_lookup0 pbytes n extra i hextra)
      (hovState_lookup2 pbytes n extra i hextra)
      hi64 hin
    simpa [hhit] using h
  have hbranch : runTask p o (F + 3) (.stmt st hovERetTrue) =
      .ex (.returned (.scalar (.bool true)) st) :=
    runRetTrue p o (F + 3) st (by omega)
  have hite : runTask p o (F + 4)
      (.stmt st (.ite s100 hovEIf2Cond hovERetTrue hovESkip)) =
      .ex (.returned (.scalar (.bool true)) st) :=
    runTask_stmt_ite_true p o (F + 3) st s100 hovEIf2Cond hovERetTrue hovESkip
      (.ex (.returned (.scalar (.bool true)) st)) hcond hbranch
  have hif2 : runTask p o (F + 5) (.stmt st hovEIf2Stmt) =
      .ex (.returned (.scalar (.bool true)) st) := by
    have h := runTask_stmt_seq_returned p o (F + 4) st s100
      (.ite s100 hovEIf2Cond hovERetTrue hovESkip) hovESkip
      (.scalar (.bool true)) st (by simpa using hite)
    simpa [hovEIf2Stmt] using h
  have hseq := runTask_stmt_seq_returned p o (F + 5) st s100
    hovEIf2Stmt hovECont2 (.scalar (.bool true)) st hif2
  rw [show F + 6 = (F + 5) + 1 by omega]
  simpa [hovEFullBody2, st] using hseq

private theorem runHovFullBody2_normal (p : Program) (o : ExternOracle)
    (F : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hF : 100 ≤ F) (hextra : hovExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hhit : hovNoncharByte (pbytes i) = false) :
    runTask p o (F + 6)
        (.stmt (hovState pbytes n extra i) hovEFullBody2) =
      .ex (.normal (hovState pbytes n extra (i + 1))) := by
  let st : State := hovState pbytes n extra i
  let st1 : State := hovState pbytes n extra (i + 1)
  have hi64 : i < 2 ^ 64 := by omega
  have hsafe : i + 1 < 2 ^ 64 := by omega
  have hcond : runTask p o (F + 3) (.expr st hovEIf2Cond) =
      .ev (.ok (.scalar (.bool false)) st) := by
    have h := runHov_if2Cond p o (F + 3) pbytes n i st (by omega)
      (by rfl)
      (hovState_lookup0 pbytes n extra i hextra)
      (hovState_lookup2 pbytes n extra i hextra)
      hi64 hin
    simpa [hhit] using h
  have hbranch : runTask p o (F + 3) (.stmt st hovESkip) =
      .ex (.normal st) := runSkip p o (F + 3) st (by omega)
  have hite : runTask p o (F + 4)
      (.stmt st (.ite s100 hovEIf2Cond hovERetTrue hovESkip)) =
      .ex (.normal st) :=
    runTask_stmt_ite_false p o (F + 3) st s100 hovEIf2Cond hovERetTrue hovESkip
      (.ex (.normal st)) hcond hbranch
  have hif2 : runTask p o (F + 5) (.stmt st hovEIf2Stmt) =
      .ex (.normal st) := by
    have hsk := runSkip p o (F + 4) st (by omega)
    have h := runTask_stmt_seq p o (F + 4) st s100
      (.ite s100 hovEIf2Cond hovERetTrue hovESkip) hovESkip st
      (.ex (.normal st)) (by simpa using hite) hsk
    simpa [hovEIf2Stmt] using h
  have h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ :=
    hovState_lookup2 pbytes n extra i hextra
  have hrhs := runHov_rhs2 p o (F + 3) st i (by omega) h2 hsafe
  have hassign : Env.assign? st.env 2 (.scalar (.int false 64 (i + 1))) =
      .ok (hovEnv n extra (i + 1)) := by
    simpa [st, hovState] using hovEnv_assign n extra i (i + 1) hextra
  have hass := runTask_stmt_assign p o (F + 3) st s100 2
    (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 1))
    (.scalar (.int false 64 (i + 1))) st (hovEnv n extra (i + 1))
    hrhs hassign
  have hasseq : ({ st with env := hovEnv n extra (i + 1) } : State) = st1 := rfl
  have hsk := runSkip p o (F + 4) st1 (by omega)
  have hcont : runTask p o (F + 5) (.stmt st hovECont2) =
      .ex (.normal st1) := by
    have h := runTask_stmt_seq p o (F + 4) st s100
      (.assign s100 2
        (.binop s100 Ty.u64 .add hovEIExpr (.intLit s100 Ty.u64 1)))
      hovESkip st1 (.ex (.normal st1)) (by simpa [hasseq] using hass) hsk
    simpa [hovECont2] using h
  have hseq := runTask_stmt_seq p o (F + 5) st s100
    hovEIf2Stmt hovECont2 st (.ex (.normal st1)) hif2 hcont
  rw [show F + 6 = (F + 5) + 1 by omega]
  simpa [hovEFullBody2, st, st1] using hseq

/-! ## Range splitting and arbitrary-fuel body steps -/

private theorem list_any_congr {α : Type} (l : List α) {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp)
      have htail : ∀ y ∈ xs, f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      simp [hx, ih htail]

private theorem hovRangeHit_add (pbytes : Nat → UInt8) (start a b : Nat) :
    hovRangeHit pbytes start (a + b) =
      (hovRangeHit pbytes start a ||
        hovRangeHit pbytes (start + a) b) := by
  unfold hovRangeHit
  rw [List.range_add, List.any_append, List.any_map]
  apply congrArg (fun z =>
    (List.range a).any (fun j => hovNoncharByte (pbytes (start + j))) || z)
  apply list_any_congr
  intro x hx
  simp only [Function.comp_def]
  have hidx : start + (a + x) = start + a + x := by omega
  rw [hidx]

private theorem hovRangeHit_one (pbytes : Nat → UInt8) (i : Nat) :
    hovRangeHit pbytes i 1 = hovNoncharByte (pbytes i) := by
  unfold hovRangeHit
  simp

private def hovEnd (n : Nat) : Nat := (n / 32) * 32

private theorem hovEnd_le (n : Nat) : hovEnd n ≤ n := by
  unfold hovEnd
  have hmod := Nat.div_add_mod n 32
  have hrem := Nat.mod_lt n (by decide : 0 < 32)
  omega

private theorem runHovFullBody1_return_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 108 ≤ fuel) (hextra : hovExtraOk extra)
    (hi32 : i + 32 ≤ n) (hbound : n + 32 < 2 ^ 64)
    (hhit : hovRangeHit pbytes i 32 = true) :
    runTask p o fuel
        (.stmt (hovState pbytes n extra i) hovEFullBody1) =
      .ex (.returned (.scalar (.bool true))
        (hovState pbytes n (hovExtra5 extra pbytes i) i)) := by
  obtain ⟨F, hF⟩ : ∃ F, fuel = F + 8 := ⟨fuel - 8, by omega⟩
  rw [hF]
  exact runHovFullBody1_return p o F pbytes n extra i (by omega) hextra
    hi32 hbound hhit

private theorem runHovFullBody1_normal_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 108 ≤ fuel) (hextra : hovExtraOk extra)
    (hi32 : i + 32 ≤ n) (hbound : n + 32 < 2 ^ 64)
    (hhit : hovRangeHit pbytes i 32 = false) :
    runTask p o fuel
        (.stmt (hovState pbytes n extra i) hovEFullBody1) =
      .ex (.normal
        (hovState pbytes n (hovExtra5 extra pbytes i) (i + 32))) := by
  obtain ⟨F, hF⟩ : ∃ F, fuel = F + 8 := ⟨fuel - 8, by omega⟩
  rw [hF]
  exact runHovFullBody1_normal p o F pbytes n extra i (by omega) hextra
    hi32 hbound hhit

private theorem runHovFullBody2_return_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 106 ≤ fuel) (hextra : hovExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hhit : hovNoncharByte (pbytes i) = true) :
    runTask p o fuel
        (.stmt (hovState pbytes n extra i) hovEFullBody2) =
      .ex (.returned (.scalar (.bool true))
        (hovState pbytes n extra i)) := by
  obtain ⟨F, hF⟩ : ∃ F, fuel = F + 6 := ⟨fuel - 6, by omega⟩
  rw [hF]
  exact runHovFullBody2_return p o F pbytes n extra i (by omega) hextra
    hbound hin hhit

private theorem runHovFullBody2_normal_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 106 ≤ fuel) (hextra : hovExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hhit : hovNoncharByte (pbytes i) = false) :
    runTask p o fuel
        (.stmt (hovState pbytes n extra i) hovEFullBody2) =
      .ex (.normal (hovState pbytes n extra (i + 1))) := by
  obtain ⟨F, hF⟩ : ∃ F, fuel = F + 6 := ⟨fuel - 6, by omega⟩
  rw [hF]
  exact runHovFullBody2_normal p o F pbytes n extra i (by omega) hextra
    hbound hin hhit

private theorem runFirstLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 32 < 2 ^ 64) :
    ∀ (k i : Nat) (extra : Env),
      i + 32 * k = hovEnd n →
      hovExtraOk extra →
      ∀ (fuel : Nat), 150 + k ≤ fuel →
      ∀ (hit : Bool), hit = hovRangeHit pbytes i (32 * k) →
        match hit with
        | true =>
            ∃ st', st'.defers = [] ∧
              runTask p o fuel
                (.loop (hovState pbytes n extra i)
                  hovECond1 none hovEFullBody1) =
              .ex (.returned (.scalar (.bool true)) st')
        | false =>
            ∃ extra', hovExtraOk extra' ∧
              runTask p o fuel
                (.loop (hovState pbytes n extra i)
                  hovECond1 none hovEFullBody1) =
              .ex (.normal
                (hovState pbytes n extra' (i + 32 * k))) := by
  intro k
  induction k with
  | zero =>
      intro i extra hieq hextra fuel hfuel hit hhit
      have hi_eq : i = hovEnd n := by omega
      have hnot : ¬ i + 32 ≤ n := by
        have hmod := Nat.div_add_mod n 32
        have hrem := Nat.mod_lt n (by decide : 0 < 32)
        have hle := hovEnd_le n
        unfold hovEnd at hi_eq
        omega
      have hsafe : i + 32 < 2 ^ 64 := by
        have hle := hovEnd_le n
        omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hcond0 := runHov_cond1 p o F (hovState pbytes n extra i) n i
        (by omega)
        (hovState_lookup1 pbytes n extra i hextra)
        (hovState_lookup2 pbytes n extra i hextra) hsafe
      have hcond : runTask p o F
          (.expr (hovState pbytes n extra i) hovECond1) =
          .ev (.ok (.scalar (.bool false)) (hovState pbytes n extra i)) := by
        simpa [decide_eq_false hnot] using hcond0
      have hloop := runTask_loop_false p o F
        (hovState pbytes n extra i) hovECond1 hovEFullBody1 hcond
      have hrange0 : hovRangeHit pbytes i (32 * 0) = false := by
        simp [hovRangeHit]
      have hhitF : hit = false := by
        rw [hhit, hrange0]
      rw [hhitF]
      refine ⟨extra, hextra, ?_⟩
      have hidx : i + 32 * 0 = i := by omega
      rw [hidx]
      exact hloop
  | succ j ih =>
      intro i extra hieq hextra fuel hfuel hit hhit
      have hi32 : i + 32 ≤ n := by
        have hle := hovEnd_le n
        omega
      have hsafe : i + 32 < 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hF : 150 + j ≤ F := by omega
      have hF108 : 108 ≤ F := by omega
      have hExtra5 := hovExtra5_ok extra pbytes i hextra
      have hieqNext : (i + 32) + 32 * j = hovEnd n := by omega
      have hcond0 := runHov_cond1 p o F (hovState pbytes n extra i) n i
        (by omega)
        (hovState_lookup1 pbytes n extra i hextra)
        (hovState_lookup2 pbytes n extra i hextra) hsafe
      have hcondTrue : runTask p o F
          (.expr (hovState pbytes n extra i) hovECond1) =
          .ev (.ok (.scalar (.bool true)) (hovState pbytes n extra i)) := by
        simpa [decide_eq_true hi32] using hcond0
      have hsplit : hovRangeHit pbytes i (32 * (j + 1)) =
          (hovRangeHit pbytes i 32 ||
            hovRangeHit pbytes (i + 32) (32 * j)) := by
        rw [show 32 * (j + 1) = 32 + 32 * j by omega, hovRangeHit_add]
      cases hb : hovRangeHit pbytes i 32
      · cases hr : hovRangeHit pbytes (i + 32) (32 * j)
        · -- block false, rest false
          have hhitF : hit = false := by
            rw [hhit, hsplit, hb, hr]
            rfl
          rw [hhitF]
          have hbody := runHovFullBody1_normal_any p o F pbytes n extra i
            hF108 hextra hi32 hbound hb
          have hstep := runTask_loop_normal p o F
            (hovState pbytes n extra i) hovECond1 hovEFullBody1
            (hovState pbytes n (hovExtra5 extra pbytes i) (i + 32))
            hcondTrue hbody
          rw [hstep]
          have hrec := ih (i + 32) (hovExtra5 extra pbytes i)
            hieqNext hExtra5 F hF false hr.symm
          rcases hrec with ⟨extra', hExtra', hrun⟩
          refine ⟨extra', hExtra', ?_⟩
          rw [show i + 32 * (j + 1) = (i + 32) + 32 * j by omega]
          exact hrun
        · -- block false, rest true
          have hhitT : hit = true := by
            rw [hhit, hsplit, hb, hr]
            rfl
          rw [hhitT]
          have hbody := runHovFullBody1_normal_any p o F pbytes n extra i
            hF108 hextra hi32 hbound hb
          have hstep := runTask_loop_normal p o F
            (hovState pbytes n extra i) hovECond1 hovEFullBody1
            (hovState pbytes n (hovExtra5 extra pbytes i) (i + 32))
            hcondTrue hbody
          rw [hstep]
          have hrec := ih (i + 32) (hovExtra5 extra pbytes i)
            hieqNext hExtra5 F hF true hr.symm
          rcases hrec with ⟨st', hdef, hrun⟩
          exact ⟨st', hdef, hrun⟩
      · -- block true
        have hhitT : hit = true := by
          rw [hhit, hsplit, hb]
          rfl
        rw [hhitT]
        have hbody := runHovFullBody1_return_any p o F pbytes n extra i
          hF108 hextra hi32 hbound hb
        have hstep := runTask_loop_returned p o F
          (hovState pbytes n extra i) hovECond1 hovEFullBody1
          (.scalar (.bool true))
          (hovState pbytes n (hovExtra5 extra pbytes i) i)
          hcondTrue hbody
        exact ⟨hovState pbytes n (hovExtra5 extra pbytes i) i, rfl, hstep⟩

private theorem runTailLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 32 < 2 ^ 64) :
    ∀ (k i : Nat) (extra : Env),
      i + k = n →
      hovExtraOk extra →
      ∀ (fuel : Nat), 150 + k ≤ fuel →
      ∀ (hit : Bool), hit = hovRangeHit pbytes i k →
        match hit with
        | true =>
            ∃ st', st'.defers = [] ∧
              runTask p o fuel
                (.loop (hovState pbytes n extra i)
                  hovECond2 none hovEFullBody2) =
              .ex (.returned (.scalar (.bool true)) st')
        | false =>
            runTask p o fuel
              (.loop (hovState pbytes n extra i)
                hovECond2 none hovEFullBody2) =
            .ex (.normal (hovState pbytes n extra n)) := by
  intro k
  induction k with
  | zero =>
      intro i extra hik hextra fuel hfuel hit hhit
      have hin_eq : i = n := by omega
      subst i
      have hnot : ¬ n < n := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hcond0 := runHov_cond2 p o F (hovState pbytes n extra n) n n
        (by omega)
        (hovState_lookup1 pbytes n extra n hextra)
        (hovState_lookup2 pbytes n extra n hextra)
      have hcond : runTask p o F
          (.expr (hovState pbytes n extra n) hovECond2) =
          .ev (.ok (.scalar (.bool false)) (hovState pbytes n extra n)) := by
        simpa [decide_eq_false hnot] using hcond0
      have hloop := runTask_loop_false p o F
        (hovState pbytes n extra n) hovECond2 hovEFullBody2 hcond
      have hrange0 : hovRangeHit pbytes n 0 = false := by
        simp [hovRangeHit]
      have hhitF : hit = false := by
        rw [hhit, hrange0]
      rw [hhitF]
      exact hloop
  | succ j ih =>
      intro i extra hik hextra fuel hfuel hit hhit
      have hin : i < n := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hbound := hbound
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hF : 150 + j ≤ F := by omega
      have hF106 : 106 ≤ F := by omega
      have hieqNext : (i + 1) + j = n := by omega
      have hcond0 := runHov_cond2 p o F (hovState pbytes n extra i) n i
        (by omega)
        (hovState_lookup1 pbytes n extra i hextra)
        (hovState_lookup2 pbytes n extra i hextra)
      have hcondTrue : runTask p o F
          (.expr (hovState pbytes n extra i) hovECond2) =
          .ev (.ok (.scalar (.bool true)) (hovState pbytes n extra i)) := by
        simpa [decide_eq_true hin] using hcond0
      have hsplit : hovRangeHit pbytes i (j + 1) =
          (hovNoncharByte (pbytes i) || hovRangeHit pbytes (i + 1) j) := by
        rw [show j + 1 = 1 + j by omega, hovRangeHit_add, hovRangeHit_one]
      cases hb : hovNoncharByte (pbytes i)
      · cases hr : hovRangeHit pbytes (i + 1) j
        · -- byte false, rest false
          have hhitF : hit = false := by
            rw [hhit, hsplit, hb, hr]
            rfl
          rw [hhitF]
          have hbody := runHovFullBody2_normal_any p o F pbytes n extra i
            hF106 hextra hbound hin hb
          have hstep := runTask_loop_normal p o F
            (hovState pbytes n extra i) hovECond2 hovEFullBody2
            (hovState pbytes n extra (i + 1)) hcondTrue hbody
          rw [hstep]
          have hrec := ih (i + 1) extra hieqNext hextra F hF false hr.symm
          exact hrec
        · -- byte false, rest true
          have hhitT : hit = true := by
            rw [hhit, hsplit, hb, hr]
            rfl
          rw [hhitT]
          have hbody := runHovFullBody2_normal_any p o F pbytes n extra i
            hF106 hextra hbound hin hb
          have hstep := runTask_loop_normal p o F
            (hovState pbytes n extra i) hovECond2 hovEFullBody2
            (hovState pbytes n extra (i + 1)) hcondTrue hbody
          rw [hstep]
          have hrec := ih (i + 1) extra hieqNext hextra F hF true hr.symm
          rcases hrec with ⟨st', hdef, hrun⟩
          exact ⟨st', hdef, hrun⟩
      · -- byte true
        have hhitT : hit = true := by
          rw [hhit, hsplit, hb]
          rfl
        rw [hhitT]
        have hbody := runHovFullBody2_return_any p o F pbytes n extra i
          hF106 hextra hbound hin hb
        have hstep := runTask_loop_returned p o F
          (hovState pbytes n extra i) hovECond2 hovEFullBody2
          (.scalar (.bool true)) (hovState pbytes n extra i)
          hcondTrue hbody
        exact ⟨hovState pbytes n extra i, rfl, hstep⟩

private theorem hasNoncharByteModel_split (pbytes : Nat → UInt8) (n : Nat) :
    hasNoncharByteModel pbytes n =
      (hovRangeHit pbytes 0 (hovEnd n) ||
        hovRangeHit pbytes (hovEnd n) (n - hovEnd n)) := by
  unfold hasNoncharByteModel
  have hn : n = hovEnd n + (n - hovEnd n) := by
    have hle := hovEnd_le n
    omega
  calc
    hovRangeHit pbytes 0 n
        = hovRangeHit pbytes 0 (hovEnd n + (n - hovEnd n)) :=
          congrArg (hovRangeHit pbytes 0) hn
    _ = (hovRangeHit pbytes 0 (hovEnd n) ||
          hovRangeHit pbytes (0 + hovEnd n) (n - hovEnd n)) :=
          hovRangeHit_add pbytes 0 (hovEnd n) (n - hovEnd n)
    _ = (hovRangeHit pbytes 0 (hovEnd n) ||
          hovRangeHit pbytes (hovEnd n) (n - hovEnd n)) := by simp

private def hovEntryState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { hovStartState pbytes n with env := hovParams n, defers := [] }

private theorem runHovBody (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 32 < 2 ^ 64) :
    ∃ v st', st'.defers = [] ∧
      runTask p o (200 + n)
        (.stmt (hovEntryState pbytes n) hovEBody) =
          .ex (.returned v st') ∧
      v = .scalar (.bool (hasNoncharByteModel pbytes n)) := by
  let stParam : State := hovEntryState pbytes n
  let st0 : State := hovState pbytes n [] 0
  have hinit : runTask p o (199 + n)
      (.expr stParam (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stParam) := by
    apply runTask_expr_eval'
    · simp [hovExprDepth]
      omega
    · simp [evalHovExpr, Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have hst0 : ({ stParam with
      env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env } : State) = st0 := rfl
  have hk0eq : 0 + 32 * (n / 32) = hovEnd n := by
    unfold hovEnd
    rw [Nat.zero_add, Nat.mul_comm]
  have hEndEq : 32 * (n / 32) = hovEnd n := by
    unfold hovEnd
    rw [Nat.mul_comm]
  have hExtra0 : hovExtraOk ([] : Env) := by
    simp [hovExtraOk, Env.lookup]
  have hfuel1 : 150 + n / 32 ≤ 197 + n := by
    have hdiv := Nat.div_le_self n 32
    omega
  have hloop1 := runFirstLoop p o pbytes n hbound (n / 32) 0 []
    hk0eq hExtra0 (197 + n) hfuel1
    (hovRangeHit pbytes 0 (32 * (n / 32))) rfl
  cases h1 : hovRangeHit pbytes 0 (32 * (n / 32))
  · -- first loop false, run tail loop
    have hloop1F : ∃ extra', hovExtraOk extra' ∧
        runTask p o (197 + n)
          (.loop st0 hovECond1 none hovEFullBody1) =
          .ex (.normal
            (hovState pbytes n extra' (0 + 32 * (n / 32)))) := by
      simpa [h1, st0] using hloop1
    rcases hloop1F with ⟨extra1, hExtra1, hloopRun1⟩
    let stEnd : State := hovState pbytes n extra1 (hovEnd n)
    have hloopRun1' : runTask p o (197 + n)
        (.loop st0 hovECond1 none hovEFullBody1) = .ex (.normal stEnd) := by
      have hidx : 0 + 32 * (n / 32) = hovEnd n := by
        rw [Nat.zero_add]
        exact hEndEq
      simpa [stEnd, hidx] using hloopRun1
    have hwhile1 : runTask p o (198 + n)
        (.stmt st0 hovEWhile1) = .ex (.normal stEnd) := by
      have h := runTask_stmt_while p o (197 + n) st0 s100 hovECond1
        none hovEFullBody1
      rw [show 198 + n = (197 + n) + 1 by omega]
      exact h.trans hloopRun1'
    have hk1eq : hovEnd n + (n - hovEnd n) = n := by
      have hle := hovEnd_le n
      omega
    have hfuel2 : 150 + (n - hovEnd n) ≤ 196 + n := by
      have hle := hovEnd_le n
      omega
    have htail := runTailLoop p o pbytes n hbound (n - hovEnd n)
      (hovEnd n) extra1 hk1eq hExtra1 (196 + n) hfuel2
      (hovRangeHit pbytes (hovEnd n) (n - hovEnd n)) rfl
    cases h2 : hovRangeHit pbytes (hovEnd n) (n - hovEnd n)
    · -- tail false: returns false
      let stEndN : State := hovState pbytes n extra1 n
      have htail0 : runTask p o (196 + n)
          (.loop stEnd hovECond2 none hovEFullBody2) =
          .ex (.normal stEndN) := by
        simpa [h2, stEnd, stEndN] using htail
      have hwhile2 : runTask p o (197 + n)
          (.stmt stEnd hovEWhile2) = .ex (.normal stEndN) := by
        have h := runTask_stmt_while p o (196 + n) stEnd s100 hovECond2
          none hovEFullBody2
        rw [show 197 + n = (196 + n) + 1 by omega]
        exact h.trans htail0
      have hretFalse := runRetFalse p o (197 + n) stEndN (by omega)
      have hrest : runTask p o (198 + n)
          (.stmt stEnd (.seq s100 hovEWhile2 hovERetFalse)) =
          .ex (.returned (.scalar (.bool false)) stEndN) := by
        rw [show 198 + n = (197 + n) + 1 by omega]
        exact runTask_stmt_seq p o (197 + n) stEnd s100
          hovEWhile2 hovERetFalse stEndN
          (.ex (.returned (.scalar (.bool false)) stEndN))
          hwhile2 hretFalse
      have hseqOuter : runTask p o (199 + n)
          (.stmt st0
            (.seq s100 hovEWhile1
              (.seq s100 hovEWhile2 hovERetFalse))) =
          .ex (.returned (.scalar (.bool false)) stEndN) := by
        rw [show 199 + n = (198 + n) + 1 by omega]
        exact runTask_stmt_seq p o (198 + n) st0 s100 hovEWhile1
          (.seq s100 hovEWhile2 hovERetFalse) stEnd
          (.ex (.returned (.scalar (.bool false)) stEndN))
          hwhile1 hrest
      have hbodyRun : runTask p o (200 + n)
          (.stmt stParam hovEBody) =
          .ex (.returned (.scalar (.bool false)) stEndN) := by
        have hbodyState : runTask p o (199 + n)
            (.stmt { stParam with
              env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
              (.seq s100 hovEWhile1
                (.seq s100 hovEWhile2 hovERetFalse))) =
            .ex (.returned (.scalar (.bool false)) stEndN) := by
          simpa [hst0] using hseqOuter
        have h := runTask_stmt_decl p o (199 + n) stParam s100 .var 2 Ty.u64
          (.intLit s100 Ty.u64 0)
          (.seq s100 hovEWhile1
            (.seq s100 hovEWhile2 hovERetFalse))
          (.scalar (.int false 64 0)) stParam
          (.ex (.returned (.scalar (.bool false)) stEndN)) hinit hbodyState
        rw [show 200 + n = (199 + n) + 1 by omega]
        simpa only [hovEBody, hovERetFalse] using h
      refine ⟨.scalar (.bool false), stEndN, ?_, hbodyRun, ?_⟩
      · simp [stEndN, hovState, initialState]
      · have h1' : hovRangeHit pbytes 0 (hovEnd n) = false := by
          simpa [hEndEq] using h1
        rw [hasNoncharByteModel_split, h1', h2]
        rfl
    · -- tail true: returns true
      have htailT : ∃ st', st'.defers = [] ∧
          runTask p o (196 + n)
            (.loop stEnd hovECond2 none hovEFullBody2) =
            .ex (.returned (.scalar (.bool true)) st') := by
        simpa [h2, stEnd] using htail
      rcases htailT with ⟨st', hdef, hrun⟩
      have hwhile2 : runTask p o (197 + n)
          (.stmt stEnd hovEWhile2) =
          .ex (.returned (.scalar (.bool true)) st') := by
        have h := runTask_stmt_while p o (196 + n) stEnd s100 hovECond2
          none hovEFullBody2
        rw [show 197 + n = (196 + n) + 1 by omega]
        exact h.trans hrun
      have hrest : runTask p o (198 + n)
          (.stmt stEnd (.seq s100 hovEWhile2 hovERetFalse)) =
          .ex (.returned (.scalar (.bool true)) st') := by
        rw [show 198 + n = (197 + n) + 1 by omega]
        exact runTask_stmt_seq_returned p o (197 + n) stEnd s100
          hovEWhile2 hovERetFalse (.scalar (.bool true)) st' hwhile2
      have hseqOuter : runTask p o (199 + n)
          (.stmt st0
            (.seq s100 hovEWhile1
              (.seq s100 hovEWhile2 hovERetFalse))) =
          .ex (.returned (.scalar (.bool true)) st') := by
        rw [show 199 + n = (198 + n) + 1 by omega]
        exact runTask_stmt_seq p o (198 + n) st0 s100 hovEWhile1
          (.seq s100 hovEWhile2 hovERetFalse) stEnd
          (.ex (.returned (.scalar (.bool true)) st')) hwhile1 hrest
      have hbodyRun : runTask p o (200 + n)
          (.stmt stParam hovEBody) =
          .ex (.returned (.scalar (.bool true)) st') := by
        have hbodyState : runTask p o (199 + n)
            (.stmt { stParam with
              env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
              (.seq s100 hovEWhile1
                (.seq s100 hovEWhile2 hovERetFalse))) =
            .ex (.returned (.scalar (.bool true)) st') := by
          simpa [hst0] using hseqOuter
        have h := runTask_stmt_decl p o (199 + n) stParam s100 .var 2 Ty.u64
          (.intLit s100 Ty.u64 0)
          (.seq s100 hovEWhile1
            (.seq s100 hovEWhile2 hovERetFalse))
          (.scalar (.int false 64 0)) stParam
          (.ex (.returned (.scalar (.bool true)) st')) hinit hbodyState
        rw [show 200 + n = (199 + n) + 1 by omega]
        simpa only [hovEBody, hovERetFalse] using h
      refine ⟨.scalar (.bool true), st', hdef, hbodyRun, ?_⟩
      have h1' : hovRangeHit pbytes 0 (hovEnd n) = false := by
        simpa [hEndEq] using h1
      rw [hasNoncharByteModel_split, h1', h2]
      rfl
  · -- first loop true: returns true
    have hloop1T : ∃ st', st'.defers = [] ∧
        runTask p o (197 + n)
          (.loop st0 hovECond1 none hovEFullBody1) =
          .ex (.returned (.scalar (.bool true)) st') := by
      simpa [h1, st0] using hloop1
    rcases hloop1T with ⟨st', hdef, hrun⟩
    have hwhile1 : runTask p o (198 + n)
        (.stmt st0 hovEWhile1) =
        .ex (.returned (.scalar (.bool true)) st') := by
      have h := runTask_stmt_while p o (197 + n) st0 s100 hovECond1
        none hovEFullBody1
      rw [show 198 + n = (197 + n) + 1 by omega]
      exact h.trans hrun
    have hseqOuter : runTask p o (199 + n)
        (.stmt st0
          (.seq s100 hovEWhile1
            (.seq s100 hovEWhile2 hovERetFalse))) =
        .ex (.returned (.scalar (.bool true)) st') := by
      rw [show 199 + n = (198 + n) + 1 by omega]
      exact runTask_stmt_seq_returned p o (198 + n) st0 s100
        hovEWhile1 (.seq s100 hovEWhile2 hovERetFalse)
        (.scalar (.bool true)) st' hwhile1
    have hbodyRun : runTask p o (200 + n)
        (.stmt stParam hovEBody) =
        .ex (.returned (.scalar (.bool true)) st') := by
      have hbodyState : runTask p o (199 + n)
          (.stmt { stParam with
            env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
            (.seq s100 hovEWhile1
              (.seq s100 hovEWhile2 hovERetFalse))) =
          .ex (.returned (.scalar (.bool true)) st') := by
        simpa [hst0] using hseqOuter
      have h := runTask_stmt_decl p o (199 + n) stParam s100 .var 2 Ty.u64
        (.intLit s100 Ty.u64 0)
        (.seq s100 hovEWhile1
          (.seq s100 hovEWhile2 hovERetFalse))
        (.scalar (.int false 64 0)) stParam
        (.ex (.returned (.scalar (.bool true)) st')) hinit hbodyState
      rw [show 200 + n = (199 + n) + 1 by omega]
      simpa only [hovEBody, hovERetFalse] using h
    refine ⟨.scalar (.bool true), st', hdef, hbodyRun, ?_⟩
    have h1' : hovRangeHit pbytes 0 (hovEnd n) = true := by
      simpa [hEndEq] using h1
    rw [hasNoncharByteModel_split, h1']
    rfl

theorem hasNoncharByte_program_denotation (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 32 < 2 ^ 64) :
    ∃ v st, call hasNoncharByteProgram ExternOracle.never (202 + n) 0
        [hovPVal, hovNVal n] (hovStartState pbytes n) = .ok v st ∧
      v = .scalar (.bool (hasNoncharByteModel pbytes n)) := by
  obtain ⟨v, st', hdef, hbody, hv⟩ :=
    runHovBody hasNoncharByteProgram ExternOracle.never pbytes n hbound
  let f := hasNoncharByteFunc
  let stCall := hovStartState pbytes n
  let stBlockStart : State :=
    { stCall with
      env := Env.ofParams f.params [hovPVal, hovNVal n], defers := [] }
  have hfunc : hasNoncharByteProgram.func? 0 = some f := by
    simp [hasNoncharByteProgram, f, hasNoncharByteFunc, Program.func?]
  have hparam : Env.ofParams f.params [hovPVal, hovNVal n] = hovParams n := rfl
  have hstBlockStart : stBlockStart = hovEntryState pbytes n := by
    simp [stBlockStart, stCall, hovStartState, hovEntryState, hparam]
  have hbodyStmt : runTask hasNoncharByteProgram ExternOracle.never (200 + n)
      (.stmt stBlockStart f.body) = .ex (.returned v st') := by
    have hf : f.body = hovEBody := hovBody_eq
    rw [hstBlockStart, hf]
    exact hbody
  have hbodyBlock : runTask hasNoncharByteProgram ExternOracle.never (201 + n)
      (.stmt stBlockStart (.block f.span f.body)) =
      .ex (.returned v { st' with defers := stBlockStart.defers }) := by
    have h := runTask_stmt_block_returned hasNoncharByteProgram ExternOracle.never
      (199 + n) stBlockStart f.span f.body v st' (by
        rw [show (199 + n) + 1 = 200 + n by omega]
        simpa [stBlockStart] using hbodyStmt) hdef
    rw [show 201 + n = (199 + n) + 2 by omega]
    exact h
  have hlen : ([hovPVal, hovNVal n] : List Val).length = f.params.length := by
    simp [f, hasNoncharByteFunc]
  have hty : v.hasTy f.ret = true := by
    rw [hv]
    simp [f, hasNoncharByteFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned hasNoncharByteProgram ExternOracle.never
    (201 + n) 0 [hovPVal, hovNVal n] stCall f v
    { st' with defers := stBlockStart.defers } hfunc hlen
    (by simpa [stBlockStart] using hbodyBlock) hty
  let finalSt : State := { st' with env := stCall.env, defers := stCall.defers }
  have hcall' : runTask hasNoncharByteProgram ExternOracle.never (202 + n)
      (.call 0 [hovPVal, hovNVal n] (hovStartState pbytes n)) =
      .run (.ok v finalSt) := by
    rw [show 202 + n = (201 + n) + 1 by omega]
    simpa [stCall, stBlockStart, finalSt] using hcall
  refine ⟨v, finalSt, ?_, hv⟩
  simp only [call]
  rw [hcall']
  rfl

theorem hasNoncharByte_program_wf : hasNoncharByteProgram.wf = true := by
  decide

theorem witness_hasNoncharByte_clean :
    hasNoncharByteModel (fun _ => 0x61) 8 = false := by
  decide

theorem witness_hasNoncharByte_tail :
    hasNoncharByteModel (fun i => if i = 5 then 0xBF else 0x61) 8 = true := by
  decide

theorem witness_hasNoncharByte_block :
    hasNoncharByteModel (fun i => if i = 33 then 0xB7 else 0x61) 64 = true := by
  decide

#print axioms hasNoncharByte_program_wf
#print axioms hasNoncharByte_program_denotation
#print axioms witness_hasNoncharByte_clean
#print axioms witness_hasNoncharByte_tail
#print axioms witness_hasNoncharByte_block

end Zjson.Theory.ZigSubset.SourceClosure
