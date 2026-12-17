import Zjson.Lowering.Pack.Step
import LeanLLVM.Semantics

namespace Zjson.Lowering.Pack

open LeanLLVM
open Zjson.Core (Expr Stmt Span LocalId)
open Zjson.Lowering.Emit

private theorem except_pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

private theorem except_map_error {α β : Type} (f : α → β) (e : LowerError) :
    (f <$> (Except.error e : Except LowerError α)) = Except.error e := rfl

private theorem except_map_ok {α β : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : Except LowerError α)) = Except.ok (f a) := rfl

private theorem except_bind_error {α β : Type} (e : LowerError) (f : α → Except LowerError β) :
    ((Except.error e : Except LowerError α) >>= f) = Except.error e := rfl

private theorem except_bind_ok {α β : Type} (a : α) (f : α → Except LowerError β) :
    ((Except.ok a : Except LowerError α) >>= f) = f a := rfl

/-- Emit the header phis for one local's components, in order. -/
def emitPhis (pre : String) (comps : List (String × Ty × Operand)) : LowerM Unit := do
  for comp in comps do
    let (r, ty, op) := comp
    emit (.phi r ty [(pre, op)])

/-- The loop header's phi plan with an explicit accumulator. -/
def loopPhiPlanFrom (pre : String) (env0 : List (Core.LocalId × Val))
    (acc : List (Core.LocalId × Val)) (phiIds : List Core.LocalId) :
    LowerM (List (Core.LocalId × Val)) :=
  phiIds.foldlM (init := acc) fun acc x => do
    match lookupEnv env0 x with
    | some v0 =>
        let comps ← phiOf x v0
        emitPhis pre comps
        let dv : Val :=
          match v0 with
          | .scalar _ _ =>
              match comps with
              | [(r, ty, _)] => .scalar ty (.reg r)
              | _ => v0
          | .slice _ _ =>
              match comps with
              | [(rp, _, _), (rl, _, _)] => .slice (.reg rp) (.reg rl)
              | _ => v0
        pure (acc ++ [(x, dv)])
    | none => pure acc

/-- The loop header's phi plan. -/
def loopPhiPlan (pre : String) (env0 : List (Core.LocalId × Val))
    (phiIds : List Core.LocalId) : LowerM (List (Core.LocalId × Val)) :=
  loopPhiPlanFrom pre env0 [] phiIds

/-- One entry of the latch's phi fixup. -/
def fixLoopEntry (headerIdx : Nat) (envBody : List (Core.LocalId × Val))
    (pv : Core.LocalId × Val) : LowerM Unit := do
  let x := pv.1
  match lookupEnv envBody x, pv.2 with
  | some ev, .scalar _ (.reg rd) =>
      match ev with
      | .scalar _ eo => fixPhi headerIdx rd eo
      | .slice _ _ => pure ()
  | some ev, .slice (.reg rp) (.reg rl) =>
      match ev with
      | .slice ep el =>
          fixPhi headerIdx rp ep
          fixPhi headerIdx rl el
      | .scalar _ _ => pure ()
  | _, _ => pure ()

/-- The latch's phi fixup for the whole plan. The `for` body is `lowerWhile`'s
inline match, so `fixLoopPhis_eq_inline` is verbatim. -/
def fixLoopPhis (headerIdx : Nat) (envBody : List (Core.LocalId × Val))
    (phiPlan : List (Core.LocalId × Val)) : LowerM Unit := do
  for pv in phiPlan do
    let x := pv.1
    match lookupEnv envBody x, pv.2 with
    | some ev, .scalar _ (.reg rd) =>
        match ev with
        | .scalar _ eo => fixPhi headerIdx rd eo
        | .slice _ _ => pure ()
    | some ev, .slice (.reg rp) (.reg rl) =>
        match ev with
        | .slice ep el =>
            fixPhi headerIdx rp ep
            fixPhi headerIdx rl el
        | .scalar _ _ => pure ()
    | _, _ => pure ()

/-- Exactly `n` target control steps, all of them jumps. -/
inductive Jumps : Nat → Function → State → State → Prop where
  | zero (f : Function) (s : State) : Jumps 0 f s s
  | step {n : Nat} {f : Function} {s s' s'' : State}
      (h : step noCalls f s = .jump s') (hs : Jumps n f s' s'') :
      Jumps (n + 1) f s s''

theorem lowerStmt_ite_run (s : Core.Span) (c : Core.Expr) (t e : Core.Stmt) (st : Build) :
    (lowerStmt (.ite s c t e)).run st =
      (match (freshBb.run st) with
       | .error err => .error err
       | .ok (thenBb, st1) =>
         match (freshBb.run st1) with
         | .error err => .error err
         | .ok (elseBb, st2) =>
           match (freshBb.run st2) with
           | .error err => .error err
           | .ok (joinBb, st3) =>
             match (lowerExpr c).run st3 with
             | .error err => .error err
             | .ok (vc, st4) =>
               match (fromExcept (expectScalar s vc)).run st4 with
               | .error err => .error err
               | .ok ((_, cop), st5) =>
                 match (terminate (.condbr cop thenBb elseBb)).run st5 with
                 | .error err => .error err
                 | .ok ((), st6) =>
                   match (pushNamed thenBb).run st6 with
                   | .error err => .error err
                   | .ok ((), st7) =>
                     match (lowerStmt t).run st7 with
                     | .error err => .error err
                     | .ok ((), st8) =>
                       match (ensureBlock.run st8) with
                       | .error err => .error err
                       | .ok ((), st9) =>
                         match (curName.run st9) with
                         | .error err => .error err
                         | .ok (thenEnd, st10) =>
                           match (terminate (.br joinBb)).run st10 with
                           | .error err => .error err
                           | .ok ((), st11) =>
                             match (pushNamed elseBb).run { st11 with env := st3.env } with
                             | .error err => .error err
                             | .ok ((), st12) =>
                               match (lowerStmt e).run st12 with
                               | .error err => .error err
                               | .ok ((), st13) =>
                                 match (ensureBlock.run st13) with
                                 | .error err => .error err
                                 | .ok ((), st14) =>
                                   match (curName.run st14) with
                                   | .error err => .error err
                                   | .ok (elseEnd, st15) =>
                                     match (terminate (.br joinBb)).run st15 with
                                     | .error err => .error err
                                     | .ok ((), st16) =>
                                       match (pushNamed joinBb).run st16 with
                                       | .error err => .error err
                                       | .ok ((), st17) =>
                                         match (mergeEnv s st3.env st8.env st13.env
                                             thenEnd elseEnd).run st17 with
                                         | .error err => .error err
                                         | .ok (merged, st18) =>
                                           .ok ((), { st18 with env := merged })) := by
  simp only [lowerStmt, lowerIte, bind_run, get_run, modify_run]
  cases h1 : freshBb.run st with
  | error e => simp only [h1]
  | ok p1 =>
    obtain ⟨thenBb, st1⟩ := p1
    simp only [h1]
    cases h2 : freshBb.run st1 with
    | error e => simp only [h2]
    | ok p2 =>
      obtain ⟨elseBb, st2⟩ := p2
      simp only [h2]
      cases h3 : freshBb.run st2 with
      | error e => simp only [h3]
      | ok p3 =>
        obtain ⟨joinBb, st3⟩ := p3
        simp only [h3]
        cases h4 : (lowerExpr c).run st3 with
        | error e => simp only [h4]
        | ok p4 =>
          obtain ⟨vc, st4⟩ := p4
          simp only [h4]
          cases h5 : (fromExcept (expectScalar s vc)).run st4 with
          | error e => simp only [h5]
          | ok p5 =>
            obtain ⟨⟨copTy, cop⟩, st5⟩ := p5
            simp only [h5]
            cases h6 : (terminate (.condbr cop thenBb elseBb)).run st5 with
            | error e => simp only [h6]
            | ok p6 =>
              obtain ⟨⟨⟩, st6⟩ := p6
              simp only [h6]
              cases h7 : (pushNamed thenBb).run st6 with
              | error e => simp only [h7]
              | ok p7 =>
                obtain ⟨⟨⟩, st7⟩ := p7
                simp only [h7]
                cases h8 : (lowerStmt t).run st7 with
                | error e => simp only [h8]
                | ok p8 =>
                  obtain ⟨⟨⟩, st8⟩ := p8
                  simp only [h8]
                  cases h9 : ensureBlock.run st8 with
                  | error e => simp only [h9]
                  | ok p9 =>
                    obtain ⟨⟨⟩, st9⟩ := p9
                    simp only [h9]
                    cases h10 : curName.run st9 with
                    | error e => simp only [h10]
                    | ok p10 =>
                      obtain ⟨thenEnd, st10⟩ := p10
                      simp only [h10]
                      cases h11 : (terminate (.br joinBb)).run st10 with
                      | error e => simp only [h11]
                      | ok p11 =>
                        obtain ⟨⟨⟩, st11⟩ := p11
                        simp only [h11]
                        cases h12 : (pushNamed elseBb).run { st11 with env := st3.env } with
                        | error e => simp only [h12]
                        | ok p12 =>
                          obtain ⟨⟨⟩, st12⟩ := p12
                          simp only [h12]
                          cases h13 : (lowerStmt e).run st12 with
                          | error e => simp only [h13]
                          | ok p13 =>
                            obtain ⟨⟨⟩, st13⟩ := p13
                            simp only [h13]
                            cases h14 : ensureBlock.run st13 with
                            | error e => simp only [h14]
                            | ok p14 =>
                              obtain ⟨⟨⟩, st14⟩ := p14
                              simp only [h14]
                              cases h15 : curName.run st14 with
                              | error e => simp only [h15]
                              | ok p15 =>
                                obtain ⟨elseEnd, st15⟩ := p15
                                simp only [h15]
                                cases h16 : (terminate (.br joinBb)).run st15 with
                                | error e => simp only [h16]
                                | ok p16 =>
                                  obtain ⟨⟨⟩, st16⟩ := p16
                                  simp only [h16]
                                  cases h17 : (pushNamed joinBb).run st16 with
                                  | error e => simp only [h17]
                                  | ok p17 =>
                                    obtain ⟨⟨⟩, st17⟩ := p17
                                    simp only [h17]
                                    cases h18 : (mergeEnv s st3.env st8.env st13.env
                                        thenEnd elseEnd).run st17 with
                                    | error e => simp only [h18]
                                    | ok p18 =>
                                      obtain ⟨merged, st18⟩ := p18
                                      simp only [h18]

theorem emitPhis_run_nil (pre : String) (st : Build) :
    (emitPhis pre []).run st = .ok ((), st) := by
  simp only [emitPhis] <;> rfl

theorem emitPhis_run_cons (pre : String) (c : String × Ty × Operand)
    (rest : List (String × Ty × Operand)) (st : Build) :
    (emitPhis pre (c :: rest)).run st =
      (match (emit (.phi c.1 c.2.1 [(pre, c.2.2)])).run st with
       | .error e => .error e
       | .ok ((), st1) => (emitPhis pre rest).run st1) := by
  simp only [emitPhis, List.forIn_cons, bind_run, pure_run]
  cases h : (emit (.phi c.1 c.2.1 [(pre, c.2.2)])).run st with
  | error e => rfl
  | ok q =>
      obtain ⟨⟨⟩, st1⟩ := q
      simp only [h]

theorem loopPhiPlanFrom_run_nil (pre : String) (env0 : List (Core.LocalId × Val))
    (acc : List (Core.LocalId × Val)) (st : Build) :
    (loopPhiPlanFrom pre env0 acc []).run st = .ok (acc, st) := by
  simp only [loopPhiPlanFrom, List.foldlM] <;> rfl

theorem loopPhiPlanFrom_run_cons (pre : String) (env0 : List (Core.LocalId × Val))
    (acc : List (Core.LocalId × Val)) (x : Core.LocalId)
    (xs : List Core.LocalId) (st : Build) :
    (loopPhiPlanFrom pre env0 acc (x :: xs)).run st =
      (match lookupEnv env0 x with
       | some v0 =>
         match (phiOf x v0).run st with
         | .error e => .error e
         | .ok (comps, st1) =>
           match (emitPhis pre comps).run st1 with
           | .error e => .error e
           | .ok ((), st2) =>
             (loopPhiPlanFrom pre env0
               (acc ++ [(x, (match v0 with
                 | .scalar _ _ =>
                   match comps with
                   | [(r, ty, _)] => .scalar ty (.reg r)
                   | _ => v0
                 | .slice _ _ =>
                   match comps with
                   | [(rp, _, _), (rl, _, _)] => .slice (.reg rp) (.reg rl)
                   | _ => v0))]) xs).run st2
       | none => (loopPhiPlanFrom pre env0 acc xs).run st) := by
  simp only [loopPhiPlanFrom, List.foldlM]
  cases h : lookupEnv env0 x with
  | none => simp only [h, bind_run, pure_run]
  | some v0 =>
      simp only [h, bind_run]
      cases h1 : (phiOf x v0).run st with
      | error e => simp only [h1]
      | ok p =>
          obtain ⟨comps, st1⟩ := p
          simp only [h1]
          cases h2 : (emitPhis pre comps).run st1 with
          | error e => simp only [h2]
          | ok q =>
              obtain ⟨⟨⟩, st2⟩ := q
              simp only [h2, pure_run]

theorem loopPhiPlan_eq (pre : String) (env0 : List (Core.LocalId × Val))
    (phiIds : List Core.LocalId) :
    loopPhiPlan pre env0 phiIds = loopPhiPlanFrom pre env0 [] phiIds := by
  rfl

theorem emitPhis_eq_for (pre : String) (comps : List (String × Ty × Operand)) :
    emitPhis pre comps =
      (for comp in comps do
        let (r, ty, op) := comp
        emit (.phi r ty [(pre, op)])) := by
  rfl

theorem loopPhiPlanFrom_eq_inline (pre : String) (env0 : List (Core.LocalId × Val))
    (acc : List (Core.LocalId × Val)) (phiIds : List Core.LocalId) :
    loopPhiPlanFrom pre env0 acc phiIds =
      (phiIds.foldlM (init := acc) fun acc x => do
        match lookupEnv env0 x with
        | some v0 =>
            let comps ← phiOf x v0
            for comp in comps do
              let (r, ty, op) := comp
              emit (.phi r ty [(pre, op)])
            let dv : Val :=
              match v0 with
              | .scalar _ _ =>
                  match comps with
                  | [(r, ty, _)] => .scalar ty (.reg r)
                  | _ => v0
              | .slice _ _ =>
                  match comps with
                  | [(rp, _, _), (rl, _, _)] => .slice (.reg rp) (.reg rl)
                  | _ => v0
            pure (acc ++ [(x, dv)])
        | none => pure acc) := by
  simp only [loopPhiPlanFrom, emitPhis_eq_for, bind_assoc, pure_bind]

theorem fixLoopPhis_run_nil (headerIdx : Nat) (envBody : List (Core.LocalId × Val))
    (st : Build) :
    (fixLoopPhis headerIdx envBody []).run st = .ok ((), st) := by
  simp only [fixLoopPhis] <;> rfl

theorem fixLoopPhis_run_cons (headerIdx : Nat) (envBody : List (Core.LocalId × Val))
    (pv : Core.LocalId × Val) (rest : List (Core.LocalId × Val)) (st : Build) :
    (fixLoopPhis headerIdx envBody (pv :: rest)).run st =
      (match (fixLoopEntry headerIdx envBody pv).run st with
       | .error e => .error e
       | .ok ((), st1) => (fixLoopPhis headerIdx envBody rest).run st1) := by
  simp only [fixLoopPhis, List.forIn_cons, fixLoopEntry, bind_run, pure_run, Prod.fst, Prod.snd,
    LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok,
    except_bind_error, except_bind_ok]
  cases pv with
  | mk x v =>
  cases v with
  | scalar ty op =>
      cases op with
      | reg rd =>
          cases h : lookupEnv envBody x with
          | none => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
          | some val =>
              cases val with
              | scalar ty' eo =>
                  cases hf : (fixPhi headerIdx rd eo).run st with
                  | error e => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
                  | ok q =>
                      obtain ⟨⟨⟩, st1⟩ := q
                      first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
              | slice p' l' => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
      | global g =>
          cases h : lookupEnv envBody x <;> rfl
      | imm c =>
          cases h : lookupEnv envBody x <;> rfl
  | slice p l =>
      cases p with
      | reg rp =>
          cases l with
          | reg rl =>
              cases h : lookupEnv envBody x with
              | none => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
              | some val =>
                  cases val with
                  | scalar ty' eo => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
                  | slice ep el =>
                      cases hf : (fixPhi headerIdx rp ep).run st with
                      | error e => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
                      | ok q =>
                          obtain ⟨⟨⟩, st1⟩ := q
                          cases hg : (fixPhi headerIdx rl el).run st1 with
                          | error e => first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
                          | ok q2 =>
                              obtain ⟨⟨⟩, st2⟩ := q2
                              first | rfl | (rw [except_map_error]; rfl) | (rw [except_map_ok]; rfl) | simp_all [bind_run, pure_run, except_pure_ok, LawfulMonad.bind_pure_comp, StateT.run_map, except_map_error, except_map_ok, except_bind_error, except_bind_ok, StateT.run_bind, Except.bind, Except.pure, Prod.fst, Prod.snd]
          | global g =>
              cases h : lookupEnv envBody x <;> rfl
          | imm c =>
              cases h : lookupEnv envBody x <;> rfl
      | global g =>
          cases h : lookupEnv envBody x <;> rfl
      | imm c =>
          cases h : lookupEnv envBody x <;> rfl

theorem fixLoopPhis_eq_inline (headerIdx : Nat) (envBody : List (Core.LocalId × Val))
    (phiPlan : List (Core.LocalId × Val)) :
    fixLoopPhis headerIdx envBody phiPlan =
      (for pv in phiPlan do
        let x := pv.1
        match lookupEnv envBody x, pv.2 with
        | some ev, .scalar _ (.reg rd) =>
            match ev with
            | .scalar _ eo => fixPhi headerIdx rd eo
            | .slice _ _ => pure ()
        | some ev, .slice (.reg rp) (.reg rl) =>
            match ev with
            | .slice ep el =>
                fixPhi headerIdx rp ep
                fixPhi headerIdx rl el
            | .scalar _ _ => pure ()
        | _, _ => pure ()) := by
  rfl

private theorem freshReg_env (st : Build) (r : String) (st' : Build)
    (h : freshReg.run st = .ok (r, st')) : st'.env = st.env := by
  rw [freshReg_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem emit_env (i : Instr) (st : Build) (u : Unit) (st' : Build)
    (h : (emit i).run st = .ok (u, st')) : st'.env = st.env := by
  cases hcur : st.cur with
  | none =>
      rw [emit_run_none i st hcur] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | some idx =>
      rw [emit_run_some i st idx hcur] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl

private theorem terminate_env (t : Term) (st : Build) (u : Unit) (st' : Build)
    (h : (terminate t).run st = .ok (u, st')) : st'.env = st.env := by
  cases hcur : st.cur with
  | none =>
      rw [terminate_run_none t st hcur] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | some idx =>
      rw [terminate_run_some t st idx hcur] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl

private theorem pushNamed_env (name : String) (st : Build) (u : Unit) (st' : Build)
    (h : (pushNamed name).run st = .ok (u, st')) : st'.env = st.env := by
  rw [pushNamed_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  rfl

private theorem fromExcept_env {α : Type} (e : Except LowerError α) (st : Build)
    (a : α) (st' : Build) (h : (fromExcept e).run st = .ok (a, st')) :
    st'.env = st.env := by
  rw [fromExcept_run] at h
  cases e with
  | ok a' =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | error err => cases h

private theorem scalarPair_env (s : Core.Span) (va vb : Val) (st : Build)
    (p : Ty × Operand × Operand) (st' : Build)
    (h : (scalarPair s va vb).run st = .ok (p, st')) : st'.env = st.env := by
  cases va with
  | scalar ta oa =>
      cases vb with
      | scalar tb ob =>
          simp only [scalarPair] at h
          split at h <;> cases h <;> rfl
      | slice p l =>
          simp only [scalarPair] at h
          cases h
  | slice p l =>
      cases vb with
      | scalar ta oa =>
          simp only [scalarPair] at h
          cases h
      | slice q l =>
          simp only [scalarPair] at h
          cases h

private theorem indexOperand_env (s : Core.Span) (v : Val) (st : Build)
    (o : Operand) (st' : Build)
    (h : (indexOperand s v).run st = .ok (o, st')) : st'.env = st.env := by
  cases v with
  | scalar ty op =>
      simp only [indexOperand] at h
      split at h <;> cases h <;> rfl
  | slice p l =>
      simp only [indexOperand] at h
      cases h

private theorem binary_env (s : Core.Span) (op : BinOp) (va vb : Val) (st : Build)
    (w : Val) (st' : Build)
    (h : (binary s op va vb).run st = .ok (w, st')) : st'.env = st.env := by
  rw [binary_run] at h
  cases h1 : (scalarPair s va vb).run st with
  | error e => simp only [h1] at h; cases h
  | ok p =>
      obtain ⟨⟨ty, oa, ob⟩, st1⟩ := p
      have e1 := scalarPair_env s va vb st (ty, oa, ob) st1 h1
      simp only [h1] at h
      cases h2 : freshReg.run st1 with
      | error e => simp only [h2] at h; cases h
      | ok q =>
          obtain ⟨r, st2⟩ := q
          have e2 := freshReg_env st1 r st2 h2
          simp only [h2] at h
          cases h3 : (emit (.binop r op (widthOf ty) oa ob)).run st2 with
          | error e => simp only [h3] at h; cases h
          | ok u =>
              obtain ⟨⟨⟩, st3⟩ := u
              have e3 := emit_env _ st2 () st3 h3
              simp only [h3] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              rw [e3, e2, e1]

private theorem zextValue_env (s : Core.Span) (wIn wOut : Nat) (v : Val) (st : Build)
    (w : Val) (st' : Build)
    (h : (zextValue s wIn wOut v).run st = .ok (w, st')) : st'.env = st.env := by
  cases v with
  | scalar ty op =>
      rw [zextValue_run_scalar] at h
      split at h
      · cases h1 : freshReg.run st with
        | error e => simp only [h1] at h; cases h
        | ok p =>
            obtain ⟨r, st1⟩ := p
            have e1 := freshReg_env st r st1 h1
            simp only [h1] at h
            cases h2 : (emit (.zext r wIn wOut op)).run st1 with
            | error e => simp only [h2] at h; cases h
            | ok q =>
                obtain ⟨⟨⟩, st2⟩ := q
                have e2 := emit_env _ st1 () st2 h2
                simp only [h2] at h
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                rw [e2, e1]
      · cases h
  | slice p l =>
      rw [zextValue_run_slice] at h
      cases h

private theorem coerceValue_env (s : Core.Span) (c : Core.Coercion) (v : Val)
    (st : Build) (w : Val) (st' : Build)
    (h : (coerceValue s c v).run st = .ok (w, st')) : st'.env = st.env := by
  rw [coerceValue_eq] at h
  cases c with
  | u8ToU32 => exact zextValue_env s 8 32 v st w st' h
  | u8ToU64 => exact zextValue_env s 8 64 v st w st' h
  | u8ToUsize => exact zextValue_env s 8 64 v st w st' h
  | u32ToU64 => exact zextValue_env s 32 64 v st w st' h
  | u32ToUsize => exact zextValue_env s 32 64 v st w st' h
  | u64ToUsize =>
      simp only [pure_run, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | usizeToU64 =>
      simp only [pure_run, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | sliceU8ToConst =>
      simp only [pure_run, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl

/-- The `.while` arm is the named `lowerWhile`. -/
private theorem lowerStmt_while_unfold (s : Core.Span) (c : Core.Expr)
    (b : Core.Stmt) :
    lowerStmt (.while s c b) = lowerWhile s c b := by
  simp only [lowerStmt]

/-- Every expression's lowering leaves the environment untouched. -/
private theorem lowerExpr_env (e : Core.Expr) (st : Build) (v : Val) (st' : Build)
    (h : (lowerExpr e).run st = .ok (v, st')) : st'.env = st.env := by
  induction e generalizing st v st' with
  | boolLit s b =>
      rw [lowerExpr_boolLit_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | u8Lit s w =>
      rw [lowerExpr_u8Lit_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | u32Lit s w =>
      rw [lowerExpr_u32Lit_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | u64Lit s w =>
      rw [lowerExpr_u64Lit_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | usizeLit s w =>
      rw [lowerExpr_usizeLit_run] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | «local» s x ty =>
      rw [lowerExpr_local_run] at h
      cases hf : st.env.find? (fun kv => kv.1 == x) with
      | none => simp only [hf] at h; cases h
      | some kv =>
          simp only [hf] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | cmp s op a b iha ihb =>
      rw [lowerExpr_cmp_run] at h
      cases h1 : (lowerExpr a).run st with
      | error e => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨va, st1⟩ := p
          have ea := iha st va st1 h1
          simp only [h1] at h
          cases h2 : (lowerExpr b).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨vb, st2⟩ := q
              have eb := ihb st1 vb st2 h2
              simp only [h2] at h
              cases h3 : (scalarPair s va vb).run st2 with
              | error e => simp only [h3] at h; cases h
              | ok r =>
                  obtain ⟨⟨ty, oa, ob⟩, st3⟩ := r
                  have e3 := scalarPair_env s va vb st2 (ty, oa, ob) st3 h3
                  simp only [h3] at h
                  cases h4 : freshReg.run st3 with
                  | error e => simp only [h4] at h; cases h
                  | ok u =>
                      obtain ⟨rg, st4⟩ := u
                      have e4 := freshReg_env st3 rg st4 h4
                      simp only [h4] at h
                      cases h5 : (emit (.icmp rg (ipredOf op) (widthOf ty) oa ob)).run st4 with
                      | error e => simp only [h5] at h; cases h
                      | ok w =>
                          obtain ⟨⟨⟩, st5⟩ := w
                          have e5 := emit_env _ st4 () st5 h5
                          simp only [h5] at h
                          simp only [Except.ok.injEq, Prod.mk.injEq] at h
                          obtain ⟨_, rfl⟩ := h
                          rw [e5, e4, e3, eb, ea]
  | addWrap s a b iha ihb =>
      rw [lowerExpr_addWrap_run] at h
      cases h1 : (lowerExpr a).run st with
      | error e => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨va, st1⟩ := p
          have ea := iha st va st1 h1
          simp only [h1] at h
          cases h2 : (lowerExpr b).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨vb, st2⟩ := q
              have eb := ihb st1 vb st2 h2
              simp only [h2] at h
              cases h3 : (binary s .add va vb).run st2 with
              | error e => simp only [h3] at h; cases h
              | ok r =>
                  obtain ⟨w, st3⟩ := r
                  have e3 := binary_env s .add va vb st2 w st3 h3
                  simp only [h3] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  rw [e3, eb, ea]
  | add s a b iha ihb =>
      rw [lowerExpr_add_run] at h
      cases h1 : (lowerExpr a).run st with
      | error e => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨va, st1⟩ := p
          have ea := iha st va st1 h1
          simp only [h1] at h
          cases h2 : (lowerExpr b).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨vb, st2⟩ := q
              have eb := ihb st1 vb st2 h2
              simp only [h2] at h
              cases h3 : (binary s .add va vb).run st2 with
              | error e => simp only [h3] at h; cases h
              | ok r =>
                  obtain ⟨w, st3⟩ := r
                  have e3 := binary_env s .add va vb st2 w st3 h3
                  simp only [h3] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  rw [e3, eb, ea]
  | sub s a b iha ihb =>
      rw [lowerExpr_sub_run] at h
      cases h1 : (lowerExpr a).run st with
      | error e => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨va, st1⟩ := p
          have ea := iha st va st1 h1
          simp only [h1] at h
          cases h2 : (lowerExpr b).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨vb, st2⟩ := q
              have eb := ihb st1 vb st2 h2
              simp only [h2] at h
              cases h3 : (binary s .sub va vb).run st2 with
              | error e => simp only [h3] at h; cases h
              | ok r =>
                  obtain ⟨w, st3⟩ := r
                  have e3 := binary_env s .sub va vb st2 w st3 h3
                  simp only [h3] at h
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  rw [e3, eb, ea]
  | andE s a b iha ihb =>
      simp only [lowerExpr] at h
      cases h
  | orE s a b iha ihb =>
      simp only [lowerExpr] at h
      cases h
  | notE s e ih =>
      simp only [lowerExpr] at h
      cases h
  | loadByte s sl i ihs ihi =>
      rw [lowerExpr_loadByte_run] at h
      cases h1 : (lowerExpr sl).run st with
      | error e => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨vs, st1⟩ := p
          have e1 := ihs st vs st1 h1
          simp only [h1] at h
          cases h2 : (fromExcept (expectSlice s vs)).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨⟨pp, ll⟩, st2⟩ := q
              have e2 := fromExcept_env (expectSlice s vs) st1 (pp, ll) st2 h2
              simp only [h2] at h
              cases h3 : (lowerExpr i).run st2 with
              | error e => simp only [h3] at h; cases h
              | ok r =>
                  obtain ⟨vi, st3⟩ := r
                  have e3 := ihi st2 vi st3 h3
                  simp only [h3] at h
                  cases h4 : (indexOperand s vi).run st3 with
                  | error e => simp only [h4] at h; cases h
                  | ok u =>
                      obtain ⟨oi, st4⟩ := u
                      have e4 := indexOperand_env s vi st3 oi st4 h4
                      simp only [h4] at h
                      cases h5 : freshReg.run st4 with
                      | error e => simp only [h5] at h; cases h
                      | ok w =>
                          obtain ⟨rp, st5⟩ := w
                          have e5 := freshReg_env st4 rp st5 h5
                          simp only [h5] at h
                          cases h6 : (emit (.gep rp (.int 8) pp oi)).run st5 with
                          | error e => simp only [h6] at h; cases h
                          | ok x =>
                              obtain ⟨⟨⟩, st6⟩ := x
                              have e6 := emit_env _ st5 () st6 h6
                              simp only [h6] at h
                              cases h7 : freshReg.run st6 with
                              | error e => simp only [h7] at h; cases h
                              | ok y =>
                                  obtain ⟨rg, st7⟩ := y
                                  have e7 := freshReg_env st6 rg st7 h7
                                  simp only [h7] at h
                                  cases h8 : (emit (.load rg (.int 8) (.reg rp))).run st7 with
                                  | error e => simp only [h8] at h; cases h
                                  | ok z =>
                                      obtain ⟨⟨⟩, st8⟩ := z
                                      have e8 := emit_env _ st7 () st8 h8
                                      simp only [h8] at h
                                      simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                      obtain ⟨_, rfl⟩ := h
                                      rw [e8, e7, e6, e5, e4, e3, e2, e1]
  | len s sl ihs =>
      rw [lowerExpr_len_run] at h
      cases h1 : (lowerExpr sl).run st with
      | error e => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨vs, st1⟩ := p
          have e1 := ihs st vs st1 h1
          simp only [h1] at h
          cases h2 : (fromExcept (expectSlice s vs)).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨⟨pp, ll⟩, st2⟩ := q
              have e2 := fromExcept_env (expectSlice s vs) st1 (pp, ll) st2 h2
              simp only [h2] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              rw [e2, e1]
  | coerce s c e ihe =>
      rw [lowerExpr_coerce_run] at h
      cases h1 : (lowerExpr e).run st with
      | error err => simp only [h1] at h; cases h
      | ok p =>
          obtain ⟨ve, st1⟩ := p
          have e1 := ihe st ve st1 h1
          simp only [h1] at h
          cases h2 : (coerceValue s c ve).run st1 with
          | error err => simp only [h2] at h; cases h
          | ok q =>
              obtain ⟨w, st2⟩ := q
              have e2 := coerceValue_env s c ve st1 w st2 h2
              simp only [h2] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              rw [e2, e1]
  | subslice s sl lo hi ihs ihlo ihhi =>
      rw [lowerExpr_subslice_run] at h
      cases h1 : (lowerExpr sl).run st with
      | error e => simp only [h1] at h; cases h
      | ok p1 =>
          obtain ⟨vs, st1⟩ := p1
          have e1 := ihs st vs st1 h1
          simp only [h1] at h
          cases h2 : (fromExcept (expectSlice s vs)).run st1 with
          | error e => simp only [h2] at h; cases h
          | ok p2 =>
              obtain ⟨⟨pp, ll⟩, st2⟩ := p2
              have e2 := fromExcept_env (expectSlice s vs) st1 (pp, ll) st2 h2
              simp only [h2] at h
              cases h3 : (lowerExpr lo).run st2 with
              | error e => simp only [h3] at h; cases h
              | ok p3 =>
                  obtain ⟨vlo, st3⟩ := p3
                  have e3 := ihlo st2 vlo st3 h3
                  simp only [h3] at h
                  cases h4 : (indexOperand s vlo).run st3 with
                  | error e => simp only [h4] at h; cases h
                  | ok p4 =>
                      obtain ⟨olo, st4⟩ := p4
                      have e4 := indexOperand_env s vlo st3 olo st4 h4
                      simp only [h4] at h
                      cases h5 : (lowerExpr hi).run st4 with
                      | error e => simp only [h5] at h; cases h
                      | ok p5 =>
                          obtain ⟨vhi, st5⟩ := p5
                          have e5 := ihhi st4 vhi st5 h5
                          simp only [h5] at h
                          cases h6 : (indexOperand s vhi).run st5 with
                          | error e => simp only [h6] at h; cases h
                          | ok p6 =>
                              obtain ⟨ohi, st6⟩ := p6
                              have e6 := indexOperand_env s vhi st5 ohi st6 h6
                              simp only [h6] at h
                              cases h7 : freshReg.run st6 with
                              | error e => simp only [h7] at h; cases h
                              | ok p7 =>
                                  obtain ⟨rp, st7⟩ := p7
                                  have e7 := freshReg_env st6 rp st7 h7
                                  simp only [h7] at h
                                  cases h8 : (emit (.gep rp (.int 8) pp olo)).run st7 with
                                  | error e => simp only [h8] at h; cases h
                                  | ok p8 =>
                                      obtain ⟨⟨⟩, st8⟩ := p8
                                      have e8 := emit_env _ st7 () st8 h8
                                      simp only [h8] at h
                                      cases h9 : freshReg.run st8 with
                                      | error e => simp only [h9] at h; cases h
                                      | ok p9 =>
                                          obtain ⟨rl, st9⟩ := p9
                                          have e9 := freshReg_env st8 rl st9 h9
                                          simp only [h9] at h
                                          cases h10 : (emit (.binop rl .sub 64 ohi olo)).run st9 with
                                          | error e => simp only [h10] at h; cases h
                                          | ok p10 =>
                                              obtain ⟨⟨⟩, st10⟩ := p10
                                              have e10 := emit_env _ st9 () st10 h10
                                              simp only [h10] at h
                                              simp only [Except.ok.injEq, Prod.mk.injEq] at h
                                              obtain ⟨_, rfl⟩ := h
                                              rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]

theorem lowerStmt_while_run (s : Core.Span) (c : Core.Expr) (b : Core.Stmt) (st : Build) :
    (lowerStmt (.while s c b)).run st =
      (match (ensureBlock.run st) with
       | .error err => .error err
       | .ok ((), st1) =>
         match (curName.run st1) with
         | .error err => .error err
         | .ok (pre, st2) =>
           match (freshBb.run st2) with
           | .error err => .error err
           | .ok (headerBb, st3) =>
             match (freshBb.run st3) with
             | .error err => .error err
             | .ok (bodyBb, st4) =>
               match (freshBb.run st4) with
               | .error err => .error err
               | .ok (afterBb, st5) =>
                 match (terminate (.br headerBb)).run st5 with
                 | .error err => .error err
                 | .ok ((), st6) =>
                   match (pushNamed headerBb).run st6 with
                   | .error err => .error err
                   | .ok ((), st7) =>
                     match (loopPhiPlan pre st7.env
                         ((st7.env.filter
                           (fun kv => (assignedIds b).contains kv.1)).map (·.1))).run st7 with
                     | .error err => .error err
                     | .ok (phiPlan, st8) =>
                       match (lowerExpr c).run
                           { st8 with env := replaceEnv st7.env phiPlan } with
                       | .error err => .error err
                       | .ok (vc, st9) =>
                         match (fromExcept (expectScalar s vc)).run st9 with
                         | .error err => .error err
                         | .ok ((_, cop), st10) =>
                           match (terminate (.condbr cop bodyBb afterBb)).run st10 with
                           | .error err => .error err
                           | .ok ((), st11) =>
                             match (pushNamed bodyBb).run st11 with
                             | .error err => .error err
                             | .ok ((), st12) =>
                               match (lowerStmt b).run
                                   { st12 with env := replaceEnv st7.env phiPlan } with
                               | .error err => .error err
                               | .ok ((), st13) =>
                                 match (ensureBlock.run st13) with
                                 | .error err => .error err
                                 | .ok ((), st14) =>
                                   match (fixLoopPhis ((st7.cur).getD 0) st13.env
                                       phiPlan).run st14 with
                                   | .error err => .error err
                                   | .ok ((), st15) =>
                                     match (terminate (.br headerBb)).run st15 with
                                     | .error err => .error err
                                     | .ok ((), st16) =>
                                       match (pushNamed afterBb).run st16 with
                                       | .error err => .error err
                                       | .ok ((), st17) =>
                                         .ok ((), { st17 with
                                           env := replaceEnv st7.env phiPlan })) := by
  rw [lowerStmt_while_unfold]
  unfold lowerWhile
  simp only [loopPhiPlan_eq, loopPhiPlanFrom_eq_inline, fixLoopPhis_eq_inline]
  simp only [bind_run, get_run, modify_run]
  cases h1 : ensureBlock.run st with
  | error e => simp only [h1]
  | ok p1 =>
    obtain ⟨⟨⟩, st1⟩ := p1
    simp only [h1]
    cases h2 : curName.run st1 with
    | error e => simp only [h2]
    | ok p2 =>
      obtain ⟨pre, st2⟩ := p2
      simp only [h2]
      cases h3 : freshBb.run st2 with
      | error e => simp only [h3]
      | ok p3 =>
        obtain ⟨headerBb, st3⟩ := p3
        simp only [h3]
        cases h4 : freshBb.run st3 with
        | error e => simp only [h4]
        | ok p4 =>
          obtain ⟨bodyBb, st4⟩ := p4
          simp only [h4]
          cases h5 : freshBb.run st4 with
          | error e => simp only [h5]
          | ok p5 =>
            obtain ⟨afterBb, st5⟩ := p5
            simp only [h5]
            cases h6 : (terminate (.br headerBb)).run st5 with
            | error e => simp only [h6]
            | ok p6 =>
              obtain ⟨⟨⟩, st6⟩ := p6
              simp only [h6]
              cases h7 : (pushNamed headerBb).run st6 with
              | error e => simp only [h7]
              | ok p7 =>
                obtain ⟨⟨⟩, st7⟩ := p7
                simp only [h7]
                cases h8 : (StateT.run
                    (List.foldlM
                      (fun acc x =>
                        match lookupEnv st7.env x with
                        | some v0 => do
                          let comps ← phiOf x v0
                          forIn comps PUnit.unit (fun comp __s => do
                            emit (Instr.phi comp.fst comp.2.fst [(pre, comp.2.snd)])
                            pure (ForInStep.yield PUnit.unit))
                          pure
                            (acc ++
                              [(x,
                                  match v0 with
                                  | Val.scalar ty op =>
                                    match comps with
                                    | [(r, ty, snd)] => Val.scalar ty (Operand.reg r)
                                    | x => v0
                                  | Val.slice ptr len =>
                                    match comps with
                                    | [(rp, fst, snd), (rl, fst_1, snd_1)] =>
                                        Val.slice (Operand.reg rp) (Operand.reg rl)
                                    | x => v0)])
                        | none => pure acc)
                      [] (List.map (fun x => x.fst)
                        (List.filter (fun kv => (assignedIds b).contains kv.fst) st7.env)))
                    st7) with
                | error e => simp only [h8]
                | ok p8 =>
                  obtain ⟨phiPlan, st8⟩ := p8
                  simp only [h8]
                  cases h9 : (lowerExpr c).run
                      { st8 with env := replaceEnv st7.env phiPlan } with
                  | error e => simp only [h9]
                  | ok p9 =>
                    obtain ⟨vc, st9⟩ := p9
                    simp only [h9]
                    cases h10 : (fromExcept (expectScalar s vc)).run st9 with
                    | error e => simp only [h10]
                    | ok p10 =>
                      obtain ⟨⟨copTy, cop⟩, st10⟩ := p10
                      simp only [h10]
                      cases h11 : (terminate (.condbr cop bodyBb afterBb)).run st10 with
                      | error e => simp only [h11]
                      | ok p11 =>
                        obtain ⟨⟨⟩, st11⟩ := p11
                        simp only [h11]
                        cases h12 : (pushNamed bodyBb).run st11 with
                        | error e => simp only [h12]
                        | ok p12 =>
                          obtain ⟨⟨⟩, st12⟩ := p12
                          simp only [h12]
                          have e9 : st9.env = replaceEnv st7.env phiPlan :=
                            lowerExpr_env c
                              { st8 with env := replaceEnv st7.env phiPlan } vc st9 h9
                          have e10 : st10.env = st9.env :=
                            fromExcept_env (expectScalar s vc) st9 (copTy, cop) st10 h10
                          have e11 : st11.env = st10.env :=
                            terminate_env _ st10 () st11 h11
                          have e12 : st12.env = st11.env :=
                            pushNamed_env _ st11 () st12 h12
                          have hX : st12.env = replaceEnv st7.env phiPlan := by
                            rw [e12, e11, e10, e9]
                          have hstate :
                              ({ st12 with env := replaceEnv st7.env phiPlan } : Build) = st12 := by
                            rw [← hX]
                          rw [hstate]
                          cases h13 : (lowerStmt b).run st12 with
                          | error e => simp only [h13]
                          | ok p13 =>
                            obtain ⟨⟨⟩, st13⟩ := p13
                            simp only [h13]
                            cases h14 : ensureBlock.run st13 with
                            | error e => simp only [h14]
                            | ok p14 =>
                              obtain ⟨⟨⟩, st14⟩ := p14
                              simp only [h14]
                              cases h15 : (StateT.run
                                  (forIn phiPlan PUnit.unit (fun (pv : Core.LocalId × Val) __s =>
                                    match lookupEnv st13.env pv.fst, pv.snd with
                                    | some ev, Val.scalar ty (Operand.reg rd) =>
                                      match ev with
                                      | Val.scalar ty eo => do
                                        fixPhi ((st7.cur).getD 0) rd eo
                                        pure (ForInStep.yield PUnit.unit)
                                      | Val.slice ptr len => pure (ForInStep.yield PUnit.unit)
                                    | some ev, Val.slice (Operand.reg rp) (Operand.reg rl) =>
                                      match ev with
                                      | Val.slice ep el => do
                                        fixPhi ((st7.cur).getD 0) rp ep
                                        fixPhi ((st7.cur).getD 0) rl el
                                        pure (ForInStep.yield PUnit.unit)
                                      | Val.scalar ty op => pure (ForInStep.yield PUnit.unit)
                                    | x, x_1 => pure (ForInStep.yield PUnit.unit)))
                                  st14) with
                              | error e => simp only [h15]
                              | ok p15 =>
                                obtain ⟨⟨⟩, st15⟩ := p15
                                simp only [h15, pure_run]
                                cases h16 : (terminate (.br headerBb)).run st15 with
                                | error e => simp only [h16]
                                | ok p16 =>
                                  obtain ⟨⟨⟩, st16⟩ := p16
                                  simp only [h16]
                                  cases h17 : (pushNamed afterBb).run st16 with
                                  | error e => simp only [h17]
                                  | ok p17 =>
                                    obtain ⟨⟨⟩, st17⟩ := p17
                                    simp only [h17]

theorem runFuel_of_jumps {n : Nat} {f : Function} {s s' : State}
    (h : Jumps n f s s') :
    runFuel noCalls n f s = none := by
  induction h with
  | zero => rfl
  | step hstep hs ih =>
      simp only [runFuel, hstep]
      exact ih

theorem runFuel_ret_of_step {n : Nat} {f : Function} {s s' : State} {v : Option Value}
    (h : step noCalls f s = .ret v s') :
    runFuel noCalls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, h]

private theorem Jumps.trans {n m : Nat} {f : Function} {s s' s'' : State}
    (h1 : Jumps n f s s') (h2 : Jumps m f s' s'') : Jumps (m + n) f s s'' := by
  induction h1 generalizing m with
  | zero => simpa using h2
  | step hstep hs ih =>
      exact Jumps.step hstep (ih h2)

private theorem runFuel_add_of_jumps {n : Nat} {f : Function} {s s' : State}
    (h : Jumps n f s s') (m : Nat) :
    runFuel noCalls (m + n) f s = runFuel noCalls m f s' := by
  induction h generalizing m with
  | zero => rfl
  | step hstep hs ih =>
      simp only [runFuel, hstep]
      exact ih m

theorem loop_walk (f : Function) (H : Nat → State → Prop) (i N K : Nat)
    (hiN : i ≤ N)
    (hiter : ∀ j, i ≤ j → j < N → ∀ s, H j s →
      ∃ s', Jumps K f s s' ∧ H (j + 1) s')
    (hexit : ∀ s, H N s → ∃ v s', step noCalls f s = .ret v s') :
    ∀ s, H i s →
      ∃ s₁ v s₂, Jumps (K * (N - i)) f s s₁ ∧ H N s₁ ∧
        step noCalls f s₁ = .ret v s₂ ∧
        runFuel noCalls (K * (N - i) + 1) f s = some (.ret v s₂.mem) := by
  have aux : ∀ k j, N - j = k → i ≤ j → j ≤ N → ∀ s, H j s →
      ∃ s₁ v s₂, Jumps (K * (N - j)) f s s₁ ∧ H N s₁ ∧
        step noCalls f s₁ = .ret v s₂ ∧
        runFuel noCalls (K * (N - j) + 1) f s = some (.ret v s₂.mem) := by
    intro k
    induction k with
    | zero =>
        intro j hk hij hjN s hs
        have hj_eq : j = N := by omega
        subst hj_eq
        obtain ⟨v, s₂, hret⟩ := hexit s hs
        refine ⟨s, v, s₂, ?_, hs, hret, ?_⟩
        · simp only [Nat.sub_self, Nat.mul_zero]
          exact Jumps.zero f s
        · simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, runFuel, hret]
    | succ k ih =>
        intro j hk hij hjN s hs
        have hlt : j < N := by omega
        obtain ⟨s', hjump, hH⟩ := hiter j hij hlt s hs
        obtain ⟨s₁, v, s₂, hj', hN, hret, hfuel⟩ :=
          ih (j + 1) (by omega) (by omega) (by omega) s' hH
        have hK : K * (N - j) = K + K * (N - (j + 1)) := by
          have h1 : N - j = k + 1 := hk
          have h2 : N - (j + 1) = k := by omega
          rw [h1, h2, Nat.mul_succ, Nat.add_comm]
        have hidx : K * (N - j) + 1 = (K * (N - (j + 1)) + 1) + K := by
          rw [hK]
          omega
        refine ⟨s₁, v, s₂, ?_, hN, hret, ?_⟩
        · rw [hK, Nat.add_comm]
          exact Jumps.trans hjump hj'
        · rw [hidx]
          have hstep := runFuel_add_of_jumps hjump (K * (N - (j + 1)) + 1)
          rw [hstep]
          exact hfuel
  intro s hs
  exact aux (N - i) i rfl (Nat.le_refl i) hiN s hs

/-- The witness source sequence: the loop `while (local 0) { local 0 = false }`
followed by `ret 0`. -/
def witnessLoopStmt : Core.Stmt :=
  .seq ⟨0, 0⟩
    (.while ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .bool) (.assign ⟨0, 0⟩ 0 (.boolLit ⟨0, 0⟩ false)))
    (.ret ⟨0, 0⟩ (.usizeLit ⟨0, 0⟩ 0))

/-- The entry builder with local 0 bound to `true`. -/
def witnessLoopEntry : Build :=
  { blocks := [openBlock "bb0"], cur := some 0, regNext := 0, bbNext := 1,
    env := [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] }

/-- The loop's own result at `witnessLoopEntry`: four blocks, the exit still open. -/
private def witnessLoopWhileState : Build :=
  { blocks :=
      [{ name := "bb0", instrs := [], term := .br "bb1" },
       { name := "bb1"
         instrs := [.phi "%r0" (.int 1)
           [("bb0", .imm (.int 1 1)), ("bb2", .imm (.int 1 0))]]
         term := .condbr (.reg "%r0") "bb2" "bb3" },
       { name := "bb2", instrs := [], term := .br "bb1" },
       { name := "bb3", instrs := [], term := .unreachable }],
    cur := some 3, regNext := 1, bbNext := 4,
    env := [(0, Val.scalar (.int 1) (.reg "%r0"))] }

/-- The build `lowerStmt witnessLoopStmt` produces at `witnessLoopEntry`: the
loop leaves its exit block open, and the sequence's trailing `ret 0` terminates
it, so every block is closed. -/
def witnessLoopBuild : Build :=
  { blocks :=
      [{ name := "bb0", instrs := [], term := .br "bb1" },
       { name := "bb1"
         instrs := [.phi "%r0" (.int 1)
           [("bb0", .imm (.int 1 1)), ("bb2", .imm (.int 1 0))]]
         term := .condbr (.reg "%r0") "bb2" "bb3" },
       { name := "bb2", instrs := [], term := .br "bb1" },
       { name := "bb3", instrs := [], term := .ret (.int 64) (some (.imm (.int 64 0))) }],
    cur := none, regNext := 1, bbNext := 4,
    env := [(0, Val.scalar (.int 1) (.reg "%r0"))] }

/-- The emitted loop as a `Function`: exactly the lowering's emitted blocks, so
the trailing `ret 0` is the exit the step lemmas run. -/
def witnessLoopFunction : Function where
  name := "witnessLoop"
  retTy := .int 64
  params := []
  blocks := witnessLoopBuild.blocks

/-- The instance's head predicate: head 0 is the header entered from `bb0`; head 1 is `bb3`. -/
def witnessLoopHead (j : Nat) (s : State) : Prop :=
  (j = 0 ∧ s.pc = "bb1" ∧ s.pre = some "bb0") ∨ (j = 1 ∧ s.pc = "bb3")

private theorem ensureBlock_run_zero (st : Build) (h : st.cur = some 0) :
    ensureBlock.run st = .ok ((), st) := ensureBlock_run_some st 0 h

private theorem ensureBlock_run_two (st : Build) (h : st.cur = some 2) :
    ensureBlock.run st = .ok ((), st) := ensureBlock_run_some st 2 h

private theorem curName_run_witness0 :
    curName.run
      { blocks := [{ name := "bb0", instrs := [], term := .unreachable }],
        cur := some 0, regNext := 0, bbNext := 1,
        env := [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] } =
      .ok ("bb0",
        { blocks := [{ name := "bb0", instrs := [], term := .unreachable }],
          cur := some 0, regNext := 0, bbNext := 1,
          env := [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] }) := by
  rw [curName_run_some _ 0 _ rfl rfl]

private theorem curName_run_zero (st : Build) (h : st.cur = some 0)
    (hb : st.blocks = [{ name := "bb0", instrs := [], term := .unreachable }]) :
    curName.run st = .ok ("bb0", st) := by
  rw [curName_run_some st 0 (openBlock "bb0") h (by rw [hb]; rfl)]
  rfl

private theorem terminate_run_zero (t : Term) (st : Build) (h : st.cur = some 0) :
    (terminate t).run st =
      .ok ((), { st with
        blocks := updateAt 0 (fun blk => { blk with term := t }) st.blocks,
        cur := none }) :=
  terminate_run_some t st 0 h

private theorem terminate_run_one (t : Term) (st : Build) (h : st.cur = some 1) :
    (terminate t).run st =
      .ok ((), { st with
        blocks := updateAt 1 (fun blk => { blk with term := t }) st.blocks,
        cur := none }) :=
  terminate_run_some t st 1 h

private theorem terminate_run_two (t : Term) (st : Build) (h : st.cur = some 2) :
    (terminate t).run st =
      .ok ((), { st with
        blocks := updateAt 2 (fun blk => { blk with term := t }) st.blocks,
        cur := none }) :=
  terminate_run_some t st 2 h

private theorem emit_run_one (i : Instr) (st : Build) (h : st.cur = some 1) :
    (emit i).run st =
      .ok ((), { st with
        blocks := updateAt 1 (fun blk => { blk with instrs := blk.instrs ++ [i] })
          st.blocks }) :=
  emit_run_some i st 1 h

private theorem fixPhi_witness (dest : String) (v : Operand) (st : Build)
    (h : st.cur = some 2)
    (hb : st.blocks =
      [{ name := "bb0", instrs := [], term := .br "bb1" },
       { name := "bb1"
         instrs := [.phi "%r0" (.int 1) [("bb0", .imm (.int 1 1))]]
         term := .condbr (.reg "%r0") "bb2" "bb3" },
       { name := "bb2", instrs := [], term := .unreachable }]) :
    (fixPhi 1 dest v).run st =
      .ok ((), { st with
        blocks := updateAt 1
          (fun b => { b with instrs := b.instrs.map (addPhiIncoming dest "bb2" v) })
          st.blocks }) := by
  rw [fixPhi_run 1 dest v st 2 ⟨"bb2", [], .unreachable⟩
    ⟨"bb1", [.phi "%r0" (.int 1) [("bb0", .imm (.int 1 1))]],
      .condbr (.reg "%r0") "bb2" "bb3"⟩ h (by rw [hb]; rfl) (by rw [hb]; rfl)]

private theorem addPhiIncoming_witness :
    addPhiIncoming "%r0" "bb2" (.imm (.int 1 0))
        (.phi "%r0" (.int 1) [("bb0", .imm (.int 1 1))]) =
      .phi "%r0" (.int 1)
        [("bb0", .imm (.int 1 1)), ("bb2", .imm (.int 1 0))] := by
  rw [addPhiIncoming_phi, if_pos (by decide : ("%r0" == "%r0") = true)]
  rfl

private theorem lookupEnv_witness :
    lookupEnv [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] 0 =
      some (Val.scalar (.int 1) (.imm (.int 1 1))) := by
  rw [lookupEnv_eq]
  rfl

private theorem lookupLocal_witness (st : Build)
    (h : st.env = [(0, Val.scalar (.int 1) (.reg "%r0"))]) :
    (lookupLocal ⟨0, 0⟩ 0).run st =
      .ok (Val.scalar (.int 1) (.reg "%r0"), st) := by
  rw [lookupLocal_run, h]
  rfl

private theorem find?_phiPlan_witness :
    List.find? (fun p => p.fst == 0) [(0, Val.scalar (.int 1) (.reg "%r0"))] =
      some (0, Val.scalar (.int 1) (.reg "%r0")) := by decide

private theorem loopPhiPlan_witness :
    (loopPhiPlanFrom "bb0"
      [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] [] [0]).run
      { blocks := [{ name := "bb0", instrs := [], term := .br "bb1" },
                   { name := "bb1", instrs := [], term := .unreachable }],
        cur := some 1, regNext := 0, bbNext := 4,
        env := [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] } =
      .ok ([(0, Val.scalar (.int 1) (.reg "%r0"))],
        { blocks :=
            [{ name := "bb0", instrs := [], term := .br "bb1" },
             { name := "bb1"
               instrs := [.phi "%r0" (.int 1) [("bb0", .imm (.int 1 1))]]
               term := .unreachable }],
          cur := some 1, regNext := 1, bbNext := 4,
          env := [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] }) := by
  simp only [loopPhiPlanFrom_run_cons, loopPhiPlanFrom_run_nil, lookupEnv_witness,
    phiOf_run_scalar, emitPhis_run_cons, emitPhis_run_nil, emit_run_one, pure_run,
    updateAt, List.length, openBlock, reduceIte]
  rfl

private theorem fixLoopEntry_run_scalar (headerIdx : Nat) (ty : Ty) (eo : Operand)
    (st : Build) :
    (fixLoopEntry headerIdx [(0, Val.scalar ty eo)]
      (0, Val.scalar ty (.reg "%r0"))).run st =
      (fixPhi headerIdx "%r0" eo).run st := by
  unfold fixLoopEntry
  simp only [bind_run, get_run, lookupEnv, List.find?, reduceIte, Option.map, pure,
    Except.pure]
  rfl

private theorem witnessLoopWhile_run :
    (lowerStmt (.while ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .bool)
      (.assign ⟨0, 0⟩ 0 (.boolLit ⟨0, 0⟩ false)))).run witnessLoopEntry =
      .ok ((), witnessLoopWhileState) := by
  rw [lowerStmt_while_run]
  have hbb : witnessLoopEntry.bbNext = 1 := rfl
  have hcur : witnessLoopEntry.cur = some 0 := rfl
  have hblocks : witnessLoopEntry.blocks = [openBlock "bb0"] := rfl
  have hreg : witnessLoopEntry.regNext = 0 := rfl
  have henv : witnessLoopEntry.env =
      [(0, Val.scalar (.int 1) (.imm (.int 1 1)))] := rfl
  have hbeq : (0 == 0) = true := by decide
  have hstr1 : ("bb" ++ toString (1 : Nat)) = "bb1" := by decide
  have hstr2 : ("bb" ++ toString (1 + 1 : Nat)) = "bb2" := by decide
  have hstr3 : ("bb" ++ toString (1 + 1 + 1 : Nat)) = "bb3" := by decide
  have h01 : (0 + 1 : Nat) = 1 := rfl
  have h11 : (1 + 1 : Nat) = 2 := rfl
  have h111 : (1 + 1 + 1 : Nat) = 3 := rfl
  have h1111 : (1 + 1 + 1 + 1 : Nat) = 4 := rfl
  have hgetd : ((some (1 : Nat)).getD 0) = 1 := rfl
  have hany : (true || false) = true := by decide
  have hbf : (if (false = true) then (1 : Nat) else 0) = 0 := by decide
  simp only [witnessLoopEntry, witnessLoopWhileState, hbb, hcur, hblocks, hreg, henv,
    hbeq, hstr1, hstr2, hstr3, h01, h11, h111, h1111, hgetd, hany, hbf,
    openBlock, appendBlock, List.append, List.cons_append, List.nil_append, updateAt,
    loopPhiPlan_eq, loopPhiPlan_witness, find?_phiPlan_witness, ensureBlock_run_zero, ensureBlock_run_two, curName_run_zero, curName_run_witness0,
    freshBb_run, terminate_run_zero, terminate_run_one, terminate_run_two,
    pushNamed_run, lowerExpr_local_run, lookupLocal_run,
    lookupEnv_witness, lookupLocal_witness, fromExcept_run, expectScalar_eq,
    lowerStmt_assign_run, lowerExpr_boolLit_run, bindLocal_run,
    fixLoopPhis_run_cons, fixLoopPhis_run_nil, fixLoopEntry_run_scalar,
    fixPhi_witness, addPhiIncoming_witness, pure_run, bind_run, reduceIte, immInt,
    assignedIds, List.contains, List.elem, List.any, List.filter, List.map,
    List.length, replaceEnv, rebind] <;> rfl

/-- The lowering computation: the source sequence emits exactly `witnessLoopBuild`. -/
theorem witnessLoop_lowering :
    (lowerStmt witnessLoopStmt).run witnessLoopEntry = .ok ((), witnessLoopBuild) := by
  simp only [witnessLoopStmt, lowerStmt_seq_run, witnessLoopWhile_run,
    lowerStmt_ret_run, witnessLoopWhileState, witnessLoopBuild, lowerExpr_usizeLit_run,
    fromExcept_run, expectScalar_eq,
    terminate_run_some (.ret (.int 64) (some (.imm (.int 64 0))))
      witnessLoopWhileState 3 rfl,
    reduceIte]
  rfl

private theorem witnessLoop_find_bb1 :
    witnessLoopFunction.findBlock "bb1" = some
      { name := "bb1"
        instrs := [.phi "%r0" (.int 1)
          [("bb0", .imm (.int 1 1)), ("bb2", .imm (.int 1 0))]]
        term := .condbr (.reg "%r0") "bb2" "bb3" } := by decide

private theorem witnessLoop_find_bb2 :
    witnessLoopFunction.findBlock "bb2" = some
      { name := "bb2", instrs := [], term := .br "bb1" } := by decide

private theorem witnessLoop_find_bb3 :
    witnessLoopFunction.findBlock "bb3" = some
      { name := "bb3", instrs := [], term := .ret (.int 64) (some (.imm (.int 64 0))) } := by decide

private theorem witnessLoop_phi_bb0 :
    phiIncoming "bb0" [("bb0", .imm (.int 1 1)), ("bb2", .imm (.int 1 0))]
      = some (.imm (.int 1 1)) := by decide

private theorem witnessLoop_phi_bb2 :
    phiIncoming "bb2" [("bb0", .imm (.int 1 1)), ("bb2", .imm (.int 1 0))]
      = some (.imm (.int 1 0)) := by decide

theorem witnessLoop_step_header_true (s : State)
    (hpc : s.pc = "bb1") (hpre : s.pre = some "bb0") :
    step noCalls witnessLoopFunction s =
      .jump { s with env := (("%r0", .int 1 1) :: s.env), pc := "bb2", pre := some "bb1" } := by
  simp only [step, hpc, witnessLoop_find_bb1]
  simp only [denoteCode, denoteRun, phiSelect, hpre, witnessLoop_phi_bb0,
    evalOperand, Const.toValue, State.bindAll, State.bind, execTerm,
    lookupName_cons_self, List.nil_append, reduceIte]
  rw [hpc]

theorem witnessLoop_step_body (s : State)
    (hpc : s.pc = "bb2") (hpre : s.pre = some "bb1") :
    step noCalls witnessLoopFunction s =
      .jump { s with pc := "bb1", pre := some "bb2" } := by
  simp only [step, hpc, witnessLoop_find_bb2, denoteCode, denoteRun,
    State.bindAll, execTerm, List.nil_append]

theorem witnessLoop_step_header_false (s : State)
    (hpc : s.pc = "bb1") (hpre : s.pre = some "bb2") :
    step noCalls witnessLoopFunction s =
      .jump { s with env := (("%r0", .int 1 0) :: s.env), pc := "bb3", pre := some "bb1" } := by
  simp only [step, hpc, witnessLoop_find_bb1]
  simp only [denoteCode, denoteRun, phiSelect, hpre, witnessLoop_phi_bb2,
    evalOperand, Const.toValue, State.bindAll, State.bind, execTerm,
    lookupName_cons_self, List.nil_append, reduceIte,
    if_neg (by decide : ¬ ((0 : BitVec 1) = 1))]
  rw [hpc]

theorem witnessLoop_step_exit (s : State) (hpc : s.pc = "bb3") :
    step noCalls witnessLoopFunction s = .ret (some (.int 64 0)) s := by
  simp only [step, hpc, witnessLoop_find_bb3]
  simp only [denoteCode, denoteRun, execTerm, evalOperand, Const.toValue,
    State.bindAll, lookupName_cons_self, List.nil_append, reduceIte]

theorem witnessLoop_iter (s : State) (h : witnessLoopHead 0 s) :
    ∃ s', Jumps 3 witnessLoopFunction s s' ∧ witnessLoopHead 1 s' := by
  rcases h with ⟨-, hpc, hpre⟩ | ⟨h01, -⟩
  · let s1 : State :=
      { s with env := (("%r0", .int 1 1) :: s.env), pc := "bb2", pre := some "bb1" }
    let s2 : State := { s1 with pc := "bb1", pre := some "bb2" }
    let s3 : State :=
      { s2 with env := (("%r0", .int 1 0) :: s2.env), pc := "bb3", pre := some "bb1" }
    refine ⟨s3, ?_, Or.inr ⟨rfl, rfl⟩⟩
    have h1 := witnessLoop_step_header_true s hpc hpre
    have h2 := witnessLoop_step_body s1 rfl rfl
    have h3 := witnessLoop_step_header_false s2 rfl rfl
    exact Jumps.step (n := 2) (s' := s1) h1
      (Jumps.step (n := 1) (s' := s2) h2
        (Jumps.step (n := 0) (s' := s3) h3 (Jumps.zero witnessLoopFunction s3)))
  · omega

theorem witnessLoop_exit (s : State) (h : witnessLoopHead 1 s) :
    ∃ v s', step noCalls witnessLoopFunction s = .ret v s' := by
  rcases h with ⟨h10, -⟩ | ⟨-, hpc⟩
  · omega
  · exact ⟨_, _, witnessLoop_step_exit s hpc⟩

/-- The concrete `loop_walk` instance at the emitted loop and fuel `4`. -/
theorem witnessLoop_run (s : State) (h : witnessLoopHead 0 s) :
    ∃ s₁ v s₂, Jumps 3 witnessLoopFunction s s₁ ∧ witnessLoopHead 1 s₁ ∧
      step noCalls witnessLoopFunction s₁ = .ret v s₂ ∧
      runFuel noCalls 4 witnessLoopFunction s = some (.ret v s₂.mem) := by
  obtain ⟨s₁, v, s₂, hj, hH, hret, hfuel⟩ :=
    loop_walk witnessLoopFunction witnessLoopHead 0 1 3 (by omega)
      (fun j hj0 hj1 s hs => by
        have hj0' : j = 0 := by omega
        subst hj0'
        exact witnessLoop_iter s hs)
      (fun s hs => witnessLoop_exit s hs) s h
  exact ⟨s₁, v, s₂, by simpa using hj, hH, hret, by simpa using hfuel⟩

/-- The two-block literal the loop lemma's schema instance walks: `h` branches to
`e`, and `e` returns 0. -/
private def loopFixture : Function where
  name := "loop"
  retTy := .int 64
  params := []
  blocks :=
    [{ name := "h", instrs := [], term := .br "e" },
     { name := "e", instrs := [], term := .ret (.int 64) (some (.imm (.int 64 0))) }]

private def loopFixtureStart : State :=
  { env := [], mem := [], next := 0, pc := "h", pre := none }

private def loopFixtureEnd : State :=
  { env := [], mem := [], next := 0, pc := "e", pre := some "h" }

private theorem loopFixture_find_h :
    loopFixture.findBlock "h" = some { name := "h", instrs := [], term := .br "e" } := by
  decide

private theorem loopFixture_find_e :
    loopFixture.findBlock "e" = some
      { name := "e", instrs := [], term := .ret (.int 64) (some (.imm (.int 64 0))) } := by
  decide

private theorem loopFixture_step_h (s : State) (hpc : s.pc = "h") :
    step noCalls loopFixture s = .jump { s with pc := "e", pre := some "h" } := by
  simp only [step, hpc, loopFixture_find_h]
  simp only [denoteCode_nil, execTerm]
  rw [hpc]

private theorem loopFixture_step_e (s : State) (hpc : s.pc = "e") :
    step noCalls loopFixture s = .ret (some (.int 64 0)) s := by
  simp only [step, hpc, loopFixture_find_e]
  simp only [denoteCode_nil, execTerm, evalOperand, Const.toValue, reduceIte]

private def witnessIteBuild : Build :=
  { blocks :=
      [{ name := "bb0", instrs := [],
         term := .condbr (.imm (.int 1 1)) "bb1" "bb2" },
       { name := "bb1", instrs := [], term := .br "bb3" },
       { name := "bb2", instrs := [], term := .br "bb3" },
       { name := "bb3", instrs := [], term := .unreachable }],
    cur := some 3, regNext := 0, bbNext := 4, env := [] }

/-- E1 witness: `ite` of `boolLit true` and two skips opens `bb1`/`bb2`/`bb3` at
the empty builder, branches `bb0` on the literal, and leaves the merged empty
environment. -/
example :
    (lowerStmt (.ite ⟨0, 0⟩ (.boolLit ⟨0, 0⟩ true) (.skip ⟨0, 0⟩)
      (.skip ⟨0, 0⟩))).run witnessBuild = .ok ((), witnessIteBuild) := by
  rw [lowerStmt_ite_run]
  simp only [witnessBuild, witnessIteBuild, freshBb_run, lowerExpr_boolLit_run,
    reduceIte, fromExcept_run, expectScalar_eq, terminate_run_some,
    terminate_run_zero, terminate_run_one, terminate_run_two, pushNamed_run,
    curName_run_some, lowerStmt_skip_run, ensureBlock_run_some, mergeEnv,
    List.foldlM, pure_run, bind_run, openBlock, appendBlock, updateAt,
    List.length, List.nil_append, immInt] <;> rfl

/-- E2 witness: the header phi emitter emits one `phi` at the scalar builder. -/
example :
    (emitPhis "bb0" [("%r0", .int 8, .imm (.int 8 7))]).run witnessScalarBuild =
      .ok ((), { witnessScalarBuild with
        blocks := [{ openBlock "bb0" with
          instrs := [.phi "%r0" (.int 8) [("bb0", .imm (.int 8 7))]] }] }) := by
  simp only [emitPhis_run_cons, emitPhis_run_nil, witnessScalarBuild, witnessBuild,
    emit_run_some, ensureBlock_run_some, updateAt, List.nil_append, openBlock,
    pure_run, bind_run, List.length] <;> rfl

/-- E2 witness: the header plan emits `%r0 = phi` and records the phi's register. -/
example :
    (loopPhiPlanFrom "bb0" witnessScalarBuild.env [] [0]).run witnessScalarBuild =
      .ok ([(0, Val.scalar (.int 8) (.reg "%r0"))],
        { blocks := [{ openBlock "bb0" with
            instrs := [.phi "%r0" (.int 8) [("bb0", .imm (.int 8 7))]] }],
          cur := some 0, regNext := 1, bbNext := 1,
          env := [(0, Val.scalar (.int 8) (.imm (.int 8 7)))] }) := by
  simp only [loopPhiPlanFrom_run_cons, loopPhiPlanFrom_run_nil,
    witnessScalarBuild, witnessBuild, lookupEnv, List.find?, phiOf_run_scalar,
    freshReg_run, emitPhis_run_cons, emitPhis_run_nil, emit_run_some,
    ensureBlock_run_some, pure_run, bind_run, updateAt, List.nil_append,
    List.length, openBlock, reduceIte] <;> rfl

private theorem fixPhi_latch_witness (v : Operand) (st : Build)
    (h : st.cur = some 1)
    (hb : st.blocks =
      [{ name := "h", instrs := [.phi "%r0" (.int 8) [("entry", .imm (.int 8 1))]],
         term := .condbr (.reg "%r0") "latch" "exit" },
       { name := "latch", instrs := [], term := .br "h" }]) :
    (fixPhi 0 "%r0" v).run st =
      .ok ((), { st with
        blocks := updateAt 0
          (fun b => { b with instrs := b.instrs.map (addPhiIncoming "%r0" "latch" v) })
          st.blocks }) := by
  rw [fixPhi_run 0 "%r0" v st 1 ⟨"latch", [], .br "h"⟩
    ⟨"h", [.phi "%r0" (.int 8) [("entry", .imm (.int 8 1))]],
      .condbr (.reg "%r0") "latch" "exit"⟩ h (by rw [hb]; rfl) (by rw [hb]; rfl)]

private def witnessFixLoopIn : Build :=
  { blocks :=
      [{ name := "h", instrs := [.phi "%r0" (.int 8) [("entry", .imm (.int 8 1))]],
         term := .condbr (.reg "%r0") "latch" "exit" },
       { name := "latch", instrs := [], term := .br "h" }],
    cur := some 1, regNext := 1, bbNext := 2, env := [] }

private def witnessFixLoopOut : Build :=
  { blocks :=
      [{ name := "h",
         instrs := [.phi "%r0" (.int 8)
           [("entry", .imm (.int 8 1)), ("latch", .imm (.int 8 9))]],
         term := .condbr (.reg "%r0") "latch" "exit" },
       { name := "latch", instrs := [], term := .br "h" }],
    cur := some 1, regNext := 1, bbNext := 2, env := [] }

/-- E3 witness: the latch fixup appends its `"latch"` incoming to the header's
one phi and leaves the block count unchanged. -/
example :
    (fixLoopPhis 0 [(0, Val.scalar (.int 8) (.imm (.int 8 9)))]
      [(0, Val.scalar (.int 8) (.reg "%r0"))]).run witnessFixLoopIn =
      .ok ((), witnessFixLoopOut) := by
  simp only [witnessFixLoopIn, witnessFixLoopOut, fixLoopPhis_run_cons,
    fixLoopPhis_run_nil, fixLoopEntry_run_scalar, fixPhi_latch_witness,
    addPhiIncoming_phi, if_pos (by decide : ("%r0" == "%r0") = true),
    pure_run, bind_run, updateAt, List.map, List.append, List.nil_append,
    reduceIte] <;> rfl

private def witnessWhileBuild : Build :=
  { blocks :=
      [{ name := "bb0", instrs := [], term := .br "bb1" },
       { name := "bb1", instrs := [],
         term := .condbr (.imm (.int 1 0)) "bb2" "bb3" },
       { name := "bb2", instrs := [], term := .br "bb1" },
       { name := "bb3", instrs := [], term := .unreachable }],
    cur := some 3, regNext := 0, bbNext := 4, env := [] }

/-- E4 witness: `while (boolLit false) skip` emits `bb0 → bb1` with the
condition's `condbr`, an empty body `bb2` branching back, and an open `bb3`; the
exit environment is `replaceEnv [] [] = []`. -/
example :
    (lowerStmt (.while ⟨0, 0⟩ (.boolLit ⟨0, 0⟩ false) (.skip ⟨0, 0⟩))).run
        witnessBuild = .ok ((), witnessWhileBuild) := by
  rw [lowerStmt_while_run]
  simp only [witnessBuild, witnessWhileBuild, freshBb_run, ensureBlock_run_some,
    curName_run_zero, curName_run_some, terminate_run_zero, terminate_run_one,
    terminate_run_two, pushNamed_run, loopPhiPlan_eq, loopPhiPlanFrom_run_nil,
    lowerExpr_boolLit_run, fromExcept_run, expectScalar_eq, lowerStmt_skip_run,
    fixLoopPhis_run_nil, replaceEnv_nil, assignedIds, List.filter, List.map,
    List.contains, List.elem, List.any, List.nil_append, List.length, openBlock,
    appendBlock, updateAt, immInt, reduceIte, bind_run, get_run] <;> rfl

/-- E5 witness: the schema loop's one jump from `h` to `e`. -/
example : Jumps 1 loopFixture loopFixtureStart loopFixtureEnd := by
  simpa [loopFixtureStart, loopFixtureEnd] using
    (Jumps.step (loopFixture_step_h loopFixtureStart rfl)
      (Jumps.zero loopFixture loopFixtureEnd))

/-- E5 witness: one jump exhausts fuel 1. -/
example : runFuel noCalls 1 loopFixture loopFixtureStart = none :=
  runFuel_of_jumps (n := 1) (by
    simpa [loopFixtureStart, loopFixtureEnd] using
      (Jumps.step (loopFixture_step_h loopFixtureStart rfl)
        (Jumps.zero loopFixture loopFixtureEnd)))

/-- E5 witness: the `ret` at `e` completes at fuel 1. -/
example : runFuel noCalls 1 loopFixture loopFixtureEnd =
    some (.ret (some (.int 64 0)) []) :=
  runFuel_ret_of_step (n := 0) (loopFixture_step_e loopFixtureEnd rfl)

/-- E6 witness: `loop_walk` at the schema loop with `H j s := s.pc = (if j = 0
then "h" else "e")`, `i = 0`, `N = 1`, `K = 1`, supplying both the one jump and
the one `ret`. -/
example (s : State) (hs : s.pc = (if 0 = 0 then "h" else "e")) :
    ∃ s₁ v s₂, Jumps (1 * (1 - 0)) loopFixture s s₁ ∧
      (s₁.pc = (if 1 = 0 then "h" else "e")) ∧
      step noCalls loopFixture s₁ = .ret v s₂ ∧
      runFuel noCalls (1 * (1 - 0) + 1) loopFixture s = some (.ret v s₂.mem) := by
  refine loop_walk loopFixture (fun j s => s.pc = (if j = 0 then "h" else "e")) 0 1 1
    (by omega) ?_ ?_ s ?_
  · intro j hj0 hj1 s hs
    have hj : j = 0 := by omega
    subst hj
    refine ⟨{ s with pc := "e", pre := some "h" }, ?_, ?_⟩
    · simpa using
        (Jumps.step (loopFixture_step_h s (by simpa using hs))
          (Jumps.zero loopFixture _))
    · simp
  · intro s hs
    exact ⟨_, _, loopFixture_step_e s (by simpa using hs)⟩
  · simpa using hs

/-- E7 witness: `witnessLoop_run` at the emitted loop entered from `bb0`. -/
example (s : State) (hpc : s.pc = "bb1") (hpre : s.pre = some "bb0") :
    ∃ s₁ v s₂, Jumps 3 witnessLoopFunction s s₁ ∧ witnessLoopHead 1 s₁ ∧
      step noCalls witnessLoopFunction s₁ = .ret v s₂ ∧
      runFuel noCalls 4 witnessLoopFunction s = some (.ret v s₂.mem) :=
  witnessLoop_run s (Or.inl ⟨rfl, hpc, hpre⟩)

-- Eval.lean trailer
#print axioms emitPhis
#print axioms loopPhiPlanFrom
#print axioms loopPhiPlan
#print axioms emitPhis_eq_for
#print axioms loopPhiPlanFrom_eq_inline
#print axioms fixLoopEntry
#print axioms fixLoopPhis
#print axioms fixLoopPhis_eq_inline
#print axioms emitPhis_run_nil
#print axioms emitPhis_run_cons
#print axioms loopPhiPlanFrom_run_nil
#print axioms loopPhiPlanFrom_run_cons
#print axioms loopPhiPlan_eq
#print axioms fixLoopPhis_run_nil
#print axioms fixLoopPhis_run_cons
#print axioms lowerStmt_ite_run
#print axioms lowerStmt_while_run
#print axioms Jumps
#print axioms runFuel_of_jumps
#print axioms runFuel_ret_of_step
#print axioms loop_walk
#print axioms witnessLoopStmt
#print axioms witnessLoopEntry
#print axioms witnessLoopBuild
#print axioms witnessLoopFunction
#print axioms witnessLoopHead
#print axioms witnessLoop_lowering
#print axioms witnessLoop_step_header_true
#print axioms witnessLoop_step_body
#print axioms witnessLoop_step_header_false
#print axioms witnessLoop_step_exit
#print axioms witnessLoop_iter
#print axioms witnessLoop_exit
#print axioms witnessLoop_run
