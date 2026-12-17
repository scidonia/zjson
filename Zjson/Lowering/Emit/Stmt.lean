/-
Statement lowering: sequential statements, declarations, assignments, stores,
conditionals, loops, and returns, with the control-flow graph the branch and phi
rules describe.

A local is an SSA value in the builder environment. An `ite` joins its two arms
by branching both to a block whose phis cover every local the arms changed; a
`while` evaluates its condition in a header whose phis carry one entry for the
preheader and one for the latch, for every local the body assigns. A block
opened after a terminator is a real predecessor of the following join or
header, so its edge may carry an incoming value.
-/

import Zjson.Lowering.Emit.Expr

namespace Zjson.Lowering.Emit

open LeanLLVM

/-- The value bound to a local in an environment, if any. -/
def lookupEnv (env : List (Core.LocalId × Val)) (x : Core.LocalId) : Option Val :=
  (env.find? (fun kv => kv.1 == x)).map (·.2)

/-- Replace each planned local's value in an environment, keeping its order. -/
def replaceEnv (env : List (Core.LocalId × Val))
    (phiPlan : List (Core.LocalId × Val)) : List (Core.LocalId × Val) :=
  env.map fun kv =>
    match phiPlan.find? (fun p => p.1 == kv.1) with
    | some p => (kv.1, p.2)
    | none => kv

/-- The phi components of one local's value, naming a freshly allocated
destination register per scalar component: one for a scalar, the pointer and
then the length for a slice. -/
def phiOf (_x : Core.LocalId) : Val → LowerM (List (String × Ty × Operand))
  | .scalar ty op => do
      let r ← freshReg
      pure [(r, ty, op)]
  | .slice p l => do
      let rp ← freshReg
      let rl ← freshReg
      pure [(rp, .ptr, p), (rl, .int 64, l)]

/-- Append an incoming edge to the phi named `dest`. -/
def addPhiIncoming (dest label : String) (v : Operand) : Instr → Instr
  | .phi d ty inc =>
      if d == dest then Instr.phi d ty (inc ++ [(label, v)]) else .phi d ty inc
  | other => other

/-- Append an incoming edge to the placeholder phi named `dest` in the block at
`headerIdx`. The predecessor is the open block, which is the latch that branches
back to the header. -/
def fixPhi (headerIdx : Nat) (dest : String) (v : Operand) : LowerM Unit := do
  let label ← curName
  let b ← get
  match b.blocks[headerIdx]? with
  | some _ =>
      set { b with
        blocks := updateAt headerIdx (fun blk =>
          { blk with instrs := blk.instrs.map (addPhiIncoming dest label v) }) b.blocks }
  | none => pure ()

/-- Merge two arms' values into a join phi. A scalar emits one phi; a slice
emits one for the pointer and one for the length, because the pair differs at
all whenever this is called. -/
def mergeVal (s : Core.Span) (_x : Core.LocalId) (vt ve : Val)
    (thenEnd elseEnd : String) : LowerM Val :=
  match vt, ve with
  | .scalar tyt ot, .scalar tye oe =>
      if tyt == tye then do
        let r ← freshReg
        emit (.phi r tyt [(thenEnd, ot), (elseEnd, oe)])
        pure (.scalar tyt (.reg r))
      else throw { span := s, kind := .typeMismatch tyt tye }
  | .slice pt lt, .slice pe le => do
      let rp ← freshReg
      emit (.phi rp .ptr [(thenEnd, pt), (elseEnd, pe)])
      let rl ← freshReg
      emit (.phi rl (.int 64) [(thenEnd, lt), (elseEnd, le)])
      pure (.slice (.reg rp) (.reg rl))
  | .scalar ty _, .slice _ _ => throw { span := s, kind := .typeMismatch ty .ptr }
  | .slice _ _, .scalar ty _ => throw { span := s, kind := .typeMismatch ty .ptr }

/-- The environment after a conditional: every pre-branch local takes the value
both arms agree on, or the result of a join phi when they differ. A local the
arms leave alone keeps its pre-branch value. -/
def mergeEnv (s : Core.Span) (env0 envThen envElse : List (Core.LocalId × Val))
    (thenEnd elseEnd : String) : LowerM (List (Core.LocalId × Val)) :=
  env0.foldlM (init := []) fun acc kv => do
    let x := kv.1
    match lookupEnv envThen x, lookupEnv envElse x with
    | some vt, some ve =>
        if vt == ve then
          pure (acc ++ [(x, vt)])
        else do
          let v ← mergeVal s x vt ve thenEnd elseEnd
          pure (acc ++ [(x, v)])
    | _, _ => pure (acc ++ [kv])

/-- A structural size of a statement, the measure the lowering recursion
decreases by. It counts each node once and is monotone in the subtree size, so a
body is always smaller than the statement that contains it. -/
def stmtSize : Core.Stmt → Nat
  | .skip _ => 1
  | .seq _ a b => 1 + stmtSize a + stmtSize b
  | .decl _ _ _ _ _ body => 1 + stmtSize body
  | .assign _ _ _ => 1
  | .store _ _ _ _ => 1
  | .block _ body => 1 + stmtSize body
  | .ite _ _ t e => 1 + stmtSize t + stmtSize e
  | .while _ _ body => 1 + stmtSize body
  | .ret _ _ => 1

mutual

/-- Lower one core statement. Every constructor is matched by name. -/
def lowerStmt : Core.Stmt → LowerM Unit
  | .skip _ => pure ()
  | .seq _ a b => do
      lowerStmt a
      lowerStmt b
  | .decl _ _ x _ init body => do
      let v ← lowerExpr init
      modify fun st => { st with env := (x, v) :: st.env }
      lowerStmt body
      modify fun st => { st with env := st.env.tail }
  | .assign s x rhs => do
      let v ← lowerExpr rhs
      let _ ← lookupLocal s x
      bindLocal x v
  | .store s sl i v => do
      let vs ← lowerExpr sl
      let (p, _) ← fromExcept (expectSlice s vs)
      let vi ← lowerExpr i
      let oi ← indexOperand s vi
      let vv ← lowerExpr v
      let ov ← byteOperand s vv
      let rp ← freshReg
      emit (.gep rp (.int 8) p oi)
      emit (.store (.int 8) ov (.reg rp))
  | .block _ body => lowerStmt body
  | .ite s c t e => lowerIte s c t e
  | .while s c b => lowerWhile s c b
  | .ret s e => do
      let v ← lowerExpr e
      let (ty, op) ← fromExcept (expectScalar s v)
      terminate (.ret ty (some op))
termination_by s => 2 * stmtSize s + 1
decreasing_by all_goals ((try simp only [stmtSize]) <;> omega)

/-- Lower a conditional: a `condbr` to two arm blocks that both branch to a join,
whose phis merge every local the arms changed. An arm that ends in a terminator
gets a fresh block for its edge, so the join still has a predecessor there. -/
def lowerIte : Core.Span → Core.Expr → Core.Stmt → Core.Stmt → LowerM Unit
  | s, c, t, e => do
      let thenBb ← freshBb
      let elseBb ← freshBb
      let joinBb ← freshBb
      let st0 ← get
      let env0 := st0.env
      let vc ← lowerExpr c
      let (_, cop) ← fromExcept (expectScalar s vc)
      terminate (.condbr cop thenBb elseBb)
      pushNamed thenBb
      lowerStmt t
      let envThen := (← get).env
      ensureBlock
      let thenEnd ← curName
      terminate (.br joinBb)
      modify fun st => { st with env := env0 }
      pushNamed elseBb
      lowerStmt e
      let envElse := (← get).env
      ensureBlock
      let elseEnd ← curName
      terminate (.br joinBb)
      pushNamed joinBb
      let merged ← mergeEnv s env0 envThen envElse thenEnd elseEnd
      modify fun st => { st with env := merged }
termination_by _s _c t e => 2 * stmtSize t + 2 * stmtSize e + 2
decreasing_by all_goals ((try simp only [stmtSize]) <;> omega)

/-- Lower a loop: a preheader branch to a header whose phis carry the entry and
the back edge for every local the body assigns, the condition in the header, the
body branching back, and the exit after. -/
def lowerWhile : Core.Span → Core.Expr → Core.Stmt → LowerM Unit
  | s, c, b => do
      ensureBlock
      let pre ← curName
      let headerBb ← freshBb
      let bodyBb ← freshBb
      let afterBb ← freshBb
      terminate (.br headerBb)
      pushNamed headerBb
      let headerIdx := ((← get).cur).getD 0
      let st0 ← get
      let env0 := st0.env
      let ids := assignedIds b
      let phiIds := (env0.filter (fun kv => ids.contains kv.1)).map (·.1)
      let phiPlan ← phiIds.foldlM (init := []) fun acc x => do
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
          | none => pure acc
      let headerEnv := replaceEnv env0 phiPlan
      modify fun st => { st with env := headerEnv }
      let vc ← lowerExpr c
      let (_, cop) ← fromExcept (expectScalar s vc)
      terminate (.condbr cop bodyBb afterBb)
      pushNamed bodyBb
      lowerStmt b
      let envBody := (← get).env
      ensureBlock
      for pv in phiPlan do
        let x := pv.1
        match lookupEnv envBody x, pv.2 with
        | some ev, .scalar _ (.reg rd) =>
            match ev with
            | .scalar _ eo => fixPhi headerIdx rd eo
            | .slice _ _ => pure ()
        | some ev, .slice (.reg rp) (.reg rl) =>
            match ev with
            | .slice ep el => do
                fixPhi headerIdx rp ep
                fixPhi headerIdx rl el
            | .scalar _ _ => pure ()
        | _, _ => pure ()
      terminate (.br headerBb)
      pushNamed afterBb
      modify fun st => { st with env := headerEnv }
termination_by _s _c b => 2 * stmtSize b + 2
decreasing_by all_goals ((try simp only [stmtSize]) <;> omega)

end

end Zjson.Lowering.Emit
