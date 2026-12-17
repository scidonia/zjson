import Zjson.Lowering.Emit.Stmt

namespace Zjson.Lowering.Pack

open LeanLLVM
open Zjson.Core (Expr Stmt Span LocalId CmpOp Coercion)
open Zjson.Lowering.Emit

/-- The concrete builder the equation witnesses instantiate at: the entry block
`bb0` open at index 0, no registers allocated, one block name used, no locals. -/
def witnessBuild : Build :=
  { blocks := [openBlock "bb0"], cur := some 0, regNext := 0, bbNext := 1, env := [] }

/-- The witness builder with no open block. -/
def witnessClosed : Build := { witnessBuild with cur := none }

/-- The witness builder with one scalar local bound: `0 ↦ i8 7`. -/
def witnessScalarBuild : Build :=
  { witnessBuild with env := [(0, Val.scalar (.int 8) (.imm (.int 8 7)))] }

/-- The witness builder with one slice local bound: `0 ↦ (%p0, 4)`. -/
def witnessSliceBuild : Build :=
  { witnessBuild with env := [(0, Val.slice (.reg "%p0") (.imm (.int 64 4)))] }

/-- One step of `mergeEnv`'s fold over the pre-branch environment. -/
def mergeEnvStep (s : Core.Span) (envThen envElse : List (Core.LocalId × Val))
    (te ee : String) (acc : List (Core.LocalId × Val)) (kv : Core.LocalId × Val) :
    LowerM (List (Core.LocalId × Val)) := do
  let x := kv.1
  match lookupEnv envThen x, lookupEnv envElse x with
  | some vt, some ve =>
      if vt == ve then
        pure (acc ++ [(x, vt)])
      else do
        let v ← mergeVal s x vt ve te ee
        pure (acc ++ [(x, v)])
  | _, _ => pure (acc ++ [kv])

/-- `mergeEnv`'s fold with an explicit accumulator, so its run equations can be
stated at every step. -/
def mergeEnvFrom (s : Core.Span) (envThen envElse : List (Core.LocalId × Val))
    (te ee : String) (acc env0 : List (Core.LocalId × Val)) :
    LowerM (List (Core.LocalId × Val)) :=
  env0.foldlM (init := acc) (mergeEnvStep s envThen envElse te ee)

private theorem updateAt_zero (f : Block → Block) (b : Block) (bs : List Block) :
    updateAt 0 f (b :: bs) = f b :: bs := by
  rfl

private theorem updateAt_succ (n : Nat) (f : Block → Block) (b : Block) (bs : List Block) :
    updateAt (n + 1) f (b :: bs) = b :: updateAt n f bs := by
  rfl

private theorem updateAt_nil (n : Nat) (f : Block → Block) :
    updateAt n f [] = [] := by
  cases n <;> rfl

theorem updateAt_appendBlock (bs : List Block) (blk : Block) (f : Block → Block) :
    updateAt bs.length f (appendBlock bs blk) = appendBlock bs (f blk) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [appendBlock, List.cons_append, List.length_cons]
      rw [updateAt_succ]
      exact congrArg (List.cons b) ih

/-- S1 witness: the append-length update at a two-block list. -/
example :
    updateAt 2 (fun b => { b with term := .br "x" })
        (appendBlock [openBlock "bb0", openBlock "bb1"] (openBlock "bb2")) =
      [openBlock "bb0", openBlock "bb1",
        { openBlock "bb2" with term := .br "x" }] := by
  rfl

private theorem appendBlock_eq (bs : List Block) (blk : Block) :
    appendBlock bs blk = bs ++ [blk] := by
  rfl

private theorem openBlock_eq (name : String) :
    openBlock name = { name := name, instrs := [], term := Term.unreachable } := by
  rfl

private theorem getElem?_length_appendBlock (bs : List Block) (blk : Block) :
    (appendBlock bs blk)[bs.length]? = some blk := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [appendBlock, List.cons_append, List.length_cons]
      exact ih

theorem pure_run {α : Type} (a : α) (st : Build) :
    (pure a : LowerM α).run st = .ok (a, st) := by
  rfl

theorem throw_run {α : Type} (e : LowerError) (st : Build) :
    (throw e : LowerM α).run st = .error e := by
  rfl

theorem get_run (st : Build) :
    (get : LowerM Build).run st = .ok (st, st) := by
  rfl

theorem set_run (st' : Build) (st : Build) :
    (set st' : LowerM Unit).run st = .ok ((), st') := by
  rfl

theorem modify_run (f : Build → Build) (st : Build) :
    (modify f : LowerM Unit).run st = .ok ((), f st) := by
  rfl

theorem bind_run {α β : Type} (m : LowerM α) (k : α → LowerM β) (st : Build) :
    (m >>= k).run st =
      (match m.run st with
       | .error e => .error e
       | .ok (a, st') => (k a).run st') := by
  rw [StateT.run_bind]
  cases h : m.run st with
  | error e => rfl
  | ok p =>
      obtain ⟨a, st'⟩ := p
      rfl

/-- S9 witness: `pure` returns its value and leaves the state. -/
example : (pure () : LowerM Unit).run witnessBuild = .ok ((), witnessBuild) := by
  rw [pure_run]

/-- S9 witness: `bind` threads `get` into `pure`. -/
example : ((get : LowerM Build) >>= fun b => pure b).run witnessBuild =
    .ok (witnessBuild, witnessBuild) := by
  rw [bind_run, get_run]
  rfl

theorem freshReg_run (st : Build) :
    freshReg.run st =
      .ok ("%r" ++ toString st.regNext, { st with regNext := st.regNext + 1 }) := by
  simp only [freshReg, bind_run, get_run, set_run] <;> rfl

theorem freshBb_run (st : Build) :
    freshBb.run st =
      .ok ("bb" ++ toString st.bbNext, { st with bbNext := st.bbNext + 1 }) := by
  simp only [freshBb, bind_run, get_run, set_run] <;> rfl

/-- S2 witness: a fresh register at the empty builder. -/
example : freshReg.run witnessBuild = .ok ("%r0", { witnessBuild with regNext := 1 }) := by
  rw [freshReg_run]
  rfl

/-- S2 witness: a fresh block name at the empty builder. -/
example : freshBb.run witnessBuild = .ok ("bb1", { witnessBuild with bbNext := 2 }) := by
  rw [freshBb_run]
  rfl

theorem ensureBlock_run_none (st : Build) (h : st.cur = none) :
    ensureBlock.run st =
      .ok ((), { st with
        blocks := appendBlock st.blocks (openBlock ("bb" ++ toString st.bbNext)),
        cur := some st.blocks.length,
        bbNext := st.bbNext + 1 }) := by
  simp only [ensureBlock, bind_run, get_run, set_run, h] <;> rfl

theorem ensureBlock_run_some (st : Build) (idx : Nat) (h : st.cur = some idx) :
    ensureBlock.run st = .ok ((), st) := by
  simp only [ensureBlock, bind_run, get_run, h] <;> rfl

/-- S3 witness: `ensureBlock` opens `bb1` when no block is open. -/
example : ensureBlock.run witnessClosed =
    .ok ((), { witnessClosed with
      blocks := [openBlock "bb0", openBlock "bb1"],
      cur := some 1,
      bbNext := 2 }) := by
  rw [ensureBlock_run_none witnessClosed rfl]
  rfl

/-- S3 witness: `ensureBlock` leaves an open block alone. -/
example : ensureBlock.run witnessBuild = .ok ((), witnessBuild) := by
  rw [ensureBlock_run_some witnessBuild 0 rfl]

theorem pushNamed_run (name : String) (st : Build) :
    (pushNamed name).run st =
      .ok ((), { st with
        blocks := appendBlock st.blocks (openBlock name),
        cur := some st.blocks.length }) := by
  simp only [pushNamed, bind_run, get_run, set_run] <;> rfl

/-- S4 witness: `pushNamed "then"` opens it at index 1. -/
example : (pushNamed "then").run witnessBuild =
    .ok ((), { witnessBuild with
      blocks := [openBlock "bb0", openBlock "then"],
      cur := some 1 }) := by
  rw [pushNamed_run]
  rfl

theorem emit_run_some (i : Instr) (st : Build) (idx : Nat) (h : st.cur = some idx) :
    (emit i).run st =
      .ok ((), { st with
        blocks := updateAt idx (fun blk => { blk with instrs := blk.instrs ++ [i] })
          st.blocks }) := by
  simp only [emit, bind_run, get_run, set_run, h, ensureBlock_run_some st idx h] <;> rfl

theorem emit_run_none (i : Instr) (st : Build) (h : st.cur = none) :
    (emit i).run st =
      .ok ((), { st with
        blocks := updateAt st.blocks.length
          (fun blk => { blk with instrs := blk.instrs ++ [i] })
          (appendBlock st.blocks (openBlock ("bb" ++ toString st.bbNext))),
        cur := some st.blocks.length,
        bbNext := st.bbNext + 1 }) := by
  simp only [emit, bind_run, get_run, set_run, ensureBlock_run_none st h] <;> rfl

/-- S5 witness: `emit` appends to the open block. -/
example : (emit (.binop "%r1" .add 64 (.reg "%r0") (.imm (.int 64 1)))).run witnessBuild =
    .ok ((), { witnessBuild with
      blocks := [{ openBlock "bb0" with
        instrs := [.binop "%r1" .add 64 (.reg "%r0") (.imm (.int 64 1))] }] }) := by
  rw [emit_run_some _ witnessBuild 0 rfl]
  rfl

/-- S5 witness: `emit` opens `bb1` when no block is open. -/
example : (emit (.binop "%r1" .add 64 (.reg "%r0") (.imm (.int 64 1)))).run witnessClosed =
    .ok ((), { witnessClosed with
      blocks := [openBlock "bb0",
        { openBlock "bb1" with
          instrs := [.binop "%r1" .add 64 (.reg "%r0") (.imm (.int 64 1))] }],
      cur := some 1,
      bbNext := 2 }) := by
  rw [emit_run_none _ witnessClosed rfl]
  rfl

theorem terminate_run_some (t : Term) (st : Build) (idx : Nat) (h : st.cur = some idx) :
    (terminate t).run st =
      .ok ((), { st with
        blocks := updateAt idx (fun blk => { blk with term := t }) st.blocks,
        cur := none }) := by
  simp only [terminate, bind_run, get_run, set_run, h, ensureBlock_run_some st idx h] <;> rfl

theorem terminate_run_none (t : Term) (st : Build) (h : st.cur = none) :
    (terminate t).run st =
      .ok ((), { st with
        blocks := updateAt st.blocks.length (fun blk => { blk with term := t })
          (appendBlock st.blocks (openBlock ("bb" ++ toString st.bbNext))),
        cur := none,
        bbNext := st.bbNext + 1 }) := by
  simp only [terminate, bind_run, get_run, set_run, ensureBlock_run_none st h] <;> rfl

/-- S6 witness: `terminate` closes an open block. -/
example : (terminate (.br "bb1")).run witnessBuild =
    .ok ((), { witnessBuild with
      blocks := [{ openBlock "bb0" with term := .br "bb1" }],
      cur := none }) := by
  rw [terminate_run_some _ witnessBuild 0 rfl]
  rfl

/-- S6 witness: `terminate` opens `bb1` and terminates it when closed. -/
example : (terminate (.br "bb1")).run witnessClosed =
    .ok ((), { witnessClosed with
      blocks := [openBlock "bb0", { openBlock "bb1" with term := .br "bb1" }],
      bbNext := 2 }) := by
  rw [terminate_run_none _ witnessClosed rfl]
  rfl

theorem curName_run_some (st : Build) (idx : Nat) (blk : Block)
    (h : st.cur = some idx) (hb : st.blocks[idx]? = some blk) :
    curName.run st = .ok (blk.name, st) := by
  simp only [curName, bind_run, get_run, ensureBlock_run_some st idx h, h, hb] <;> rfl

theorem curName_run_some_none (st : Build) (idx : Nat)
    (h : st.cur = some idx) (hb : st.blocks[idx]? = none) :
    curName.run st = .ok ("", st) := by
  simp only [curName, bind_run, get_run, ensureBlock_run_some st idx h, h, hb] <;> rfl

theorem curName_run_none (st : Build) (h : st.cur = none) :
    curName.run st =
      .ok ("bb" ++ toString st.bbNext, { st with
        blocks := appendBlock st.blocks (openBlock ("bb" ++ toString st.bbNext)),
        cur := some st.blocks.length,
        bbNext := st.bbNext + 1 }) := by
  simp only [curName, bind_run, get_run, ensureBlock_run_none st h,
    getElem?_length_appendBlock]
  rfl

/-- S7 witness: `curName` reads the open block's name. -/
example : curName.run witnessBuild = .ok ("bb0", witnessBuild) := by
  rw [curName_run_some witnessBuild 0 (openBlock "bb0") rfl rfl]
  rfl

/-- S7 witness: `curName` opens `bb1` when no block is open. -/
example : curName.run witnessClosed =
    .ok ("bb1", { witnessClosed with
      blocks := [openBlock "bb0", openBlock "bb1"],
      cur := some 1,
      bbNext := 2 }) := by
  rw [curName_run_none witnessClosed rfl]
  rfl

theorem lookupLocal_run (s : Core.Span) (x : Core.LocalId) (st : Build) :
    (lookupLocal s x).run st =
      (match st.env.find? (fun kv => kv.1 == x) with
       | some kv => .ok (kv.2, st)
       | none => .error { span := s, kind := .unboundLocal x }) := by
  simp only [lookupLocal, bind_run, get_run]
  cases h : st.env.find? (fun kv => kv.1 == x) with
  | none => simp only [h]; rfl
  | some kv => simp only [h]; rfl

theorem bindLocal_run (x : Core.LocalId) (v : Val) (st : Build) :
    (bindLocal x v).run st =
      (if st.env.any (fun kv => kv.1 == x) then
        .ok ((), { st with env := rebind st.env x v })
       else .error { span := ⟨0, 0⟩, kind := .unboundLocal x }) := by
  simp only [bindLocal, bind_run, get_run]
  split <;> rfl

/-- S8 witness: `lookupLocal` finds the scalar local. -/
example : (lookupLocal ⟨0, 0⟩ 0).run witnessScalarBuild =
    .ok (Val.scalar (.int 8) (.imm (.int 8 7)), witnessScalarBuild) := by
  rw [lookupLocal_run]
  rfl

/-- S8 witness: `bindLocal` rewrites the bound scalar local. -/
example : (bindLocal 0 (Val.scalar (.int 8) (.imm (.int 8 9)))).run witnessScalarBuild =
    .ok ((), { witnessScalarBuild with
      env := [(0, Val.scalar (.int 8) (.imm (.int 8 9)))] }) := by
  rw [bindLocal_run]
  rfl

theorem lookupEnv_eq (env : List (Core.LocalId × Val)) (x : Core.LocalId) :
    lookupEnv env x = (env.find? (fun kv => kv.1 == x)).map (·.2) := by
  rfl

theorem replaceEnv_nil (phiPlan : List (Core.LocalId × Val)) :
    replaceEnv [] phiPlan = [] := by
  rfl

theorem replaceEnv_cons (kv : Core.LocalId × Val) (kvs phiPlan : List (Core.LocalId × Val)) :
    replaceEnv (kv :: kvs) phiPlan =
      (match phiPlan.find? (fun p => p.1 == kv.1) with
       | some p => (kv.1, p.2)
       | none => kv) :: replaceEnv kvs phiPlan := by
  rfl

/-- S8 witness: `replaceEnv` takes the planned value for a shared local. -/
example : replaceEnv [(0, Val.scalar (.int 8) (.imm (.int 8 7)))]
      [(0, Val.scalar (.int 8) (.imm (.int 8 9)))] =
    [(0, Val.scalar (.int 8) (.imm (.int 8 9)))] := by
  rw [replaceEnv_cons]
  rfl

theorem fromExcept_run {α : Type} (e : Except LowerError α) (st : Build) :
    (fromExcept e).run st =
      (match e with
       | .ok a => .ok (a, st)
       | .error err => .error err) := by
  cases e <;> rfl

theorem expectScalar_eq (s : Core.Span) (v : Val) :
    expectScalar s v =
      (match v with
       | .scalar ty op => .ok (ty, op)
       | .slice _ _ => .error { span := s, kind := .typeMismatch .ptr .ptr }) := by
  cases v <;> rfl

theorem expectSlice_eq (s : Core.Span) (v : Val) :
    expectSlice s v =
      (match v with
       | .slice p l => .ok (p, l)
       | .scalar ty _ => .error { span := s, kind := .typeMismatch .ptr ty }) := by
  cases v <;> rfl

theorem scalarPair_run (s : Core.Span) (va vb : Val) (st : Build) :
    (scalarPair s va vb).run st =
      (match va, vb with
       | .scalar ta oa, .scalar tb ob =>
           if ta == tb then .ok ((ta, oa, ob), st)
           else .error { span := s, kind := .typeMismatch ta tb }
       | .scalar ta _, .slice _ _ => .error { span := s, kind := .typeMismatch ta .ptr }
       | .slice _ _, .scalar tb _ => .error { span := s, kind := .typeMismatch tb .ptr }
       | .slice _ _, .slice _ _ => .error { span := s, kind := .typeMismatch .ptr .ptr }) := by
  cases va with
  | scalar ta oa =>
      cases vb with
      | scalar tb ob =>
          simp only [scalarPair]
          split <;> rfl
      | slice p l => rfl
  | slice p l =>
      cases vb <;> rfl

theorem indexOperand_run (s : Core.Span) (v : Val) (st : Build) :
    (indexOperand s v).run st =
      (match v with
       | .scalar ty op =>
           if ty == (.int 64) then .ok (op, st)
           else .error { span := s, kind := .typeMismatch (.int 64) ty }
       | .slice _ _ => .error { span := s, kind := .typeMismatch (.int 64) .ptr }) := by
  cases v with
  | scalar ty op =>
      simp only [indexOperand]
      split <;> rfl
  | slice p l => rfl

theorem byteOperand_run (s : Core.Span) (v : Val) (st : Build) :
    (byteOperand s v).run st =
      (match v with
       | .scalar ty op =>
           if ty == (.int 8) then .ok (op, st)
           else .error { span := s, kind := .typeMismatch (.int 8) ty }
       | .slice _ _ => .error { span := s, kind := .typeMismatch (.int 8) .ptr }) := by
  cases v with
  | scalar ty op =>
      simp only [byteOperand]
      split <;> rfl
  | slice p l => rfl

/-- S10 witness: `expectSlice` rejects a scalar at `i8`. -/
example : expectSlice ⟨0, 0⟩ (Val.scalar (.int 8) (.imm (.int 8 7))) =
    .error { span := ⟨0, 0⟩, kind := .typeMismatch .ptr (.int 8) } := by
  rw [expectSlice_eq]

/-- S10 witness: running that rejection yields the located error. -/
example : (fromExcept (expectSlice ⟨0, 0⟩ (Val.scalar (.int 8) (.imm (.int 8 7))))).run
      witnessBuild =
    .error { span := ⟨0, 0⟩, kind := .typeMismatch .ptr (.int 8) } := by
  rw [fromExcept_run, expectSlice_eq]

/-- S10 witness: `scalarPair` accepts two `i8` scalars. -/
example : (scalarPair ⟨0, 0⟩ (Val.scalar (.int 8) (.imm (.int 8 1)))
      (Val.scalar (.int 8) (.imm (.int 8 2)))).run witnessBuild =
    .ok (((.int 8), (.imm (.int 8 1)), (.imm (.int 8 2))), witnessBuild) := by
  rw [scalarPair_run]
  rfl

theorem binary_run (s : Core.Span) (op : BinOp) (va vb : Val) (st : Build) :
    (binary s op va vb).run st =
      (match (scalarPair s va vb).run st with
       | .error e => .error e
       | .ok ((ty, oa, ob), st1) =>
           match (freshReg.run st1) with
           | .error e => .error e
           | .ok (r, st2) =>
               match (emit (.binop r op (widthOf ty) oa ob)).run st2 with
               | .error e => .error e
               | .ok ((), st3) => .ok (Val.scalar ty (.reg r), st3)) := by
  simp only [binary, bind_run]
  cases h1 : (scalarPair s va vb).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨⟨ty, oa, ob⟩, st1⟩ := p
      simp only [h1]
      cases h2 : (freshReg.run st1) with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨r, st2⟩ := q
          simp only [h2]
          cases h3 : (emit (.binop r op (widthOf ty) oa ob)).run st2 with
          | error e => simp only [h3]
          | ok u =>
              obtain ⟨⟨⟩, st3⟩ := u
              rfl

theorem zextValue_run_scalar (s : Core.Span) (wIn wOut : Nat) (ty : Ty)
    (op : Operand) (st : Build) :
    (zextValue s wIn wOut (.scalar ty op)).run st =
      (if ty == (.int wIn) then
         match (freshReg.run st) with
         | .error e => .error e
         | .ok (r, st1) =>
             match (emit (.zext r wIn wOut op)).run st1 with
             | .error e => .error e
             | .ok ((), st2) => .ok (Val.scalar (.int wOut) (.reg r), st2)
       else .error { span := s, kind := .typeMismatch (.int wIn) ty }) := by
  simp only [zextValue]
  cases h : (ty == (.int wIn)) with
  | false => rfl
  | true =>
      simp only [h, ite_true]
      simp only [bind_run]
      cases h1 : (freshReg.run st) with
      | error e => simp only [h1]
      | ok p =>
          obtain ⟨r, st1⟩ := p
          simp only [h1]
          cases h2 : (emit (.zext r wIn wOut op)).run st1 with
          | error e => simp only [h2]
          | ok q =>
              obtain ⟨⟨⟩, st2⟩ := q
              simp only [h2]
              rfl

theorem zextValue_run_slice (s : Core.Span) (wIn wOut : Nat) (p l : Operand)
    (st : Build) :
    (zextValue s wIn wOut (.slice p l)).run st =
      .error { span := s, kind := .typeMismatch (.int wIn) .ptr } := by
  simp only [zextValue] <;> rfl

theorem coerceValue_eq (s : Core.Span) (c : Core.Coercion) (v : Val) :
    coerceValue s c v =
      (match c with
       | .u8ToU32 => zextValue s 8 32 v
       | .u8ToU64 => zextValue s 8 64 v
       | .u8ToUsize => zextValue s 8 64 v
       | .u32ToU64 => zextValue s 32 64 v
       | .u32ToUsize => zextValue s 32 64 v
       | .u64ToUsize => pure v
       | .usizeToU64 => pure v
       | .sliceU8ToConst => pure v) := by
  cases c <;> rfl

/-- S11 witness: `binary` emits one `add` at fresh `%r0`. -/
example : (binary ⟨0, 0⟩ .add (Val.scalar (.int 8) (.imm (.int 8 1)))
      (Val.scalar (.int 8) (.imm (.int 8 2)))).run witnessBuild =
    .ok (Val.scalar (.int 8) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with
          instrs := [.binop "%r0" .add 8 (.imm (.int 8 1)) (.imm (.int 8 2))] }],
        regNext := 1 }) := by
  rw [binary_run]
  rfl

/-- S11 witness: a same-width coercion emits nothing. -/
example : coerceValue ⟨0, 0⟩ .u64ToUsize (Val.scalar (.int 64) (.imm (.int 64 5))) =
    pure (Val.scalar (.int 64) (.imm (.int 64 5))) := by
  rw [coerceValue_eq]

theorem phiOf_run_scalar (x : Core.LocalId) (ty : Ty) (op : Operand) (st : Build) :
    (phiOf x (.scalar ty op)).run st =
      .ok ([("%r" ++ toString st.regNext, ty, op)],
        { st with regNext := st.regNext + 1 }) := by
  simp only [phiOf, bind_run, freshReg_run] <;> rfl

theorem phiOf_run_slice (x : Core.LocalId) (p l : Operand) (st : Build) :
    (phiOf x (.slice p l)).run st =
      .ok ([("%r" ++ toString st.regNext, .ptr, p),
            ("%r" ++ toString (st.regNext + 1), .int 64, l)],
        { st with regNext := st.regNext + 2 }) := by
  simp only [phiOf, bind_run, freshReg_run] <;> rfl

/-- S12 witness: scalar phi components at fresh `%r0`. -/
example : (phiOf 0 (Val.scalar (.int 8) (.imm (.int 8 7)))).run witnessBuild =
    .ok ([("%r0", (.int 8), (.imm (.int 8 7)))],
      { witnessBuild with regNext := 1 }) := by
  rw [phiOf_run_scalar]
  rfl

/-- S12 witness: slice phi components at fresh `%r0`/`%r1`. -/
example : (phiOf 0 (Val.slice (.reg "%p0") (.imm (.int 64 4)))).run witnessBuild =
    .ok ([("%r0", .ptr, .reg "%p0"), ("%r1", .int 64, .imm (.int 64 4))],
      { witnessBuild with regNext := 2 }) := by
  rw [phiOf_run_slice]
  rfl

theorem addPhiIncoming_phi (dest label d : String) (ty : Ty)
    (inc : List (String × Operand)) (v : Operand) :
    addPhiIncoming dest label v (.phi d ty inc) =
      (if d == dest then .phi d ty (inc ++ [(label, v)]) else .phi d ty inc) := by
  rfl

theorem addPhiIncoming_nonphi (dest label : String) (v : Operand) (i : Instr)
    (h : i.isPhi = false) :
    addPhiIncoming dest label v i = i := by
  cases i <;> simp_all [Instr.isPhi, addPhiIncoming]

theorem fixPhi_run (headerIdx : Nat) (dest : String) (v : Operand) (st : Build)
    (curIdx : Nat) (curBlk hdrBlk : Block)
    (hcur : st.cur = some curIdx) (hblk : st.blocks[curIdx]? = some curBlk)
    (hhdr : st.blocks[headerIdx]? = some hdrBlk) :
    (fixPhi headerIdx dest v).run st =
      .ok ((), { st with
        blocks := updateAt headerIdx
          (fun b => { b with instrs := b.instrs.map (addPhiIncoming dest curBlk.name v) })
          st.blocks }) := by
  simp only [fixPhi, bind_run, get_run, set_run,
    curName_run_some st curIdx curBlk hcur hblk, hhdr]

/-- S13 witness: `fixPhi` rewrites the header phi to carry `bb0`'s incoming. -/
example :
    (fixPhi 0 "p" (.imm (.int 8 9))).run
        ({ witnessBuild with blocks :=
          [{ openBlock "bb0" with instrs := [.phi "p" (.int 8) []] }] } : Build) =
      .ok ((), { witnessBuild with blocks :=
        [{ openBlock "bb0" with instrs :=
          [.phi "p" (.int 8) [("bb0", .imm (.int 8 9))]] }] }) := by
  rw [fixPhi_run 0 "p" (.imm (.int 8 9))
    ({ witnessBuild with blocks :=
      [{ openBlock "bb0" with instrs := [.phi "p" (.int 8) []] }] } : Build)
    0
    ({ openBlock "bb0" with instrs := [.phi "p" (.int 8) []] } : Block)
    ({ openBlock "bb0" with instrs := [.phi "p" (.int 8) []] } : Block)
    rfl rfl rfl]
  rfl

theorem mergeVal_run_scalar (s : Core.Span) (x : Core.LocalId) (tyt tye : Ty)
    (o1 o2 : Operand) (te ee : String) (st : Build) (h : (tyt == tye) = true) :
    (mergeVal s x (.scalar tyt o1) (.scalar tye o2) te ee).run st =
      (match (freshReg.run st) with
       | .error e => .error e
       | .ok (r, st1) =>
           match (emit (.phi r tyt [(te, o1), (ee, o2)])).run st1 with
           | .error e => .error e
           | .ok ((), st2) => .ok (Val.scalar tyt (.reg r), st2)) := by
  simp only [mergeVal, h, ite_true, bind_run, freshReg_run]
  repeat (split <;> simp_all) <;> rfl

theorem mergeVal_run_scalar_mismatch (s : Core.Span) (x : Core.LocalId)
    (tyt tye : Ty) (o1 o2 : Operand) (te ee : String) (st : Build)
    (h : (tyt == tye) = false) :
    (mergeVal s x (.scalar tyt o1) (.scalar tye o2) te ee).run st =
      .error { span := s, kind := .typeMismatch tyt tye } := by
  simp only [mergeVal, h, ite_false]
  rfl

theorem mergeVal_run_slice (s : Core.Span) (x : Core.LocalId) (pt lt pe le : Operand)
    (te ee : String) (st : Build) :
    (mergeVal s x (.slice pt lt) (.slice pe le) te ee).run st =
      (match (freshReg.run st) with
       | .error e => .error e
       | .ok (rp, st1) =>
           match (emit (.phi rp .ptr [(te, pt), (ee, pe)])).run st1 with
           | .error e => .error e
           | .ok ((), st2) =>
               match (freshReg.run st2) with
               | .error e => .error e
               | .ok (rl, st3) =>
                   match (emit (.phi rl (.int 64) [(te, lt), (ee, le)])).run st3 with
                   | .error e => .error e
                   | .ok ((), st4) => .ok (Val.slice (.reg rp) (.reg rl), st4)) := by
  simp only [mergeVal, bind_run]
  cases h1 : (freshReg.run st) with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨rp, st1⟩ := p
      simp only [h1]
      cases h2 : (emit (.phi rp .ptr [(te, pt), (ee, pe)])).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨⟨⟩, st2⟩ := q
          simp only [h2]
          cases h3 : (freshReg.run st2) with
          | error e => simp only [h3]
          | ok r =>
              obtain ⟨rl, st3⟩ := r
              simp only [h3]
              cases h4 : (emit (.phi rl (.int 64) [(te, lt), (ee, le)])).run st3 with
              | error e => simp only [h4]
              | ok u =>
                  obtain ⟨⟨⟩, st4⟩ := u
                  rfl

theorem mergeVal_run_mismatch_scalar_slice (s : Core.Span) (x : Core.LocalId)
    (ty : Ty) (op : Operand) (p l : Operand) (te ee : String) (st : Build) :
    (mergeVal s x (.scalar ty op) (.slice p l) te ee).run st =
      .error { span := s, kind := .typeMismatch ty .ptr } := by
  simp only [mergeVal] <;> rfl

theorem mergeVal_run_mismatch_slice_scalar (s : Core.Span) (x : Core.LocalId)
    (p l : Operand) (ty : Ty) (op : Operand) (te ee : String) (st : Build) :
    (mergeVal s x (.slice p l) (.scalar ty op) te ee).run st =
      .error { span := s, kind := .typeMismatch ty .ptr } := by
  simp only [mergeVal] <;> rfl

/-- S14 witness: the scalar join emits one phi at fresh `%r0`. -/
example : (mergeVal ⟨0, 0⟩ 0 (Val.scalar (.int 8) (.imm (.int 8 1)))
      (Val.scalar (.int 8) (.imm (.int 8 2))) "then" "else").run witnessBuild =
    .ok (Val.scalar (.int 8) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with instrs :=
          [.phi "%r0" (.int 8) [("then", .imm (.int 8 1)), ("else", .imm (.int 8 2))]] }],
        regNext := 1 }) := by
  rw [mergeVal_run_scalar _ _ _ _ _ _ _ _ _
    (by decide : ((.int 8 : Ty) == .int 8) = true)]
  rfl

/-- S14 witness: a scalar/slice mismatch is located at the join. -/
example : (mergeVal ⟨0, 0⟩ 0 (Val.scalar (.int 8) (.imm (.int 8 1)))
      (Val.slice (.reg "%p0") (.imm (.int 64 4))) "then" "else").run witnessBuild =
    .error { span := ⟨0, 0⟩, kind := .typeMismatch (.int 8) .ptr } := by
  rw [mergeVal_run_mismatch_scalar_slice]

/-- S14 witness: the slice join emits a pointer and a length phi. -/
example : (mergeVal ⟨0, 0⟩ 0 (Val.slice (.reg "%p0") (.imm (.int 64 4)))
      (Val.slice (.reg "%p1") (.imm (.int 64 8))) "then" "else").run witnessBuild =
    .ok (Val.slice (.reg "%r0") (.reg "%r1"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with instrs :=
          [.phi "%r0" .ptr [("then", .reg "%p0"), ("else", .reg "%p1")],
           .phi "%r1" (.int 64) [("then", .imm (.int 64 4)),
             ("else", .imm (.int 64 8))]] }],
        regNext := 2 }) := by
  rw [mergeVal_run_slice]
  rfl

/-- S14 witness: a slice/scalar mismatch is located at the join. -/
example : (mergeVal ⟨0, 0⟩ 0 (Val.slice (.reg "%p0") (.imm (.int 64 4)))
      (Val.scalar (.int 8) (.imm (.int 8 1))) "then" "else").run witnessBuild =
    .error { span := ⟨0, 0⟩, kind := .typeMismatch (.int 8) .ptr } := by
  rw [mergeVal_run_mismatch_slice_scalar]

theorem mergeEnvStep_eq_inline (s : Core.Span)
    (envThen envElse : List (Core.LocalId × Val)) (te ee : String)
    (acc : List (Core.LocalId × Val)) (kv : Core.LocalId × Val) :
    mergeEnvStep s envThen envElse te ee acc kv =
      (do
        let x := kv.1
        match lookupEnv envThen x, lookupEnv envElse x with
        | some vt, some ve =>
            if vt == ve then pure (acc ++ [(x, vt)])
            else do
              let v ← mergeVal s x vt ve te ee
              pure (acc ++ [(x, v)])
        | _, _ => pure (acc ++ [kv])) := by
  rfl

theorem mergeEnv_eq (s : Core.Span) (env0 envThen envElse : List (Core.LocalId × Val))
    (te ee : String) :
    mergeEnv s env0 envThen envElse te ee =
      mergeEnvFrom s envThen envElse te ee [] env0 := by
  rfl

theorem mergeEnvFrom_run_nil (s : Core.Span) (envThen envElse : List (Core.LocalId × Val))
    (te ee : String) (acc : List (Core.LocalId × Val)) (st : Build) :
    (mergeEnvFrom s envThen envElse te ee acc []).run st = .ok (acc, st) := by
  simp only [mergeEnvFrom, List.foldlM] <;> rfl

theorem mergeEnvFrom_run_cons (s : Core.Span) (envThen envElse : List (Core.LocalId × Val))
    (te ee : String) (acc : List (Core.LocalId × Val))
    (kv : Core.LocalId × Val) (kvs : List (Core.LocalId × Val)) (st : Build) :
    (mergeEnvFrom s envThen envElse te ee acc (kv :: kvs)).run st =
      (match (mergeEnvStep s envThen envElse te ee acc kv).run st with
       | .error e => .error e
       | .ok (acc', st') => (mergeEnvFrom s envThen envElse te ee acc' kvs).run st') := by
  simp only [mergeEnvFrom, List.foldlM, bind_run]
  repeat (split <;> simp_all) <;> rfl

/-- S15 witness: the empty fold returns the accumulator. -/
example : (mergeEnvFrom ⟨0, 0⟩ [] [] "then" "else" [] []).run witnessBuild =
    .ok ([], witnessBuild) := by
  rw [mergeEnvFrom_run_nil]

/-- S15 witness: the fold keeps a value both arms agree on. -/
example : (mergeEnvFrom ⟨0, 0⟩
      [(0, Val.scalar (.int 8) (.imm (.int 8 7)))]
      [(0, Val.scalar (.int 8) (.imm (.int 8 7)))]
      "then" "else" [] [(0, Val.scalar (.int 8) (.imm (.int 8 7)))]).run
      witnessBuild =
    .ok ([(0, Val.scalar (.int 8) (.imm (.int 8 7)))], witnessBuild) := by
  rw [mergeEnvFrom_run_cons]
  rfl

theorem lowerExpr_boolLit_run (s : Core.Span) (b : Bool) (st : Build) :
    (lowerExpr (.boolLit s b)).run st =
      .ok (Val.scalar (.int 1) (immInt 1 (if b then 1 else 0)), st) := by
  simp only [lowerExpr] <;> rfl

/-- S16 witness: `true` lowers to the `i1` immediate. -/
example : (lowerExpr (.boolLit ⟨0, 0⟩ true)).run witnessBuild =
    .ok (Val.scalar (.int 1) (immInt 1 1), witnessBuild) := by
  rw [lowerExpr_boolLit_run]
  rfl

theorem lowerExpr_u8Lit_run (s : Core.Span) (v : UInt8) (st : Build) :
    (lowerExpr (.u8Lit s v)).run st =
      .ok (Val.scalar (.int 8) (immInt 8 v.toNat), st) := by
  simp only [lowerExpr] <;> rfl

/-- S17 witness: the `i8` literal immediate. -/
example : (lowerExpr (.u8Lit ⟨0, 0⟩ 7)).run witnessBuild =
    .ok (Val.scalar (.int 8) (immInt 8 7), witnessBuild) := by
  rw [lowerExpr_u8Lit_run]
  rfl

theorem lowerExpr_u32Lit_run (s : Core.Span) (v : UInt32) (st : Build) :
    (lowerExpr (.u32Lit s v)).run st =
      .ok (Val.scalar (.int 32) (immInt 32 v.toNat), st) := by
  simp only [lowerExpr] <;> rfl

/-- S18 witness: the `i32` literal immediate. -/
example : (lowerExpr (.u32Lit ⟨0, 0⟩ 7)).run witnessBuild =
    .ok (Val.scalar (.int 32) (immInt 32 7), witnessBuild) := by
  rw [lowerExpr_u32Lit_run]
  rfl

theorem lowerExpr_u64Lit_run (s : Core.Span) (v : UInt64) (st : Build) :
    (lowerExpr (.u64Lit s v)).run st =
      .ok (Val.scalar (.int 64) (immInt 64 v.toNat), st) := by
  simp only [lowerExpr] <;> rfl

/-- S19 witness: the `i64` literal immediate. -/
example : (lowerExpr (.u64Lit ⟨0, 0⟩ 7)).run witnessBuild =
    .ok (Val.scalar (.int 64) (immInt 64 7), witnessBuild) := by
  rw [lowerExpr_u64Lit_run]
  rfl

theorem lowerExpr_usizeLit_run (s : Core.Span) (v : UInt64) (st : Build) :
    (lowerExpr (.usizeLit s v)).run st =
      .ok (Val.scalar (.int 64) (immInt 64 v.toNat), st) := by
  simp only [lowerExpr] <;> rfl

/-- S20 witness: `usize` is lowered at width 64. -/
example : (lowerExpr (.usizeLit ⟨0, 0⟩ 7)).run witnessBuild =
    .ok (Val.scalar (.int 64) (immInt 64 7), witnessBuild) := by
  rw [lowerExpr_usizeLit_run]
  rfl

theorem lowerExpr_local_run (s : Core.Span) (x : Core.LocalId) (ty : Core.Ty) (st : Build) :
    (lowerExpr (.local s x ty)).run st =
      (match st.env.find? (fun kv => kv.1 == x) with
       | some kv => .ok (kv.2, st)
       | none => .error { span := s, kind := .unboundLocal x }) := by
  simp only [lowerExpr, lookupLocal_run]

/-- S21 witness: a bound local reads its scalar value. -/
example : (lowerExpr (.local ⟨0, 0⟩ 0 .u8)).run witnessScalarBuild =
    .ok (Val.scalar (.int 8) (.imm (.int 8 7)), witnessScalarBuild) := by
  rw [lowerExpr_local_run]
  rfl

/-- S21 witness: an unbound local is the located error. -/
example : (lowerExpr (.local ⟨0, 0⟩ 0 .u8)).run witnessBuild =
    .error { span := ⟨0, 0⟩, kind := .unboundLocal 0 } := by
  rw [lowerExpr_local_run]
  rfl

theorem lowerExpr_cmp_run (s : Core.Span) (op : Core.CmpOp) (a b : Core.Expr) (st : Build) :
    (lowerExpr (.cmp s op a b)).run st =
      (match (lowerExpr a).run st with
       | .error e => .error e
       | .ok (va, st1) =>
           match (lowerExpr b).run st1 with
           | .error e => .error e
           | .ok (vb, st2) =>
               match (scalarPair s va vb).run st2 with
               | .error e => .error e
               | .ok ((ty, oa, ob), st3) =>
                   match (freshReg.run st3) with
                   | .error e => .error e
                   | .ok (r, st4) =>
                       match (emit (.icmp r (ipredOf op) (widthOf ty) oa ob)).run st4 with
                       | .error e => .error e
                       | .ok ((), st5) => .ok (Val.scalar (.int 1) (.reg r), st5)) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr a).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨va, st1⟩ := p
      simp only [h1]
      cases h2 : (lowerExpr b).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨vb, st2⟩ := q
          simp only [h2]
          cases h3 : (scalarPair s va vb).run st2 with
          | error e => simp only [h3]
          | ok r =>
              obtain ⟨⟨ty, oa, ob⟩, st3⟩ := r
              simp only [h3]
              cases h4 : (freshReg.run st3) with
              | error e => simp only [h4]
              | ok u =>
                  obtain ⟨r, st4⟩ := u
                  simp only [h4]
                  cases h5 : (emit (.icmp r (ipredOf op) (widthOf ty) oa ob)).run st4 with
                  | error e => simp only [h5]
                  | ok w =>
                      obtain ⟨⟨⟩, st5⟩ := w
                      rfl

/-- S22 witness: `.lt` lowers to one `icmp ult i8`. -/
example : (lowerExpr (.cmp ⟨0, 0⟩ .lt (.u8Lit ⟨0, 0⟩ 1) (.u8Lit ⟨0, 0⟩ 2))).run
      witnessBuild =
    .ok (Val.scalar (.int 1) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with instrs :=
          [.icmp "%r0" .ult 8 (.imm (.int 8 1)) (.imm (.int 8 2))] }],
        regNext := 1 }) := by
  rw [lowerExpr_cmp_run]
  rfl

theorem lowerExpr_addWrap_run (s : Core.Span) (a b : Core.Expr) (st : Build) :
    (lowerExpr (.addWrap s a b)).run st =
      (match (lowerExpr a).run st with
       | .error e => .error e
       | .ok (va, st1) =>
           match (lowerExpr b).run st1 with
           | .error e => .error e
           | .ok (vb, st2) => (binary s .add va vb).run st2) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr a).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨va, st1⟩ := p
      simp only [h1]
      cases h2 : (lowerExpr b).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨vb, st2⟩ := q
          simp only [h2]

/-- S23 witness: `.addWrap` emits one `add i8`. -/
example : (lowerExpr (.addWrap ⟨0, 0⟩ (.u8Lit ⟨0, 0⟩ 1) (.u8Lit ⟨0, 0⟩ 2))).run
      witnessBuild =
    .ok (Val.scalar (.int 8) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with
          instrs := [.binop "%r0" .add 8 (.imm (.int 8 1)) (.imm (.int 8 2))] }],
        regNext := 1 }) := by
  rw [lowerExpr_addWrap_run]
  rfl

theorem lowerExpr_add_run (s : Core.Span) (a b : Core.Expr) (st : Build) :
    (lowerExpr (.add s a b)).run st =
      (match (lowerExpr a).run st with
       | .error e => .error e
       | .ok (va, st1) =>
           match (lowerExpr b).run st1 with
           | .error e => .error e
           | .ok (vb, st2) => (binary s .add va vb).run st2) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr a).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨va, st1⟩ := p
      simp only [h1]
      cases h2 : (lowerExpr b).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨vb, st2⟩ := q
          simp only [h2]

/-- S24 witness: `.add` emits one `add i8`. -/
example : (lowerExpr (.add ⟨0, 0⟩ (.u8Lit ⟨0, 0⟩ 1) (.u8Lit ⟨0, 0⟩ 2))).run
      witnessBuild =
    .ok (Val.scalar (.int 8) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with
          instrs := [.binop "%r0" .add 8 (.imm (.int 8 1)) (.imm (.int 8 2))] }],
        regNext := 1 }) := by
  rw [lowerExpr_add_run]
  rfl

theorem lowerExpr_sub_run (s : Core.Span) (a b : Core.Expr) (st : Build) :
    (lowerExpr (.sub s a b)).run st =
      (match (lowerExpr a).run st with
       | .error e => .error e
       | .ok (va, st1) =>
           match (lowerExpr b).run st1 with
           | .error e => .error e
           | .ok (vb, st2) => (binary s .sub va vb).run st2) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr a).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨va, st1⟩ := p
      simp only [h1]
      cases h2 : (lowerExpr b).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨vb, st2⟩ := q
          simp only [h2]

/-- S25 witness: `.sub` emits one `sub i8`. -/
example : (lowerExpr (.sub ⟨0, 0⟩ (.u8Lit ⟨0, 0⟩ 1) (.u8Lit ⟨0, 0⟩ 2))).run
      witnessBuild =
    .ok (Val.scalar (.int 8) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with
          instrs := [.binop "%r0" .sub 8 (.imm (.int 8 1)) (.imm (.int 8 2))] }],
        regNext := 1 }) := by
  rw [lowerExpr_sub_run]
  rfl

theorem lowerExpr_loadByte_run (s : Core.Span) (sl i : Core.Expr) (st : Build) :
    (lowerExpr (.loadByte s sl i)).run st =
      (match (lowerExpr sl).run st with
       | .error e => .error e
       | .ok (vs, st1) =>
           match (fromExcept (expectSlice s vs)).run st1 with
           | .error e => .error e
           | .ok ((p, _), st2) =>
               match (lowerExpr i).run st2 with
               | .error e => .error e
               | .ok (vi, st3) =>
                   match (indexOperand s vi).run st3 with
                   | .error e => .error e
                   | .ok (oi, st4) =>
                       match (freshReg.run st4) with
                       | .error e => .error e
                       | .ok (rp, st5) =>
                           match (emit (.gep rp (.int 8) p oi)).run st5 with
                           | .error e => .error e
                           | .ok ((), st6) =>
                               match (freshReg.run st6) with
                               | .error e => .error e
                               | .ok (r, st7) =>
                                   match (emit (.load r (.int 8) (.reg rp))).run st7 with
                                   | .error e => .error e
                                   | .ok ((), st8) =>
                                       .ok (Val.scalar (.int 8) (.reg r), st8)) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr sl).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨vs, st1⟩ := p
      simp only [h1]
      cases h2 : (fromExcept (expectSlice s vs)).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨⟨p, _⟩, st2⟩ := q
          simp only [h2]
          cases h3 : (lowerExpr i).run st2 with
          | error e => simp only [h3]
          | ok r =>
              obtain ⟨vi, st3⟩ := r
              simp only [h3]
              cases h4 : (indexOperand s vi).run st3 with
              | error e => simp only [h4]
              | ok u =>
                  obtain ⟨oi, st4⟩ := u
                  simp only [h4]
                  cases h5 : (freshReg.run st4) with
                  | error e => simp only [h5]
                  | ok w =>
                      obtain ⟨rp, st5⟩ := w
                      simp only [h5]
                      cases h6 : (emit (.gep rp (.int 8) p oi)).run st5 with
                      | error e => simp only [h6]
                      | ok x =>
                          obtain ⟨⟨⟩, st6⟩ := x
                          simp only [h6]
                          cases h7 : (freshReg.run st6) with
                          | error e => simp only [h7]
                          | ok y =>
                              obtain ⟨r, st7⟩ := y
                              simp only [h7]
                              cases h8 : (emit (.load r (.int 8) (.reg rp))).run st7 with
                              | error e => simp only [h8]
                              | ok z =>
                                  obtain ⟨⟨⟩, st8⟩ := z
                                  rfl

/-- S26 witness: `loadByte` emits a `gep` and a `load` at `%r0`/`%r1`. -/
example : (lowerExpr (.loadByte ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceU8)
      (.usizeLit ⟨0, 0⟩ 0))).run witnessSliceBuild =
    .ok (Val.scalar (.int 8) (.reg "%r1"),
      { witnessSliceBuild with
        blocks := [{ openBlock "bb0" with instrs :=
          [.gep "%r0" (.int 8) (.reg "%p0") (.imm (.int 64 0)),
           .load "%r1" (.int 8) (.reg "%r0")] }],
        regNext := 2 }) := by
  rw [lowerExpr_loadByte_run]
  rfl

theorem lowerExpr_len_run (s : Core.Span) (sl : Core.Expr) (st : Build) :
    (lowerExpr (.len s sl)).run st =
      (match (lowerExpr sl).run st with
       | .error e => .error e
       | .ok (vs, st1) =>
           match (fromExcept (expectSlice s vs)).run st1 with
           | .error e => .error e
           | .ok ((_, l), st2) => .ok (Val.scalar (.int 64) l, st2)) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr sl).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨vs, st1⟩ := p
      simp only [h1]
      cases h2 : (fromExcept (expectSlice s vs)).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨⟨_, l⟩, st2⟩ := q
          rfl

/-- S27 witness: `len` reads the slice's length with no emission. -/
example : (lowerExpr (.len ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceU8))).run witnessSliceBuild =
    .ok (Val.scalar (.int 64) (.imm (.int 64 4)), witnessSliceBuild) := by
  rw [lowerExpr_len_run]
  rfl

theorem lowerExpr_coerce_run (s : Core.Span) (c : Core.Coercion) (e : Core.Expr)
    (st : Build) :
    (lowerExpr (.coerce s c e)).run st =
      (match (lowerExpr e).run st with
       | .error err => .error err
       | .ok (v, st1) => (coerceValue s c v).run st1) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr e).run st with
  | error err => simp only [h1]
  | ok p =>
      obtain ⟨v, st1⟩ := p
      simp only [h1]

/-- S28 witness: `.u8ToU32` emits one `zext i8 to i32`. -/
example : (lowerExpr (.coerce ⟨0, 0⟩ .u8ToU32 (.u8Lit ⟨0, 0⟩ 7))).run witnessBuild =
    .ok (Val.scalar (.int 32) (.reg "%r0"),
      { witnessBuild with
        blocks := [{ openBlock "bb0" with
          instrs := [.zext "%r0" 8 32 (.imm (.int 8 7))] }],
        regNext := 1 }) := by
  rw [lowerExpr_coerce_run]
  rfl

theorem lowerExpr_subslice_run (s : Core.Span) (sl lo hi : Core.Expr) (st : Build) :
    (lowerExpr (.subslice s sl lo hi)).run st =
      (match (lowerExpr sl).run st with
       | .error e => .error e
       | .ok (vs, st1) =>
           match (fromExcept (expectSlice s vs)).run st1 with
           | .error e => .error e
           | .ok ((p, _), st2) =>
               match (lowerExpr lo).run st2 with
               | .error e => .error e
               | .ok (vlo, st3) =>
                   match (indexOperand s vlo).run st3 with
                   | .error e => .error e
                   | .ok (olo, st4) =>
                       match (lowerExpr hi).run st4 with
                       | .error e => .error e
                       | .ok (vhi, st5) =>
                           match (indexOperand s vhi).run st5 with
                           | .error e => .error e
                           | .ok (ohi, st6) =>
                               match (freshReg.run st6) with
                               | .error e => .error e
                               | .ok (rp, st7) =>
                                   match (emit (.gep rp (.int 8) p olo)).run st7 with
                                   | .error e => .error e
                                   | .ok ((), st8) =>
                                       match (freshReg.run st8) with
                                       | .error e => .error e
                                       | .ok (rl, st9) =>
                                           match (emit (.binop rl .sub 64 ohi olo)).run st9 with
                                           | .error e => .error e
                                           | .ok ((), st10) =>
                                               .ok (Val.slice (.reg rp) (.reg rl), st10)) := by
  simp only [lowerExpr, bind_run]
  cases h1 : (lowerExpr sl).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨vs, st1⟩ := p
      simp only [h1]
      cases h2 : (fromExcept (expectSlice s vs)).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨⟨p, _⟩, st2⟩ := q
          simp only [h2]
          cases h3 : (lowerExpr lo).run st2 with
          | error e => simp only [h3]
          | ok r =>
              obtain ⟨vlo, st3⟩ := r
              simp only [h3]
              cases h4 : (indexOperand s vlo).run st3 with
              | error e => simp only [h4]
              | ok u =>
                  obtain ⟨olo, st4⟩ := u
                  simp only [h4]
                  cases h5 : (lowerExpr hi).run st4 with
                  | error e => simp only [h5]
                  | ok w =>
                      obtain ⟨vhi, st5⟩ := w
                      simp only [h5]
                      cases h6 : (indexOperand s vhi).run st5 with
                      | error e => simp only [h6]
                      | ok x =>
                          obtain ⟨ohi, st6⟩ := x
                          simp only [h6]
                          cases h7 : (freshReg.run st6) with
                          | error e => simp only [h7]
                          | ok y =>
                              obtain ⟨rp, st7⟩ := y
                              simp only [h7]
                              cases h8 : (emit (.gep rp (.int 8) p olo)).run st7 with
                              | error e => simp only [h8]
                              | ok z =>
                                  obtain ⟨⟨⟩, st8⟩ := z
                                  simp only [h8]
                                  cases h9 : (freshReg.run st8) with
                                  | error e => simp only [h9]
                                  | ok a9 =>
                                      obtain ⟨rl, st9⟩ := a9
                                      simp only [h9]
                                      cases h10 : (emit (.binop rl .sub 64 ohi olo)).run st9 with
                                      | error e => simp only [h10]
                                      | ok b10 =>
                                          obtain ⟨⟨⟩, st10⟩ := b10
                                          rfl

/-- S29 witness: `subslice` emits a `gep` and a length `sub`. -/
example : (lowerExpr (.subslice ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceU8)
      (.usizeLit ⟨0, 0⟩ 0) (.usizeLit ⟨0, 0⟩ 4))).run witnessSliceBuild =
    .ok (Val.slice (.reg "%r0") (.reg "%r1"),
      { witnessSliceBuild with
        blocks := [{ openBlock "bb0" with instrs :=
          [.gep "%r0" (.int 8) (.reg "%p0") (.imm (.int 64 0)),
           .binop "%r1" .sub 64 (.imm (.int 64 4)) (.imm (.int 64 0))] }],
        regNext := 2 }) := by
  rw [lowerExpr_subslice_run]
  rfl

theorem lowerStmt_skip_run (s : Core.Span) (st : Build) :
    (lowerStmt (.skip s)).run st = .ok ((), st) := by
  simp only [lowerStmt] <;> rfl

/-- S30 witness: `skip` leaves the builder alone. -/
example : (lowerStmt (.skip ⟨0, 0⟩)).run witnessBuild = .ok ((), witnessBuild) := by
  rw [lowerStmt_skip_run]

theorem lowerStmt_seq_run (s : Core.Span) (a b : Core.Stmt) (st : Build) :
    (lowerStmt (.seq s a b)).run st =
      (match (lowerStmt a).run st with
       | .error e => .error e
       | .ok ((), st1) => (lowerStmt b).run st1) := by
  simp only [lowerStmt, bind_run]
  cases h1 : (lowerStmt a).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rfl

/-- S31 witness: `seq skip skip` leaves the builder alone. -/
example : (lowerStmt (.seq ⟨0, 0⟩ (.skip ⟨0, 0⟩) (.skip ⟨0, 0⟩))).run witnessBuild =
    .ok ((), witnessBuild) := by
  rw [lowerStmt_seq_run]
  simp only [lowerStmt_skip_run]

theorem lowerStmt_decl_run (s : Core.Span) (m : Core.Mutability) (x : Core.LocalId)
    (ty : Core.Ty) (init : Core.Expr) (body : Core.Stmt) (st : Build) :
    (lowerStmt (.decl s m x ty init body)).run st =
      (match (lowerExpr init).run st with
       | .error e => .error e
       | .ok (v, st1) =>
           match (lowerStmt body).run { st1 with env := (x, v) :: st1.env } with
           | .error e => .error e
           | .ok ((), st2) => .ok ((), { st2 with env := st2.env.tail })) := by
  simp only [lowerStmt, bind_run, modify_run]
  cases h1 : (lowerExpr init).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨v, st1⟩ := p
      simp only [h1]
      cases h2 : (lowerStmt body).run { st1 with env := (x, v) :: st1.env } with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨⟨⟩, st2⟩ := q
          rfl

/-- S32 witness: a `u8` declaration scopes and pops its local. -/
example : (lowerStmt (.decl ⟨0, 0⟩ .const 0 .u8 (.u8Lit ⟨0, 0⟩ 7)
      (.skip ⟨0, 0⟩))).run witnessBuild =
    .ok ((), witnessBuild) := by
  rw [lowerStmt_decl_run]
  simp only [lowerExpr_u8Lit_run, lowerStmt_skip_run, List.tail_cons]

theorem lowerStmt_assign_run (s : Core.Span) (x : Core.LocalId) (rhs : Core.Expr)
    (st : Build) :
    (lowerStmt (.assign s x rhs)).run st =
      (match (lowerExpr rhs).run st with
       | .error e => .error e
       | .ok (v, st1) =>
           match (lookupLocal s x).run st1 with
           | .error e => .error e
           | .ok (_, st2) => (bindLocal x v).run st2) := by
  simp only [lowerStmt, bind_run]
  cases h1 : (lowerExpr rhs).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨v, st1⟩ := p
      simp only [h1]
      cases h2 : (lookupLocal s x).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨_, st2⟩ := q
          rfl

/-- S33 witness: assigning a bound local rewrites its value. -/
example : (lowerStmt (.assign ⟨0, 0⟩ 0 (.u8Lit ⟨0, 0⟩ 7))).run witnessScalarBuild =
    .ok ((), witnessScalarBuild) := by
  rw [lowerStmt_assign_run]
  rfl

/-- S33 witness: assigning an unbound local is the located error. -/
example : (lowerStmt (.assign ⟨0, 0⟩ 0 (.u8Lit ⟨0, 0⟩ 7))).run witnessBuild =
    .error { span := ⟨0, 0⟩, kind := .unboundLocal 0 } := by
  rw [lowerStmt_assign_run]
  rfl

theorem lowerStmt_store_run (s : Core.Span) (sl i v : Core.Expr) (st : Build) :
    (lowerStmt (.store s sl i v)).run st =
      (match (lowerExpr sl).run st with
       | .error e => .error e
       | .ok (vs, st1) =>
           match (fromExcept (expectSlice s vs)).run st1 with
           | .error e => .error e
           | .ok ((p, _), st2) =>
               match (lowerExpr i).run st2 with
               | .error e => .error e
               | .ok (vi, st3) =>
                   match (indexOperand s vi).run st3 with
                   | .error e => .error e
                   | .ok (oi, st4) =>
                       match (lowerExpr v).run st4 with
                       | .error e => .error e
                       | .ok (vv, st5) =>
                           match (byteOperand s vv).run st5 with
                           | .error e => .error e
                           | .ok (ov, st6) =>
                               match (freshReg.run st6) with
                               | .error e => .error e
                               | .ok (rp, st7) =>
                                   match (emit (.gep rp (.int 8) p oi)).run st7 with
                                   | .error e => .error e
                                   | .ok ((), st8) =>
                                       (emit (.store (.int 8) ov (.reg rp))).run st8) := by
  simp only [lowerStmt, bind_run]
  cases h1 : (lowerExpr sl).run st with
  | error e => simp only [h1]
  | ok p =>
      obtain ⟨vs, st1⟩ := p
      simp only [h1]
      cases h2 : (fromExcept (expectSlice s vs)).run st1 with
      | error e => simp only [h2]
      | ok q =>
          obtain ⟨⟨p, _⟩, st2⟩ := q
          simp only [h2]
          cases h3 : (lowerExpr i).run st2 with
          | error e => simp only [h3]
          | ok r =>
              obtain ⟨vi, st3⟩ := r
              simp only [h3]
              cases h4 : (indexOperand s vi).run st3 with
              | error e => simp only [h4]
              | ok u =>
                  obtain ⟨oi, st4⟩ := u
                  simp only [h4]
                  cases h5 : (lowerExpr v).run st4 with
                  | error e => simp only [h5]
                  | ok w =>
                      obtain ⟨vv, st5⟩ := w
                      simp only [h5]
                      cases h6 : (byteOperand s vv).run st5 with
                      | error e => simp only [h6]
                      | ok x =>
                          obtain ⟨ov, st6⟩ := x
                          simp only [h6]
                          cases h7 : (freshReg.run st6) with
                          | error e => simp only [h7]
                          | ok y =>
                              obtain ⟨rp, st7⟩ := y
                              simp only [h7]
                              cases h8 : (emit (.gep rp (.int 8) p oi)).run st7 with
                              | error e => simp only [h8]
                              | ok z =>
                                  obtain ⟨⟨⟩, st8⟩ := z
                                  rfl

/-- S34 witness: a byte store emits a `gep` and a `store`. -/
example : (lowerStmt (.store ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceU8)
      (.usizeLit ⟨0, 0⟩ 0) (.u8Lit ⟨0, 0⟩ 7))).run witnessSliceBuild =
    .ok ((), { witnessSliceBuild with
      blocks := [{ openBlock "bb0" with instrs :=
        [.gep "%r0" (.int 8) (.reg "%p0") (.imm (.int 64 0)),
         .store (.int 8) (.imm (.int 8 7)) (.reg "%r0")] }],
      regNext := 1 }) := by
  rw [lowerStmt_store_run]
  rfl

theorem lowerStmt_block_run (s : Core.Span) (body : Core.Stmt) (st : Build) :
    (lowerStmt (.block s body)).run st = (lowerStmt body).run st := by
  simp only [lowerStmt] <;> rfl

/-- S35 witness: a lexical block is exactly its body's run. -/
example : (lowerStmt (.block ⟨0, 0⟩ (.skip ⟨0, 0⟩))).run witnessBuild =
    .ok ((), witnessBuild) := by
  rw [lowerStmt_block_run, lowerStmt_skip_run]

theorem lowerStmt_ret_run (s : Core.Span) (e : Core.Expr) (st : Build) :
    (lowerStmt (.ret s e)).run st =
      (match (lowerExpr e).run st with
       | .error err => .error err
       | .ok (v, st1) =>
           match (fromExcept (expectScalar s v)).run st1 with
           | .error err => .error err
           | .ok ((ty, op), st2) => (terminate (.ret ty (some op))).run st2) := by
  simp only [lowerStmt, bind_run]
  cases h1 : (lowerExpr e).run st with
  | error err => rfl
  | ok p =>
      obtain ⟨v, st1⟩ := p
      simp only [h1]
      cases h2 : (fromExcept (expectScalar s v)).run st1 with
      | error err => rfl
      | ok q =>
          obtain ⟨⟨ty, op⟩, st2⟩ := q
          rfl

/-- S36 witness: `ret` installs the scalar return and closes the block. -/
example : (lowerStmt (.ret ⟨0, 0⟩ (.u8Lit ⟨0, 0⟩ 7))).run witnessBuild =
    .ok ((), { witnessBuild with
      blocks := [{ openBlock "bb0" with
        term := .ret (.int 8) (some (.imm (.int 8 7))) }],
      cur := none }) := by
  rw [lowerStmt_ret_run]
  rfl

-- Step.lean trailer
#print axioms witnessBuild
#print axioms witnessClosed
#print axioms witnessScalarBuild
#print axioms witnessSliceBuild
#print axioms mergeEnvStep
#print axioms mergeEnvStep_eq_inline
#print axioms mergeEnvFrom
#print axioms updateAt_appendBlock
#print axioms freshReg_run
#print axioms freshBb_run
#print axioms ensureBlock_run_none
#print axioms ensureBlock_run_some
#print axioms pushNamed_run
#print axioms emit_run_some
#print axioms emit_run_none
#print axioms terminate_run_some
#print axioms terminate_run_none
#print axioms curName_run_some
#print axioms curName_run_some_none
#print axioms curName_run_none
#print axioms lookupLocal_run
#print axioms bindLocal_run
#print axioms lookupEnv_eq
#print axioms replaceEnv_nil
#print axioms replaceEnv_cons
#print axioms pure_run
#print axioms throw_run
#print axioms get_run
#print axioms set_run
#print axioms modify_run
#print axioms bind_run
#print axioms fromExcept_run
#print axioms expectScalar_eq
#print axioms expectSlice_eq
#print axioms scalarPair_run
#print axioms indexOperand_run
#print axioms byteOperand_run
#print axioms binary_run
#print axioms zextValue_run_scalar
#print axioms zextValue_run_slice
#print axioms coerceValue_eq
#print axioms phiOf_run_scalar
#print axioms phiOf_run_slice
#print axioms addPhiIncoming_phi
#print axioms addPhiIncoming_nonphi
#print axioms fixPhi_run
#print axioms mergeVal_run_scalar
#print axioms mergeVal_run_scalar_mismatch
#print axioms mergeVal_run_slice
#print axioms mergeVal_run_mismatch_scalar_slice
#print axioms mergeVal_run_mismatch_slice_scalar
#print axioms mergeEnv_eq
#print axioms mergeEnvFrom_run_nil
#print axioms mergeEnvFrom_run_cons
#print axioms lowerExpr_boolLit_run
#print axioms lowerExpr_u8Lit_run
#print axioms lowerExpr_u32Lit_run
#print axioms lowerExpr_u64Lit_run
#print axioms lowerExpr_usizeLit_run
#print axioms lowerExpr_local_run
#print axioms lowerExpr_cmp_run
#print axioms lowerExpr_addWrap_run
#print axioms lowerExpr_add_run
#print axioms lowerExpr_sub_run
#print axioms lowerExpr_loadByte_run
#print axioms lowerExpr_len_run
#print axioms lowerExpr_coerce_run
#print axioms lowerExpr_subslice_run
#print axioms lowerStmt_skip_run
#print axioms lowerStmt_seq_run
#print axioms lowerStmt_decl_run
#print axioms lowerStmt_assign_run
#print axioms lowerStmt_store_run
#print axioms lowerStmt_block_run
#print axioms lowerStmt_ret_run
