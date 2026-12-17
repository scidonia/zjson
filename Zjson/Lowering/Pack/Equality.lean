import Zjson.Theory.Source.PackNonzero
import Zjson.Lowering.Rel.State
import Zjson.Lowering.Pack.Eval

namespace Zjson.Lowering.Pack

open Zjson.Core (AllocId)
open Zjson.Semantics.Model
open Zjson.Lowering.Rel
open Zjson.Lowering.Emit
open Zjson.Theory.Source
open LeanLLVM

/-- The emitted body `lower packNonzeroCore` returns: the entry block, the loop
header with its two phis, the byte body with its store and skip arms, and the
return of the write cursor. -/
def emittedPack : Function where
  name := "packNonzero"
  retTy := .int 64
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks :=
    [{ name := "bb0", instrs := [], term := .br "bb1" },
     { name := "bb1"
       instrs :=
         [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")],
          .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")],
          .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")]
       term := .condbr (.reg "%r2") "bb2" "bb3" },
     { name := "bb2"
       instrs :=
         [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
          .load "%r4" (.int 8) (.reg "%r3"),
          .icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))]
       term := .condbr (.reg "%r5") "bb4" "bb5" },
     { name := "bb4"
       instrs :=
         [.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0"),
          .store (.int 8) (.reg "%r4") (.reg "%r6"),
          .binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))]
       term := .br "bb6" },
     { name := "bb5", instrs := [], term := .br "bb6" },
     { name := "bb6"
       instrs :=
         [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
          .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))]
       term := .br "bb1" },
     { name := "bb3", instrs := [], term := .ret (.int 64) (some (.reg "%r0")) }]

/-! ## Private scaffolding

The concrete lowering states the body's chain passes through, and the concrete
facts the primitive runs leave behind.  Each `rfl` below is a leaf computation
on a literal parameter list, environment, or block list; no state equality is
established by unfolding the statement lowering. -/

private def packParams : List (String × Ty) :=
  [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]

private def packEnv : List (Core.LocalId × Val) :=
  [(0, .slice (.reg "%p0") (.reg "%p0_len")),
   (1, .slice (.reg "%p1") (.reg "%p1_len"))]

private def packInit : Build :=
  { blocks := [openBlock "bb0"], cur := some 0, regNext := 0, bbNext := 1, env := packEnv }

private def packInit2 : Build :=
  { packInit with env := (2, .scalar (.int 64) (.imm (.int 64 0))) :: packInit.env }

private def packInit3 : Build :=
  { packInit2 with env := (3, .scalar (.int 64) (.imm (.int 64 0))) :: packInit2.env }

/-- `packInit3`'s environment, named so the phi-plan leaves can be stated on it. -/
private def packEnv0 : List (Core.LocalId × Val) :=
  [(3, .scalar (.int 64) (.imm (.int 64 0))),
   (2, .scalar (.int 64) (.imm (.int 64 0))),
   (0, .slice (.reg "%p0") (.reg "%p0_len")),
   (1, .slice (.reg "%p1") (.reg "%p1_len"))]

private theorem packEnv0_eq :
    ([(3, .scalar (.int 64) (immInt 64 (UInt64.toNat 0))),
      (2, .scalar (.int 64) (immInt 64 (UInt64.toNat 0))),
      (0, .slice (.reg "%p0") (.reg "%p0_len")),
      (1, .slice (.reg "%p1") (.reg "%p1_len"))] : List (Core.LocalId × Val)) =
      packEnv0 := rfl

/-- The two locals the loop body assigns, in environment order, and their phi
plan. -/
private def packPhiPlan : List (Core.LocalId × Val) :=
  [(3, .scalar (.int 64) (.reg "%r0")), (2, .scalar (.int 64) (.reg "%r1"))]

private def packHeaderEnv : List (Core.LocalId × Val) :=
  [(3, .scalar (.int 64) (.reg "%r0")), (2, .scalar (.int 64) (.reg "%r1")),
   (0, .slice (.reg "%p0") (.reg "%p0_len")),
   (1, .slice (.reg "%p1") (.reg "%p1_len"))]

private def packFinal : Build :=
  { blocks :=
      [{ name := "bb0", instrs := [], term := .br "bb1" },
       { name := "bb1"
         instrs :=
           [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")],
            .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")],
            .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")]
         term := .condbr (.reg "%r2") "bb2" "bb3" },
       { name := "bb2"
         instrs :=
           [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
            .load "%r4" (.int 8) (.reg "%r3"),
            .icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))]
         term := .condbr (.reg "%r5") "bb4" "bb5" },
       { name := "bb4"
         instrs :=
           [.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0"),
            .store (.int 8) (.reg "%r4") (.reg "%r6"),
            .binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))]
         term := .br "bb6" },
       { name := "bb5", instrs := [], term := .br "bb6" },
       { name := "bb6"
         instrs :=
           [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
            .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))]
         term := .br "bb1" },
       { name := "bb3", instrs := [], term := .ret (.int 64) (some (.reg "%r0")) }]
    cur := none
    regNext := 10
    bbNext := 7
    env := packEnv }

private theorem toString_nat_0 : toString (0 : Nat) = "0" := by rfl

private theorem toString_nat_1 : toString (1 : Nat) = "1" := by rfl

private theorem toString_nat_2 : toString (2 : Nat) = "2" := by rfl

private theorem toString_nat_3 : toString (3 : Nat) = "3" := by rfl

private theorem toString_nat_4 : toString (4 : Nat) = "4" := by rfl

private theorem toString_nat_5 : toString (5 : Nat) = "5" := by rfl

private theorem toString_nat_6 : toString (6 : Nat) = "6" := by rfl

private theorem toString_nat_7 : toString (7 : Nat) = "7" := by rfl

private theorem toString_nat_8 : toString (8 : Nat) = "8" := by rfl

private theorem toString_nat_9 : toString (9 : Nat) = "9" := by rfl

private theorem reg_0 : ("%r" ++ "0") = "%r0" := by rfl

private theorem reg_1 : ("%r" ++ "1") = "%r1" := by rfl

private theorem reg_2 : ("%r" ++ "2") = "%r2" := by rfl

private theorem reg_3 : ("%r" ++ "3") = "%r3" := by rfl

private theorem reg_4 : ("%r" ++ "4") = "%r4" := by rfl

private theorem reg_5 : ("%r" ++ "5") = "%r5" := by rfl

private theorem reg_6 : ("%r" ++ "6") = "%r6" := by rfl

private theorem reg_7 : ("%r" ++ "7") = "%r7" := by rfl

private theorem reg_8 : ("%r" ++ "8") = "%r8" := by rfl

private theorem reg_9 : ("%r" ++ "9") = "%r9" := by rfl

private theorem bb_0 : ("bb" ++ "0") = "bb0" := by rfl

private theorem bb_1 : ("bb" ++ "1") = "bb1" := by rfl

private theorem bb_2 : ("bb" ++ "2") = "bb2" := by rfl

private theorem bb_3 : ("bb" ++ "3") = "bb3" := by rfl

private theorem bb_4 : ("bb" ++ "4") = "bb4" := by rfl

private theorem bb_5 : ("bb" ++ "5") = "bb5" := by rfl

private theorem bb_6 : ("bb" ++ "6") = "bb6" := by rfl

private theorem bb_7 : ("bb" ++ "7") = "bb7" := by rfl

private theorem val_beq_i8_4 : (Val.scalar (.int 8) (.reg "%r4") == Val.scalar (.int 8) (.reg "%r4")) = true := by rfl

private theorem val_beq_i64_1 : (Val.scalar (.int 64) (.reg "%r1") == Val.scalar (.int 64) (.reg "%r1")) = true := by rfl

private theorem val_beq_slice_0 : (Val.slice (.reg "%p0") (.reg "%p0_len") == Val.slice (.reg "%p0") (.reg "%p0_len")) = true := by rfl

private theorem val_beq_slice_1 : (Val.slice (.reg "%p1") (.reg "%p1_len") == Val.slice (.reg "%p1") (.reg "%p1_len")) = true := by rfl

private theorem val_beq_diff_3 : (Val.scalar (.int 64) (.reg "%r7") == Val.scalar (.int 64) (.reg "%r0")) = false := by rfl

private theorem ty_beq_64 : (Ty.int 64 == Ty.int 64) = true := by rfl

private theorem ty_beq_8 : (Ty.int 8 == Ty.int 8) = true := by rfl

private theorem ty_beq_1 : (Ty.int 1 == Ty.int 1) = true := by rfl

private theorem pack_ids : assignedIds loopBody = [2, 3] := by rfl

private theorem pack_filter :
    List.filter (fun kv => [2, 3].contains kv.fst) packEnv0 =
      [(3, .scalar (.int 64) (.imm (.int 64 0))),
       (2, .scalar (.int 64) (.imm (.int 64 0)))] := by rfl

private theorem pack_map :
    List.map (fun x : Core.LocalId × Val => x.1)
      [(3, .scalar (.int 64) (.imm (.int 64 0))),
       (2, .scalar (.int 64) (.imm (.int 64 0)))] = [3, 2] := by rfl

private theorem pack_lookup3 :
    lookupEnv packEnv0 3 = some (Val.scalar (.int 64) (.imm (.int 64 0))) := by rfl

private theorem pack_lookup2 :
    lookupEnv packEnv0 2 = some (Val.scalar (.int 64) (.imm (.int 64 0))) := by rfl

private theorem pack_replaceEnv :
    replaceEnv packEnv0
      [(3, .scalar (.int 64) (.reg "%r0")),
       (2, .scalar (.int 64) (.reg "%r1"))] =
      packHeaderEnv := by rfl

private theorem pack_find2 :
    packHeaderEnv.find? (fun kv => kv.1 == 2) =
      some (2, Val.scalar (.int 64) (Operand.reg "%r1")) := by rfl

private theorem pack_find0 :
    packHeaderEnv.find? (fun kv => kv.1 == 0) =
      some (0, Val.slice (Operand.reg "%p0") (Operand.reg "%p0_len")) := by rfl

/-! ## Closed lowering states

Every intermediate state of the body's lowering is a closed definition, so each
run equation below instantiates at a constant state and no record update has to
be re-expanded symbolically. -/

private def packDecl3Stmt : Core.Stmt :=
  .decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
    (.seq (S 99 266) whileStmt restStmt)

private def packDecl2Stmt : Core.Stmt :=
  .decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0) packDecl3Stmt

private def packW3 : Build := { packInit3 with bbNext := 2 }
private def packW4 : Build := { packInit3 with bbNext := 3 }
private def packW5 : Build := { packInit3 with bbNext := 4 }
private def packW6 : Build :=
  { packW5 with
    blocks := updateAt 0 (fun b => { b with term := .br "bb1" }) packW5.blocks,
    cur := none }
private def packW7 : Build :=
  { packW6 with blocks := packW6.blocks ++ [openBlock "bb1"], cur := some 1 }
private def packW8a : Build :=
  { packW7 with
    blocks := updateAt 1 (fun b => { b with instrs := b.instrs ++
      [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0))],
       .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0))]] }) packW7.blocks,
    regNext := 2 }
private def packW8 : Build := { packW8a with env := packHeaderEnv }
private def packW9 : Build :=
  { packW8 with
    blocks := updateAt 1 (fun b => { b with instrs := b.instrs ++
      [.icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")] }) packW8.blocks,
    regNext := 3 }
private def packW11 : Build :=
  { packW9 with
    blocks := updateAt 1 (fun b => { b with term := .condbr (.reg "%r2") "bb2" "bb3" })
      packW9.blocks,
    cur := none }
private def packW12 : Build :=
  { packW11 with blocks := packW11.blocks ++ [openBlock "bb2"], cur := some 2 }
private def packD4 : Build :=
  { packW12 with
    blocks := updateAt 2 (fun b => { b with instrs := b.instrs ++
      [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
       .load "%r4" (.int 8) (.reg "%r3")] }) packW12.blocks,
    regNext := 5,
    env := (4, .scalar (.int 8) (.reg "%r4")) :: packW12.env }
private def packIt3 : Build := { packD4 with bbNext := 7 }
private def packIt5 : Build :=
  { packIt3 with
    blocks := updateAt 2 (fun b => { b with instrs := b.instrs ++
      [.icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))] }) packIt3.blocks,
    regNext := 6 }
private def packIt6 : Build :=
  { packIt5 with
    blocks := updateAt 2 (fun b => { b with term := .condbr (.reg "%r5") "bb4" "bb5" })
      packIt5.blocks,
    cur := none }
private def packIt7 : Build :=
  { packIt6 with blocks := packIt6.blocks ++ [openBlock "bb4"], cur := some 3 }
private def packIt8 : Build :=
  { packIt7 with
    blocks := updateAt 3 (fun b => { b with instrs := b.instrs ++
      [.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0"),
       .store (.int 8) (.reg "%r4") (.reg "%r6")] }) packIt7.blocks,
    regNext := 7 }
private def packIt9 : Build :=
  { packIt8 with
    blocks := updateAt 3 (fun b => { b with instrs := b.instrs ++
      [.binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))] }) packIt8.blocks,
    regNext := 8,
    env := rebind packIt8.env 3 (.scalar (.int 64) (.reg "%r7")) }
private def packIt11 : Build :=
  { packIt9 with
    blocks := updateAt 3 (fun b => { b with term := .br "bb6" }) packIt9.blocks,
    cur := none }
private def packIt12 : Build :=
  { packIt11 with
    blocks := packIt11.blocks ++ [openBlock "bb5"],
    cur := some 4,
    env := packD4.env }
private def packIt15 : Build :=
  { packIt12 with
    blocks := updateAt 4 (fun b => { b with term := .br "bb6" }) packIt12.blocks,
    cur := none }
private def packIt16 : Build :=
  { packIt15 with blocks := packIt15.blocks ++ [openBlock "bb6"], cur := some 5 }
private def packMergedEnv : List (Core.LocalId × Val) :=
  [(4, .scalar (.int 8) (.reg "%r4")),
   (3, .scalar (.int 64) (.reg "%r8")),
   (2, .scalar (.int 64) (.reg "%r1")),
   (0, .slice (.reg "%p0") (.reg "%p0_len")),
   (1, .slice (.reg "%p1") (.reg "%p1_len"))]
private def packIt17 : Build :=
  { packIt16 with
    blocks := updateAt 5 (fun b => { b with instrs := b.instrs ++
      [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")]] })
      packIt16.blocks,
    regNext := 9,
    env := packMergedEnv }
private def packIt18 : Build :=
  { packIt17 with
    blocks := updateAt 5 (fun b => { b with instrs := b.instrs ++
      [.binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))] }) packIt17.blocks,
    regNext := 10,
    env := rebind packIt17.env 2 (.scalar (.int 64) (.reg "%r9")) }
private def packW13 : Build := { packIt18 with env := packIt18.env.tail }
private def packW14a : Build :=
  { packW13 with
    blocks := updateAt 1 (fun b => { b with instrs :=
      [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")],
       .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")],
       .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")] }) packW13.blocks }
private def packW15a : Build :=
  { packW14a with
    blocks := updateAt 5 (fun b => { b with term := .br "bb1" }) packW14a.blocks,
    cur := none }
private def packW15b : Build :=
  { packW15a with blocks := packW15a.blocks ++ [openBlock "bb3"], cur := some 6 }
private def packW15 : Build := { packW15b with env := packHeaderEnv }
private def packF0 : Build :=
  { packW15 with
    blocks := updateAt 6 (fun b => { b with term := .ret (.int 64) (some (.reg "%r0")) })
      packW15.blocks,
    cur := none }
private def packExit3 : Build := { packF0 with env := packF0.env.tail }

private theorem pack_while_prefix :
    (loopPhiPlan "bb0" packW7.env [3, 2]).run packW7 = .ok (packPhiPlan, packW8a) := by
  have h3 : lookupEnv packW7.env 3 = some (Val.scalar (.int 64) (.imm (.int 64 0))) :=
    pack_lookup3
  have h2 : lookupEnv packW7.env 2 = some (Val.scalar (.int 64) (.imm (.int 64 0))) :=
    pack_lookup2
  have hcur : packW7.cur = some 1 := rfl
  have hreg : packW7.regNext = 0 := rfl
  have h01 : (0 + 1 : Nat) = 1 := rfl
  simp only [loopPhiPlan_eq, loopPhiPlanFrom_run_cons, loopPhiPlanFrom_run_nil,
    h3, h2, hcur, hreg, h01, toString_nat_0, reg_0,
    phiOf_run_scalar, emitPhis_run_cons, emitPhis_run_nil,
    List.cons_append, List.nil_append]
  rfl

private theorem pack_cond :
    (lowerExpr condExpr).run packW8 = .ok (.scalar (.int 1) (.reg "%r2"), packW9) := by
  have h2 : packW8.env.find? (fun kv => kv.1 == 2) =
      some (2, Val.scalar (.int 64) (Operand.reg "%r1")) := pack_find2
  have h0 : packW8.env.find? (fun kv => kv.1 == 0) =
      some (0, Val.slice (Operand.reg "%p0") (Operand.reg "%p0_len")) := pack_find0
  have hpred : ipredOf .lt = .ult := rfl
  simp only [condExpr, lowerExpr_cmp_run, lowerExpr_local_run, lowerExpr_len_run,
    fromExcept_run, expectSlice_eq, scalarPair_run, freshReg_run,
    h2, h0, hpred, ty_beq_64]
  rfl

private theorem pack_body_loop :
    (lowerStmt loopBody).run packW12 = .ok ((), packW13) := by
  have hload : (lowerExpr loadExpr).run packW12 =
      .ok (.scalar (.int 8) (.reg "%r4"), { packD4 with env := packW12.env }) := by
    have h0 : packW12.env.find? (fun kv => kv.1 == 0) =
        some (0, Val.slice (Operand.reg "%p0") (Operand.reg "%p0_len")) := pack_find0
    have h2 : packW12.env.find? (fun kv => kv.1 == 2) =
        some (2, Val.scalar (.int 64) (Operand.reg "%r1")) := pack_find2
    simp only [loadExpr, lowerExpr_loadByte_run, lowerExpr_local_run, fromExcept_run,
      expectSlice_eq, indexOperand_run, h0, h2, ty_beq_64]
    rfl
  have hskip : (lowerStmt (.skip (S 119 250))).run packIt18 = .ok ((), packIt18) := by
    rw [lowerStmt_skip_run]
  have hinc : (lowerStmt incIStmt).run packIt17 = .ok ((), packIt18) := by
    have hfind : packIt17.env.find? (fun kv => kv.1 == 2) =
        some (2, Val.scalar (.int 64) (Operand.reg "%r1")) := rfl
    rw [incIStmt, lowerStmt_assign_run]
    simp only [incI, lowerExpr_add_run, lowerExpr_local_run, lowerExpr_usizeLit_run,
      lookupLocal_run, bindLocal_run, hfind]
    rfl
  have hcond : (lowerExpr iteCond).run packIt3 =
      .ok (.scalar (.int 1) (.reg "%r5"), packIt5) := by
    have h4 : packIt3.env.find? (fun kv => kv.1 == 4) =
        some (4, Val.scalar (.int 8) (Operand.reg "%r4")) := rfl
    have hpred : ipredOf .ne = .ne := rfl
    simp only [iteCond, lowerExpr_cmp_run, lowerExpr_local_run, lowerExpr_u8Lit_run,
      scalarPair_run, freshReg_run, h4, hpred, ty_beq_8]
    rfl
  have hthen : (lowerStmt thenBlock).run packIt7 = .ok ((), packIt9) := by
    have h1 : packIt7.env.find? (fun kv => kv.1 == 1) =
        some (1, Val.slice (Operand.reg "%p1") (Operand.reg "%p1_len")) := rfl
    have h3 : packIt7.env.find? (fun kv => kv.1 == 3) =
        some (3, Val.scalar (.int 64) (Operand.reg "%r0")) := rfl
    rw [thenBlock, lowerStmt_block_run]
    simp only [storeStmt, incKStmt, incK, lowerStmt_seq_run, lowerStmt_store_run,
      lowerStmt_assign_run, lowerStmt_skip_run, lowerExpr_local_run, fromExcept_run,
      expectSlice_eq, indexOperand_run, byteOperand_run, lowerExpr_add_run,
      lowerExpr_usizeLit_run, lookupLocal_run, bindLocal_run,
      h1, h3, ty_beq_64]
    rfl
  have hmerge : (mergeEnv (S 155 225) packD4.env packIt9.env packIt12.env "bb4" "bb5").run
      packIt16 = .ok (packMergedEnv, { packIt17 with env := packIt16.env }) := by
    rw [mergeEnv_eq]
    rfl
  have hite : (lowerStmt iteStmt).run packD4 = .ok ((), packIt17) := by
    have hbb4 : packD4.bbNext = 4 := rfl
    have h45 : (4 + 1 : Nat) = 5 := rfl
    have h56 : (5 + 1 : Nat) = 6 := rfl
    have h67 : (6 + 1 : Nat) = 7 := rfl
    have hterm5 : (terminate (.condbr (.reg "%r5") "bb4" "bb5")).run packIt5 =
        .ok ((), packIt6) := rfl
    have hpush6 : (pushNamed "bb4").run packIt6 = .ok ((), packIt7) := rfl
    have hens9 : ensureBlock.run packIt9 = .ok ((), packIt9) := rfl
    have hcn9 : curName.run packIt9 = .ok ("bb4", packIt9) := rfl
    have hterm9 : (terminate (.br "bb6")).run packIt9 = .ok ((), packIt11) := rfl
    have hpush11 : (pushNamed "bb5").run { packIt11 with env := packD4.env } =
        .ok ((), packIt12) := rfl
    have hens12 : ensureBlock.run packIt12 = .ok ((), packIt12) := rfl
    have hcn12 : curName.run packIt12 = .ok ("bb5", packIt12) := rfl
    have hterm12 : (terminate (.br "bb6")).run packIt12 = .ok ((), packIt15) := rfl
    have hpush15 : (pushNamed "bb6").run packIt15 = .ok ((), packIt16) := rfl
    rw [iteStmt, lowerStmt_ite_run]
    simp only [freshBb_run, hbb4, h45, h56, h67]
    rw [← packIt3]
    simp only [hcond, fromExcept_run, expectScalar_eq,
      toString_nat_4, toString_nat_5, toString_nat_6, bb_4, bb_5, bb_6]
    simp only [hterm5]
    simp only [hpush6]
    simp only [hthen]
    simp only [hens9]
    simp only [hcn9]
    simp only [hterm9]
    simp only [hpush11]
    simp only [lowerStmt_skip_run]
    simp only [hens12]
    simp only [hcn12]
    simp only [hterm12]
    simp only [hpush15]
    simp only [hmerge]
    rfl
  rw [loopBody, lowerStmt_block_run, lowerStmt_decl_run]
  simp only [hload]
  change (match (lowerStmt (.seq (S 155 250) iteStmt (.seq (S 234 250) incIStmt
      (.skip (S 119 250))))).run packD4 with
    | Except.error e => Except.error e
    | Except.ok ((), st2) => Except.ok ((), { st2 with env := st2.env.tail })) =
      Except.ok ((), packW13)
  rw [lowerStmt_seq_run]
  simp only [hite]
  rw [lowerStmt_seq_run]
  simp only [hinc]
  simp only [lowerStmt_skip_run]
  rfl

private theorem packW13_blocks : packW13.blocks =
    [{ name := "bb0", instrs := [], term := .br "bb1" },
     { name := "bb1"
       instrs :=
         [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0))],
          .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0))],
          .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")]
       term := .condbr (.reg "%r2") "bb2" "bb3" },
     { name := "bb2"
       instrs :=
         [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
          .load "%r4" (.int 8) (.reg "%r3"),
          .icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))]
       term := .condbr (.reg "%r5") "bb4" "bb5" },
     { name := "bb4"
       instrs :=
         [.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0"),
          .store (.int 8) (.reg "%r4") (.reg "%r6"),
          .binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))]
       term := .br "bb6" },
     { name := "bb5", instrs := [], term := .br "bb6" },
     { name := "bb6"
       instrs :=
         [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
          .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))]
       term := .unreachable }] := rfl

private theorem pack_fixup :
    (fixLoopPhis 1 packW13.env packPhiPlan).run packW13 = .ok ((), packW14a) := by
  have hentry1 : (fixLoopEntry 1 packW13.env
      (3, Val.scalar (.int 64) (.reg "%r0"))).run packW13 =
      (fixPhi 1 "%r0" (.reg "%r8")).run packW13 := rfl
  have hentry2 : (fixLoopEntry 1 packW13.env
      (2, Val.scalar (.int 64) (.reg "%r1"))).run
      (Build.mk
        (updateAt 1 (fun b => Block.mk b.name
          (List.map (addPhiIncoming "%r0" "bb6" (.reg "%r8")) b.instrs) b.term)
          packW13.blocks)
        packW13.cur packW13.regNext packW13.bbNext packW13.env) =
      (fixPhi 1 "%r1" (.reg "%r9")).run
      (Build.mk
        (updateAt 1 (fun b => Block.mk b.name
          (List.map (addPhiIncoming "%r0" "bb6" (.reg "%r8")) b.instrs) b.term)
          packW13.blocks)
        packW13.cur packW13.regNext packW13.bbNext packW13.env) := rfl
  have hstep1 : (fixPhi 1 "%r0" (.reg "%r8")).run packW13 =
      .ok ((), Build.mk
        (updateAt 1 (fun b => Block.mk b.name
          (List.map (addPhiIncoming "%r0" "bb6" (.reg "%r8")) b.instrs) b.term)
          packW13.blocks)
        packW13.cur packW13.regNext packW13.bbNext packW13.env) := rfl
  have hA0 : addPhiIncoming "%r0" "bb6" (.reg "%r8")
      (.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0))]) =
      .phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")] := by
    rw [addPhiIncoming_phi, ite_eq_left (by decide : ("%r0" == "%r0") = true)]
    rfl
  have hA1 : addPhiIncoming "%r0" "bb6" (.reg "%r8")
      (.phi "%r1" (.int 64) [("bb0", .imm (.int 64 0))]) =
      .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0))] := by
    rw [addPhiIncoming_phi, ite_eq_right (by decide : ¬(("%r1" == "%r0") = true))]
  have hA2 : addPhiIncoming "%r0" "bb6" (.reg "%r8")
      (.icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")) =
      .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len") := by
    rw [addPhiIncoming_nonphi _ _ _ _ (by rfl)]
  have hB0 : addPhiIncoming "%r1" "bb6" (.reg "%r9")
      (.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")]) =
      .phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")] := by
    rw [addPhiIncoming_phi, ite_eq_right (by decide : ¬(("%r0" == "%r1") = true))]
  have hB1 : addPhiIncoming "%r1" "bb6" (.reg "%r9")
      (.phi "%r1" (.int 64) [("bb0", .imm (.int 64 0))]) =
      .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")] := by
    rw [addPhiIncoming_phi, ite_eq_left (by decide : ("%r1" == "%r1") = true)]
    rfl
  have hB2 : addPhiIncoming "%r1" "bb6" (.reg "%r9")
      (.icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")) =
      .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len") := by
    rw [addPhiIncoming_nonphi _ _ _ _ (by rfl)]
  have hstep2 : (fixPhi 1 "%r1" (.reg "%r9")).run
      (Build.mk
        (updateAt 1 (fun b => Block.mk b.name
          (List.map (addPhiIncoming "%r0" "bb6" (.reg "%r8")) b.instrs) b.term)
          packW13.blocks)
        packW13.cur packW13.regNext packW13.bbNext packW13.env) =
      .ok ((), packW14a) := by
    rw [fixPhi_run 1 "%r1" (.reg "%r9")
      (Build.mk
        (updateAt 1 (fun b => Block.mk b.name
          (List.map (addPhiIncoming "%r0" "bb6" (.reg "%r8")) b.instrs) b.term)
          packW13.blocks)
        packW13.cur packW13.regNext packW13.bbNext packW13.env) 5
      (Block.mk "bb6" [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
          .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))] (.unreachable))
      (Block.mk "bb1" (List.map (addPhiIncoming "%r0" "bb6" (.reg "%r8"))
          [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0))],
           .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0))],
           .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")])
        (.condbr (.reg "%r2") "bb2" "bb3"))
      rfl rfl rfl]
    simp only [packW13_blocks, packW14a, updateAt, List.map,
      hA0, hA1, hA2, hB0, hB1, hB2] <;> rfl
  rw [packPhiPlan, fixLoopPhis_run_cons]
  rw [hentry1]
  simp only [hstep1]
  rw [fixLoopPhis_run_cons]
  rw [hentry2]
  simp only [hstep2]
  rw [fixLoopPhis_run_nil]

private theorem pack_rest :
    (lowerStmt restStmt).run packW15 = .ok ((), packF0) := by
  have h3 : packW15.env.find? (fun kv => kv.1 == 3) =
      some (3, Val.scalar (.int 64) (Operand.reg "%r0")) := rfl
  rw [restStmt, lowerStmt_seq_run, lowerStmt_ret_run]
  simp only [lowerExpr_local_run, fromExcept_run, expectScalar_eq, h3,
    terminate_run_some (.ret (.int 64) (some (.reg "%r0"))) packW15 6 (by rfl),
    lowerStmt_skip_run]
  rfl

private theorem pack_decl3 :
    (lowerStmt packDecl3Stmt).run packInit2 = .ok ((), packExit3) := by
  have hseq : (lowerStmt (.seq (S 99 266) whileStmt restStmt)).run packInit3 =
      .ok ((), packF0) := by
    have hens0 : ensureBlock.run packInit3 = .ok ((), packInit3) := rfl
    have hcn0 : curName.run packInit3 = .ok ("bb0", packInit3) := rfl
    have hfb1 : freshBb.run packInit3 = .ok ("bb1", packW3) := rfl
    have hfb2 : freshBb.run packW3 = .ok ("bb2", packW4) := rfl
    have hfb3 : freshBb.run packW4 = .ok ("bb3", packW5) := rfl
    have hterm5 : (terminate (.br "bb1")).run packW5 = .ok ((), packW6) := rfl
    have hpush6 : (pushNamed "bb1").run packW6 = .ok ((), packW7) := rfl
    have hids : (packW7.env.filter
        (fun kv => (assignedIds loopBody).contains kv.1)).map (·.1) = [3, 2] := by
      rw [show packW7.env = packEnv0 from rfl, pack_ids, pack_filter]
      rfl
    have hst8 : (Build.mk packW8a.blocks packW8a.cur packW8a.regNext packW8a.bbNext
        (replaceEnv packW7.env packPhiPlan) : Build) = packW8 := by
      rw [show packW7.env = packEnv0 from rfl, packPhiPlan, pack_replaceEnv]
      rfl
    have hterm9 : (terminate (.condbr (.reg "%r2") "bb2" "bb3")).run packW9 =
        .ok ((), packW11) := rfl
    have hpush11 : (pushNamed "bb2").run packW11 = .ok ((), packW12) := rfl
    have hst12 : (Build.mk packW12.blocks packW12.cur packW12.regNext packW12.bbNext
        (replaceEnv packW7.env packPhiPlan) : Build) = packW12 := by
      rw [show packW7.env = packEnv0 from rfl, packPhiPlan, pack_replaceEnv]
      rfl
    have hens13 : ensureBlock.run packW13 = .ok ((), packW13) := rfl
    have hgetd : (packW7.cur).getD 0 = 1 := rfl
    have hterm14 : (terminate (.br "bb1")).run packW14a = .ok ((), packW15a) := rfl
    have hpush15a : (pushNamed "bb3").run packW15a = .ok ((), packW15b) := rfl
    have hst15 : (Build.mk packW15b.blocks packW15b.cur packW15b.regNext
        packW15b.bbNext (replaceEnv packW7.env packPhiPlan) : Build) = packW15 := by
      rw [show packW7.env = packEnv0 from rfl, packPhiPlan, pack_replaceEnv]
      rfl
    rw [lowerStmt_seq_run]
    rw [whileStmt]
    rw [lowerStmt_while_run]
    simp only [hens0]
    simp only [hcn0]
    simp only [hfb1]
    simp only [hfb2]
    simp only [hfb3]
    simp only [hterm5]
    simp only [hpush6]
    simp only [hids, pack_while_prefix]
    simp only [hst8, pack_cond]
    simp only [fromExcept_run, expectScalar_eq]
    simp only [hterm9]
    simp only [hpush11]
    simp only [hst12, pack_body_loop]
    simp only [hens13]
    simp only [hgetd, pack_fixup]
    simp only [hterm14]
    simp only [hpush15a]
    simp only [hst15, pack_rest]
  rw [packDecl3Stmt, lowerStmt_decl_run]
  simp only [lowerExpr_usizeLit_run]
  change (match (lowerStmt (.seq (S 99 266) whileStmt restStmt)).run packInit3 with
    | Except.error e => Except.error e
    | Except.ok ((), st2) => Except.ok ((), { st2 with env := st2.env.tail })) =
      Except.ok ((), packExit3)
  simp only [hseq]
  rfl

private theorem pack_decl2 :
    (lowerStmt packDecl2Stmt).run packInit = .ok ((), packFinal) := by
  rw [packDecl2Stmt, lowerStmt_decl_run]
  simp only [lowerExpr_usizeLit_run]
  change (match (lowerStmt packDecl3Stmt).run packInit2 with
    | Except.error e => Except.error e
    | Except.ok ((), st2) => Except.ok ((), { st2 with env := st2.env.tail })) =
      Except.ok ((), packFinal)
  simp only [pack_decl3]
  rfl

set_option Elab.async false
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem pack_body : (lowerStmt packNonzeroBody).run packInit = .ok ((), packFinal) := by
  rw [packNonzeroBody, lowerStmt_block_run]
  change (lowerStmt packDecl2Stmt).run packInit = .ok ((), packFinal)
  rw [pack_decl2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pack_lower : lower packNonzeroCore = .ok emittedPack := by
  have hsig :
      lower packNonzeroCore =
        ((match (lowerStmt packNonzeroBody).run packInit with
         | .error e => .error e
         | .ok (_, b) => .ok (finish "packNonzero" (.int 64) packParams b)) :
          Except LowerError Function) := by
    rw [lower]
    simp only [packNonzeroCore]
    rw [show llvmTy Core.Ty.usize (S 0 266) = .ok (.int 64) from by
      simp only [llvmTy, llvmTy?]]
    rw [show lowerParamList (S 0 266)
        [{ span := S 15 30, id := 0, ty := .sliceConstU8 },
         { span := S 32 41, id := 1, ty := .sliceU8 }] = .ok (packParams, packEnv) from by
      rfl]
    change ((match (lowerStmt packNonzeroBody).run packInit with
            | .error e => .error e
            | .ok (_, b) => .ok (finish "packNonzero" (.int 64) packParams b)) :
            Except LowerError Function) = _
    rfl
  rw [hsig, pack_body]
  rfl

-- kernel evidence for this module's public declarations
#print axioms emittedPack
#print axioms pack_body
#print axioms pack_lower

end Zjson.Lowering.Pack
