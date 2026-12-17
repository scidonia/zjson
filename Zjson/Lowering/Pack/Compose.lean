/- Zjson/Lowering/Pack/Compose.lean -/
import Zjson.Lowering.Pack.Loop
import Zjson.Lowering.Pack.Eval
import Zjson.Lowering.Rel.Placement
import Zjson.Theory.Source.Basic
import LeanLLVM.Refinement.Relation
import LeanLLVM.Refinement.BlockSemantics
import LeanLLVM.Semantics

namespace Zjson.Lowering.Pack

open LeanLLVM
open LeanLLVM.Refinement
open LeanLLVM.Refinement.BlockSemantics
open Zjson.Lowering.Rel
open Zjson.Theory.Source

/-! ## The hand-authored `sumBytes` consumer -/

/-- The consumer body: sum the bytes `%p[0 .. %n)` into a 64-bit accumulator and
return it.  One byte read per iteration, no writes. -/
def sumBytesFunction : Function where
  name := "sumBytes"
  retTy := .int 64
  params := [("%p", .ptr), ("%n", .int 64)]
  blocks :=
    [{ name := "bb0", instrs := [], term := .br "bb1" },
     { name := "bb1"
       instrs :=
         [.phi "%i" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")],
          .phi "%acc" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")],
          .icmp "%c" .ult 64 (.reg "%i") (.reg "%n")]
       term := .condbr (.reg "%c") "bb2" "bb3" },
     { name := "bb2"
       instrs :=
         [.gep "%q" (.int 8) (.reg "%p") (.reg "%i"),
          .load "%b" (.int 8) (.reg "%q"),
          .zext "%z" 8 64 (.reg "%b"),
          .binop "%acc1" .add 64 (.reg "%acc") (.reg "%z"),
          .binop "%i1" .add 64 (.reg "%i") (.imm (.int 64 1))]
       term := .br "bb1" },
     { name := "bb3", instrs := [], term := .ret (.int 64) (some (.reg "%acc")) }]

/-- The 64-bit wrapping sum of the first `n` bytes of `mem` from address `a`. -/
def sumRun (mem : Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (sumRun mem a n + ((readByte mem (a + n)).getD 0).toNat) % 2 ^ 64

/-- The consumer's argument list: the placed address and the length. -/
def sumArgs (a n : Nat) : List Value :=
  [.ptr a, .int 64 (BitVec.ofNat 64 n)]

/-- Every one of the first `n` bytes from `a` is present in memory. -/
def SumReadable (mem : Mem) (a n : Nat) : Prop :=
  ∀ j, j < n → ∃ b : UInt8, readByte mem (a + j) = some b

/-- The consumer's only admitted outcome: that word, and memory unchanged. -/
def sumReturn (mem : Mem) (a n : Nat) : Outcome :=
  .ret (some (.int 64 (BitVec.ofNat 64 (sumRun mem a n)))) mem

/-- The consumer's total-correctness contract at address `a` and length `n`. -/
def sumContract (a n : Nat) : MemContract where
  budget := fun _ _ => 2 * n + 3
  pre := fun args mem _ => args = sumArgs a n ∧ n ≤ 2 ^ 63 ∧ SumReadable mem a n
  post := fun _ mem _ o => o = sumReturn mem a n

/-- The argument list an exit value plus the producer's destination base selects. -/
def packExitArgs (p : Placement) (dstId : Nat) (v : Value) : List Value :=
  match v with
  | .int 64 w => [.ptr (p.base dstId), .int 64 w]
  | _ => []

/-- The all-zero input of the recorded k+1 failure. -/
def zeroF : Nat → UInt8 := fun _ => 0

/-- The memory of the recorded k+1 failure: the source byte only. -/
def sumWitnessMem : Mem := [(16, 0)]

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### Private step lemmas for the consumer body -/

private theorem emittedSum_bb0 :
    sumBytesFunction.findBlock "bb0" = some { name := "bb0", instrs := [], term := .br "bb1" } := by
  rfl

private theorem emittedSum_bb1 :
    sumBytesFunction.findBlock "bb1" = some
      { name := "bb1"
        instrs :=
          [.phi "%i" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")],
           .phi "%acc" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")],
           .icmp "%c" .ult 64 (.reg "%i") (.reg "%n")]
        term := .condbr (.reg "%c") "bb2" "bb3" } := by
  rfl

private theorem emittedSum_bb2 :
    sumBytesFunction.findBlock "bb2" = some
      { name := "bb2"
        instrs :=
          [.gep "%q" (.int 8) (.reg "%p") (.reg "%i"),
           .load "%b" (.int 8) (.reg "%q"),
           .zext "%z" 8 64 (.reg "%b"),
           .binop "%acc1" .add 64 (.reg "%acc") (.reg "%z"),
           .binop "%i1" .add 64 (.reg "%i") (.imm (.int 64 1))]
        term := .br "bb1" } := by
  rfl

private theorem emittedSum_bb3 :
    sumBytesFunction.findBlock "bb3" = some
      { name := "bb3", instrs := [], term := .ret (.int 64) (some (.reg "%acc")) } := by
  rfl

private theorem runFuel_jump {calls : Calls} {f : Function} {s s' : State}
    (h : step calls f s = .jump s') (n : Nat) :
    runFuel calls (n + 1) f s = runFuel calls n f s' := by
  simp only [runFuel, h]

private theorem ofNat_toNat {w n : Nat} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bytesToNat_singleton (b : UInt8) : bytesToNat [b] = b.toNat := by
  simp [bytesToNat]

private theorem readBytes_one {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) : readBytes m addr 1 = some [b] := by
  simp [readBytes, h]

private theorem loadValue_byte {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) :
    loadValue m (.int 8) addr = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  simp [loadValue, readBytes_one h, bytesToNat_singleton]

private theorem ofNat_mod (w n : Nat) : BitVec.ofNat w (n % 2 ^ w) = BitVec.ofNat w n := by
  apply BitVec.toNat_inj.1
  simp [BitVec.toNat_ofNat, Nat.mod_mod]

private theorem evalBinopNat_add_64 (s t : Nat) :
    evalBinopNat .add 64 (BitVec.ofNat 64 s).toNat (BitVec.ofNat 64 t).toNat
      = some ((s + t) % 2 ^ 64) := by
  simp only [evalBinopNat, evalBinop, Option.map_some]
  congr 1
  rw [ofNat_ofNat_toNat (BitVec.ofNat 64 s), ofNat_ofNat_toNat (BitVec.ofNat 64 t),
    ← BitVec.ofNat_add, BitVec.toNat_ofNat]

private theorem sumRun_succ (mem : Mem) (a i : Nat) (b : UInt8)
    (h : readByte mem (a + i) = some b) :
    sumRun mem a (i + 1) = (sumRun mem a i + b.toNat) % 2 ^ 64 := by
  simp [sumRun, h]

private theorem execTerm_br {env : Env} {mem : Mem} {next : Nat} {pc : String}
    {pre : Option String} {dest : String} :
    execTerm ⟨env, mem, next, pc, pre⟩ (.br dest) =
      .jump ⟨env, mem, next, dest, some pc⟩ := by
  simp [execTerm]

private theorem execTerm_condbr_tag {env : Env} {mem : Mem} {next : Nat} {pc : String}
    {pre : Option String} {test : Operand} {t f : String} {bit : BitVec 1}
    (h : evalOperand ⟨env, mem, next, pc, pre⟩ test = some (.int 1 bit)) (hb : bit = 1) :
    execTerm ⟨env, mem, next, pc, pre⟩ (.condbr test t f) =
      .jump ⟨env, mem, next, t, some pc⟩ := by
  simp [execTerm, h, hb]

private theorem execTerm_condbr_untag {env : Env} {mem : Mem} {next : Nat} {pc : String}
    {pre : Option String} {test : Operand} {t f : String} {bit : BitVec 1}
    (h : evalOperand ⟨env, mem, next, pc, pre⟩ test = some (.int 1 bit)) (hb : bit = 0) :
    execTerm ⟨env, mem, next, pc, pre⟩ (.condbr test t f) =
      .jump ⟨env, mem, next, f, some pc⟩ := by
  simp [execTerm, h, hb]

private theorem execTerm_ret_int64 {env : Env} {mem : Mem} {next : Nat} {pc : String}
    {pre : Option String} {op : Operand} {v : Value}
    (h : evalOperand ⟨env, mem, next, pc, pre⟩ op = some v) :
    execTerm ⟨env, mem, next, pc, pre⟩ (.ret (.int 64) (some op)) =
      .ret (some v) ⟨env, mem, next, pc, pre⟩ := by
  simp [execTerm, h]

private theorem step_sum_bb0 (env : Env) (mem : Mem) (next : Nat) (pre : Option String) :
    step noCalls sumBytesFunction ⟨env, mem, next, "bb0", pre⟩ =
      .jump ⟨env, mem, next, "bb1", some "bb0"⟩ := by
  simp only [step, emittedSum_bb0, denoteCode, denoteRun, State.bindAll]
  exact execTerm_br

private theorem step_sum_bb1_pre (env : Env) (mem : Mem) (next : Nat) {n : Nat}
    (hn : lookupName env "%n" = some (.int 64 (BitVec.ofNat 64 n)))
    (hn64 : n < 2 ^ 64) :
    step noCalls sumBytesFunction ⟨env, mem, next, "bb1", some "bb0"⟩ =
      .jump ⟨("%c", .int 1 (BitVec.ofNat 1 (if 0 < n then 1 else 0))) ::
              ("%acc", .int 64 (BitVec.ofNat 64 0)) ::
              ("%i", .int 64 (BitVec.ofNat 64 0)) :: env,
            mem, next, (if decide (0 < n) then "bb2" else "bb3"), some "bb1"⟩ := by
  have hphi1 : phiSelect ⟨env, mem, next, "bb1", some "bb0"⟩
      [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")] =
      some (.int 64 (BitVec.ofNat 64 0)) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue]
  have hphi2 : phiSelect ⟨env, mem, next, "bb1", some "bb0"⟩
      [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")] =
      some (.int 64 (BitVec.ofNat 64 0)) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue]
  have h1 : evalOperand ⟨("%acc", .int 64 (BitVec.ofNat 64 0)) ::
      ("%i", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.reg "%i") = some (.int 64 (BitVec.ofNat 64 0)) := by
    simp [evalOperand, lookupName]
  have hn' : lookupName (("%acc", .int 64 (BitVec.ofNat 64 0)) ::
      ("%i", .int 64 (BitVec.ofNat 64 0)) :: env) "%n" =
      some (.int 64 (BitVec.ofNat 64 n)) := by
    simp [lookupName, hn]
  have h2 : evalOperand ⟨("%acc", .int 64 (BitVec.ofNat 64 0)) ::
      ("%i", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.reg "%n") = some (.int 64 (BitVec.ofNat 64 n)) := evalOperand_reg_of hn'
  have h1n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 0)) = some 0 := by
    simp [Value.intToNat, ofNat_toNat (show 0 < 2 ^ 64 by decide)]
  have h2n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 n)) = some n := by
    simp [Value.intToNat, ofNat_toNat hn64]
  have hg : evalICmpNat .ult 64 0 n = BitVec.ofNat 1 (if 0 < n then 1 else 0) :=
    ult_guard 0 n (by decide) hn64
  have hicmp : evalInstr noCalls ⟨("%acc", .int 64 (BitVec.ofNat 64 0)) ::
      ("%i", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.icmp "%c" .ult 64 (.reg "%i") (.reg "%n")) =
      some ⟨("%c", .int 1 (BitVec.ofNat 1 (if 0 < n then 1 else 0))) ::
        ("%acc", .int 64 (BitVec.ofNat 64 0)) ::
        ("%i", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩ := by
    simp only [evalInstr, h1, h2, h1n, h2n, hg, State.bind]
  have hcode : denoteCode noCalls
      [.phi "%i" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")],
       .phi "%acc" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")],
       .icmp "%c" .ult 64 (.reg "%i") (.reg "%n")]
      ⟨env, mem, next, "bb1", some "bb0"⟩ =
      some ⟨("%c", .int 1 (BitVec.ofNat 1 (if 0 < n then 1 else 0))) ::
        ("%acc", .int 64 (BitVec.ofNat 64 0)) ::
        ("%i", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, State.bind, hphi1, hphi2, hicmp,
      List.nil_append, List.singleton_append, List.append_assoc]
  have hbit : evalOperand ⟨("%c", .int 1 (BitVec.ofNat 1 (if 0 < n then 1 else 0))) ::
        ("%acc", .int 64 (BitVec.ofNat 64 0)) ::
        ("%i", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.reg "%c") = some (.int 1 (BitVec.ofNat 1 (if 0 < n then 1 else 0))) := by
    simp [evalOperand, lookupName]
  simp only [step, emittedSum_bb1, hcode]
  by_cases h : 0 < n
  · have hb : (BitVec.ofNat 1 (if 0 < n then 1 else 0)) = (1 : BitVec 1) := by
      rw [if_pos h]; rfl
    have hpc : (if decide (0 < n) then "bb2" else "bb3") = "bb2" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_tag hbit hb
  · have hb : (BitVec.ofNat 1 (if 0 < n then 1 else 0)) = (0 : BitVec 1) := by
      rw [if_neg h]; rfl
    have hpc : (if decide (0 < n) then "bb2" else "bb3") = "bb3" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_untag hbit hb

private theorem step_sum_bb1_iter (env : Env) (mem : Mem) (next : Nat) {n i s : Nat}
    (hn : lookupName env "%n" = some (.int 64 (BitVec.ofNat 64 n)))
    (hi1 : lookupName env "%i1" = some (.int 64 (BitVec.ofNat 64 i)))
    (ha1 : lookupName env "%acc1" = some (.int 64 (BitVec.ofNat 64 s)))
    (hn64 : n < 2 ^ 64) (hi64 : i < 2 ^ 64) :
    step noCalls sumBytesFunction ⟨env, mem, next, "bb1", some "bb2"⟩ =
      .jump ⟨("%c", .int 1 (BitVec.ofNat 1 (if i < n then 1 else 0))) ::
              ("%acc", .int 64 (BitVec.ofNat 64 s)) ::
              ("%i", .int 64 (BitVec.ofNat 64 i)) :: env,
            mem, next, (if decide (i < n) then "bb2" else "bb3"), some "bb1"⟩ := by
  have hphi1 : phiSelect ⟨env, mem, next, "bb1", some "bb2"⟩
      [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")] =
      some (.int 64 (BitVec.ofNat 64 i)) := by
    have hop : evalOperand ⟨env, mem, next, "bb1", some "bb2"⟩ (.reg "%i1") =
        some (.int 64 (BitVec.ofNat 64 i)) := evalOperand_reg_of hi1
    have hinc : phiIncoming "bb2" [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")] =
        some (.reg "%i1") := rfl
    exact phiSelect_eq rfl hinc hop
  have hphi2 : phiSelect ⟨env, mem, next, "bb1", some "bb2"⟩
      [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")] =
      some (.int 64 (BitVec.ofNat 64 s)) := by
    have hop : evalOperand ⟨env, mem, next, "bb1", some "bb2"⟩ (.reg "%acc1") =
        some (.int 64 (BitVec.ofNat 64 s)) := evalOperand_reg_of ha1
    have hinc : phiIncoming "bb2" [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")] =
        some (.reg "%acc1") := rfl
    exact phiSelect_eq rfl hinc hop
  have h1 : evalOperand ⟨("%acc", .int 64 (BitVec.ofNat 64 s)) ::
      ("%i", .int 64 (BitVec.ofNat 64 i)) :: env, mem, next, "bb1", some "bb2"⟩
      (.reg "%i") = some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [evalOperand, lookupName]
  have hn' : lookupName (("%acc", .int 64 (BitVec.ofNat 64 s)) ::
      ("%i", .int 64 (BitVec.ofNat 64 i)) :: env) "%n" =
      some (.int 64 (BitVec.ofNat 64 n)) := by
    simp [lookupName, hn]
  have h2 : evalOperand ⟨("%acc", .int 64 (BitVec.ofNat 64 s)) ::
      ("%i", .int 64 (BitVec.ofNat 64 i)) :: env, mem, next, "bb1", some "bb2"⟩
      (.reg "%n") = some (.int 64 (BitVec.ofNat 64 n)) := evalOperand_reg_of hn'
  have h1n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 i)) = some i := by
    simp [Value.intToNat, ofNat_toNat hi64]
  have h2n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 n)) = some n := by
    simp [Value.intToNat, ofNat_toNat hn64]
  have hg : evalICmpNat .ult 64 i n = BitVec.ofNat 1 (if i < n then 1 else 0) :=
    ult_guard i n hi64 hn64
  have hicmp : evalInstr noCalls ⟨("%acc", .int 64 (BitVec.ofNat 64 s)) ::
      ("%i", .int 64 (BitVec.ofNat 64 i)) :: env, mem, next, "bb1", some "bb2"⟩
      (.icmp "%c" .ult 64 (.reg "%i") (.reg "%n")) =
      some ⟨("%c", .int 1 (BitVec.ofNat 1 (if i < n then 1 else 0))) ::
        ("%acc", .int 64 (BitVec.ofNat 64 s)) ::
        ("%i", .int 64 (BitVec.ofNat 64 i)) :: env, mem, next, "bb1", some "bb2"⟩ := by
    simp only [evalInstr, h1, h2, h1n, h2n, hg, State.bind]
  have hcode : denoteCode noCalls
      [.phi "%i" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%i1")],
       .phi "%acc" (.int 64) [("bb0", .imm (.int 64 0)), ("bb2", .reg "%acc1")],
       .icmp "%c" .ult 64 (.reg "%i") (.reg "%n")]
      ⟨env, mem, next, "bb1", some "bb2"⟩ =
      some ⟨("%c", .int 1 (BitVec.ofNat 1 (if i < n then 1 else 0))) ::
        ("%acc", .int 64 (BitVec.ofNat 64 s)) ::
        ("%i", .int 64 (BitVec.ofNat 64 i)) :: env, mem, next, "bb1", some "bb2"⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, State.bind, hphi1, hphi2, hicmp,
      List.nil_append, List.singleton_append, List.append_assoc]
  have hbit : evalOperand ⟨("%c", .int 1 (BitVec.ofNat 1 (if i < n then 1 else 0))) ::
        ("%acc", .int 64 (BitVec.ofNat 64 s)) ::
        ("%i", .int 64 (BitVec.ofNat 64 i)) :: env, mem, next, "bb1", some "bb2"⟩
      (.reg "%c") = some (.int 1 (BitVec.ofNat 1 (if i < n then 1 else 0))) := by
    simp [evalOperand, lookupName]
  simp only [step, emittedSum_bb1, hcode]
  by_cases h : i < n
  · have hb : (BitVec.ofNat 1 (if i < n then 1 else 0)) = (1 : BitVec 1) := by
      rw [if_pos h]; rfl
    have hpc : (if decide (i < n) then "bb2" else "bb3") = "bb2" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_tag hbit hb
  · have hb : (BitVec.ofNat 1 (if i < n then 1 else 0)) = (0 : BitVec 1) := by
      rw [if_neg h]; rfl
    have hpc : (if decide (i < n) then "bb2" else "bb3") = "bb3" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_untag hbit hb

private theorem step_sum_bb2 (env : Env) (mem : Mem) (next : Nat) (pre : Option String)
    {a i s : Nat} {b : UInt8}
    (hp : lookupName env "%p" = some (.ptr a))
    (hi : lookupName env "%i" = some (.int 64 (BitVec.ofNat 64 i)))
    (ha : lookupName env "%acc" = some (.int 64 (BitVec.ofNat 64 s)))
    (hread : readByte mem (a + i) = some b)
    (hi63 : i < 2 ^ 63) :
    step noCalls sumBytesFunction ⟨env, mem, next, "bb2", pre⟩ =
      .jump ⟨("%i1", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%acc1", .int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
              ("%z", .int 64 (BitVec.ofNat 64 b.toNat)) ::
              ("%b", .int 8 (BitVec.ofNat 8 b.toNat)) ::
              ("%q", .ptr (a + i)) :: env,
            mem, next, "bb1", some "bb2"⟩ := by
  have hp' : evalOperand ⟨env, mem, next, "bb2", pre⟩ (.reg "%p") = some (.ptr a) :=
    evalOperand_reg_of hp
  have hi' : evalOperand ⟨env, mem, next, "bb2", pre⟩ (.reg "%i") =
      some (.int 64 (BitVec.ofNat 64 i)) := evalOperand_reg_of hi
  have hs : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat = i := signExtend64_ofNat hi63
  have hpos : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat < 2 ^ 63 := by
    rw [hs]; exact hi63
  have hgep : evalInstr noCalls ⟨env, mem, next, "bb2", pre⟩
      (.gep "%q" (.int 8) (.reg "%p") (.reg "%i")) =
      some (State.bind ⟨env, mem, next, "bb2", pre⟩ "%q" (.ptr (a + i))) := by
    rw [evalInstr_gep_i8 hp' hi' hpos, hs]
  have hq : evalOperand ⟨("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%q") = some (.ptr (a + i)) := by
    simp [evalOperand, lookupName]
  have hload : evalInstr noCalls
      ⟨("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.load "%b" (.int 8) (.reg "%q")) =
      some ⟨("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
              ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩ := by
    have hl : loadValue mem (.int 8) (a + i) = some (.int 8 (BitVec.ofNat 8 b.toNat)) :=
      loadValue_byte hread
    exact evalInstr_load hq hl
  have hb' : evalOperand ⟨("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
              ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%b") = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    simp [evalOperand, lookupName]
  have hzext : evalInstr noCalls
      ⟨("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.zext "%z" 8 64 (.reg "%b")) =
      some ⟨("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩ := by
    have h := evalInstr_zext (calls := noCalls) (d := "%z") (wIn := 8) (wOut := 64) hb'
    rw [ofNat_toNat (w := 8) b.toNat_lt] at h
    exact h
  have haccOp : evalOperand ⟨("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
      ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
      ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%acc") = some (.int 64 (BitVec.ofNat 64 s)) := by
    simp [evalOperand, lookupName, ha]
  have hzOp : evalOperand ⟨("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
      ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
      ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%z") = some (.int 64 (BitVec.ofNat 64 b.toNat)) := by
    simp [evalOperand, lookupName]
  have hacc1 : evalInstr noCalls
      ⟨("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.binop "%acc1" .add 64 (.reg "%acc") (.reg "%z")) =
      some ⟨("%acc1", Value.int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
        ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩ :=
    evalInstr_binop haccOp hzOp (evalBinopNat_add_64 s b.toNat)
  have hiOp : evalOperand ⟨("%acc1",
      Value.int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
      ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
      ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
      ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%i") = some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [evalOperand, lookupName, hi]
  have himm : evalOperand ⟨("%acc1",
      Value.int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
      ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
      ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
      ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.imm (.int 64 1)) = some (.int 64 1) := rfl
  have hi1 : evalInstr noCalls
      ⟨("%acc1", Value.int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
        ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩
      (.binop "%i1" .add 64 (.reg "%i") (.imm (.int 64 1))) =
      some ⟨("%i1", Value.int 64 (BitVec.ofNat 64 (i + 1))) ::
        ("%acc1", Value.int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
        ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩ := by
    have h := evalInstr_binop (calls := noCalls) (d := "%i1") hiOp himm (evalBinopNat_add_64 i 1)
    rw [show BitVec.ofNat 64 ((i + 1) % 2 ^ 64) = BitVec.ofNat 64 (i + 1)
      from ofNat_mod 64 (i + 1)] at h
    exact h
  have hcode : denoteCode noCalls
      [.gep "%q" (.int 8) (.reg "%p") (.reg "%i"),
       .load "%b" (.int 8) (.reg "%q"),
       .zext "%z" 8 64 (.reg "%b"),
       .binop "%acc1" .add 64 (.reg "%acc") (.reg "%z"),
       .binop "%i1" .add 64 (.reg "%i") (.imm (.int 64 1))]
      ⟨env, mem, next, "bb2", pre⟩ =
      some ⟨("%i1", Value.int 64 (BitVec.ofNat 64 (i + 1))) ::
        ("%acc1", Value.int 64 (BitVec.ofNat 64 ((s + b.toNat) % 2 ^ 64))) ::
        ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + i)) :: env, mem, next, "bb2", pre⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, hgep, hload, hzext, hacc1, hi1, State.bind]
  simp only [step, emittedSum_bb2, hcode]
  exact execTerm_br

private theorem step_sum_bb3 (env : Env) (mem : Mem) (next : Nat) (pre : Option String) {s : Nat}
    (ha : lookupName env "%acc" = some (.int 64 (BitVec.ofNat 64 s))) :
    step noCalls sumBytesFunction ⟨env, mem, next, "bb3", pre⟩ =
      .ret (some (.int 64 (BitVec.ofNat 64 s))) ⟨env, mem, next, "bb3", pre⟩ := by
  have hop : evalOperand ⟨env, mem, next, "bb3", pre⟩ (.reg "%acc") =
      some (.int 64 (BitVec.ofNat 64 s)) := evalOperand_reg_of ha
  simp only [step, emittedSum_bb3, denoteCode, denoteRun, State.bindAll]
  exact execTerm_ret_int64 hop

/-- The loop head: after `bb1`'s phis and guard, at `bb2` or `bb3`. -/
private structure SumHead (a n : Nat) (mem : Mem) (i : Nat) (s : State) : Prop where
  pc : s.pc = if decide (i < n) then "bb2" else "bb3"
  predecessor : s.pre = some "bb1"
  guard : lookupName s.env "%c" =
    some (.int 1 (BitVec.ofNat 1 (if i < n then 1 else 0)))
  ptr : lookupName s.env "%p" = some (.ptr a)
  len : lookupName s.env "%n" = some (.int 64 (BitVec.ofNat 64 n))
  acc : lookupName s.env "%acc" = some (.int 64 (BitVec.ofNat 64 (sumRun mem a i)))
  idx : lookupName s.env "%i" = some (.int 64 (BitVec.ofNat 64 i))
  mem_eq : s.mem = mem

/-- The nonzero non-vacuity witness of the composition: a concrete consumer run at
the landed producer exit memory, proved by computation. -/
private theorem pack_sum_compose_witness :
    runFuel noCalls 5 sumBytesFunction
        (EntryState sumBytesFunction
          [.ptr (witnessPlacement.base 1), .int 64 (BitVec.ofNat 64 (countNZ witnessF 1))]
          (writeByte witnessMem 32 42) 1) =
      some (sumReturn (writeByte witnessMem 32 42) (witnessPlacement.base 1)
        (countNZ witnessF 1)) := by
  decide

theorem packExitArgs_return (p : Placement) (dstId k : Nat) :
    packExitArgs p dstId (scalarTarget (.usize (UInt64.ofNat k))) =
      sumArgs (p.base dstId) k := by
  simp [packExitArgs, scalarTarget, sumArgs]
  exact ofNat_mod 64 k

theorem sum_satisfies (a n : Nat) :
    Satisfies noCalls sumBytesFunction (sumContract a n) := by
  intro args mem next hpre
  obtain ⟨hargs, hn63, hread⟩ := hpre
  subst hargs
  have hn64 : n < 2 ^ 64 := by omega
  have hstate : EntryState sumBytesFunction (sumArgs a n) mem next =
      ⟨[("%p", .ptr a), ("%n", .int 64 (BitVec.ofNat 64 n))], mem, next, "bb0", none⟩ := rfl
  let s1 : State := ⟨[("%p", .ptr a), ("%n", .int 64 (BitVec.ofNat 64 n))],
    mem, next, "bb1", some "bb0"⟩
  let s2 : State := ⟨("%c", .int 1 (BitVec.ofNat 1 (if 0 < n then 1 else 0))) ::
      ("%acc", .int 64 (BitVec.ofNat 64 0)) ::
      ("%i", .int 64 (BitVec.ofNat 64 0)) ::
      [("%p", .ptr a), ("%n", .int 64 (BitVec.ofNat 64 n))],
    mem, next, (if decide (0 < n) then "bb2" else "bb3"), some "bb1"⟩
  have hstep1 : step noCalls sumBytesFunction
      (EntryState sumBytesFunction (sumArgs a n) mem next) = .jump s1 := by
    rw [hstate]
    exact step_sum_bb0 _ mem next none
  have hstep2 : step noCalls sumBytesFunction s1 = .jump s2 := by
    have hlen : lookupName [("%p", Value.ptr a), ("%n", Value.int 64 (BitVec.ofNat 64 n))] "%n" =
        some (Value.int 64 (BitVec.ofNat 64 n)) := by simp [lookupName]
    exact step_sum_bb1_pre _ mem next hlen hn64
  have hhead0 : SumHead a n mem 0 s2 := by
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [s2, lookupName]
    · simp [s2, lookupName]
    · simp [s2, lookupName]
    · simp [s2, lookupName, sumRun]
    · simp [s2, lookupName]
  have hiter : ∀ j, 0 ≤ j → j < n → ∀ s, SumHead a n mem j s →
      ∃ s', Jumps 2 sumBytesFunction s s' ∧ SumHead a n mem (j + 1) s' := by
    intro j _ hjn s hs
    obtain ⟨hpc, hpred, hguard, hptr, hlen', hacc, hidx, hmem⟩ := hs
    obtain ⟨henv, smem, snext, spc, spre⟩ := s
    have hpce : spc = (if decide (j < n) then "bb2" else "bb3") := hpc
    have hmeme : smem = mem := hmem
    subst smem
    have hpc2 : spc = "bb2" := by
      rw [show (if decide (j < n) then "bb2" else "bb3") = "bb2" from by simp [hjn]] at hpce
      exact hpce
    subst hpc2
    obtain ⟨b, hb⟩ := hread j hjn
    have hi63 : j < 2 ^ 63 := by omega
    have hi64 : j + 1 < 2 ^ 64 := by omega
    let t1 : State := ⟨("%i1", Value.int 64 (BitVec.ofNat 64 (j + 1))) ::
        ("%acc1", Value.int 64 (BitVec.ofNat 64 ((sumRun mem a j + b.toNat) % 2 ^ 64))) ::
        ("%z", Value.int 64 (BitVec.ofNat 64 b.toNat)) ::
        ("%b", Value.int 8 (BitVec.ofNat 8 b.toNat)) ::
        ("%q", Value.ptr (a + j)) :: henv,
        mem, snext, "bb1", some "bb2"⟩
    let t2 : State := ⟨("%c", Value.int 1 (BitVec.ofNat 1 (if j + 1 < n then 1 else 0))) ::
        ("%acc", Value.int 64 (BitVec.ofNat 64 ((sumRun mem a j + b.toNat) % 2 ^ 64))) ::
        ("%i", Value.int 64 (BitVec.ofNat 64 (j + 1))) :: t1.env,
        mem, snext, (if decide (j + 1 < n) then "bb2" else "bb3"), some "bb1"⟩
    have h1 : step noCalls sumBytesFunction ⟨henv, mem, snext, "bb2", spre⟩ = .jump t1 :=
      step_sum_bb2 henv mem snext spre hptr hidx hacc hb hi63
    have hn1 : lookupName t1.env "%n" = some (.int 64 (BitVec.ofNat 64 n)) := by
      simp [t1, lookupName, hlen']
    have hi1 : lookupName t1.env "%i1" = some (.int 64 (BitVec.ofNat 64 (j + 1))) := by
      simp [t1, lookupName]
    have ha1 : lookupName t1.env "%acc1" =
        some (.int 64 (BitVec.ofNat 64 ((sumRun mem a j + b.toNat) % 2 ^ 64))) := by
      simp [t1, lookupName]
    have h2 : step noCalls sumBytesFunction t1 = .jump t2 :=
      step_sum_bb1_iter t1.env mem snext hn1 hi1 ha1 hn64 hi64
    have hhead2 : SumHead a n mem (j + 1) t2 := by
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp [t2, lookupName]
      · simp [t2, t1, lookupName, hptr]
      · simp [t2, t1, lookupName, hlen']
      · have hss : sumRun mem a (j + 1) = (sumRun mem a j + b.toNat) % 2 ^ 64 :=
          sumRun_succ mem a j b hb
        simp [t2, lookupName, hss]
      · simp [t2, lookupName]
    exact ⟨t2, Jumps.step h1 (Jumps.step h2 (Jumps.zero sumBytesFunction t2)), hhead2⟩
  have hexit : ∀ s, SumHead a n mem n s →
      ∃ v s', step noCalls sumBytesFunction s = .ret v s' := by
    intro s hs
    obtain ⟨hpc, hpred, hguard, hptr, hlen', hacc, hidx, hmem⟩ := hs
    obtain ⟨henv, smem, snext, spc, spre⟩ := s
    have hpce : spc = (if decide (n < n) then "bb2" else "bb3") := hpc
    have hmeme : smem = mem := hmem
    subst smem
    have hpc3 : spc = "bb3" := by
      rw [show (if decide (n < n) then "bb2" else "bb3") = "bb3" from by simp] at hpce
      exact hpce
    subst hpc3
    exact ⟨_, _, step_sum_bb3 henv mem snext spre hacc⟩
  obtain ⟨sa, vo, sb, hjumps, hheadN, hstep, hrun⟩ :=
    loop_walk sumBytesFunction (fun j s => SumHead a n mem j s) 0 n 2 (Nat.zero_le n)
      hiter hexit s2 hhead0
  have hdone : runFuel noCalls (2 * n + 3) sumBytesFunction
      (EntryState sumBytesFunction (sumArgs a n) mem next) = some (.ret vo sb.mem) := by
    have hX : 2 * n + 3 = (2 * (n - 0) + 1) + 2 := by omega
    rw [hX, runFuel_two_jumps hstep1 hstep2 (2 * (n - 0) + 1)]
    exact hrun
  constructor
  · refine ⟨vo, sb.mem, ?_⟩
    simpa [sumContract] using hdone
  · intro o hbeh
    rcases hbeh with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hbad := runFuel_outcome_unique hk hdone
      cases hbad
    · have ho : o = .ret vo sb.mem := runFuel_outcome_unique hk hdone
      obtain ⟨hpcN, hpredN, hguardN, hptrN, hlenN, haccN, hidxN, hmemN⟩ := hheadN
      obtain ⟨henvN, smemN, snextN, spcN, spreN⟩ := sa
      have hpcNe : spcN = (if decide (n < n) then "bb2" else "bb3") := hpcN
      have hmemNe : smemN = mem := hmemN
      subst smemN
      have hpcN3 : spcN = "bb3" := by
        rw [show (if decide (n < n) then "bb2" else "bb3") = "bb3" from by simp] at hpcNe
        exact hpcNe
      subst hpcN3
      have hret := step_sum_bb3 henvN mem snextN spreN haccN
      rw [hret] at hstep
      injection hstep with hv hs
      subst vo
      subst sb
      rw [ho]
      rfl

theorem sum_witness :
    (sumContract 0 2).pre (sumArgs 0 2) [(0, 3), (1, 4)] 0 ∧
    runFuel noCalls ((sumContract 0 2).budget (sumArgs 0 2) [(0, 3), (1, 4)])
        sumBytesFunction
        (EntryState sumBytesFunction (sumArgs 0 2) [(0, 3), (1, 4)] 0) =
      some (sumReturn [(0, 3), (1, 4)] 0 2) := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, by decide, ?_⟩
    intro j hj
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
  · decide

theorem pack_finished_sum_composes
    {args : List Value} {mem m : Mem} {v : Option Value} {next : Nat}
    (hfin : PackFinished args mem v m) :
    ∃ (f : Nat → UInt8) (p : Placement) (dstId srcLen : Nat) (w : Value),
      v = some w ∧
      w = scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))) ∧
      SumReadable m (p.base dstId) (countNZ f srcLen) ∧
      packExitArgs p dstId w = sumArgs (p.base dstId) (countNZ f srcLen) ∧
      (sumContract (p.base dstId) (countNZ f srcLen)).pre
          (packExitArgs p dstId w) m next ∧
      runFuel noCalls (2 * countNZ f srcLen + 3) sumBytesFunction
          (EntryState sumBytesFunction (packExitArgs p dstId w) m next) =
        some (sumReturn m (p.base dstId) (countNZ f srcLen)) ∧
      (sumContract (p.base dstId) (countNZ f srcLen)).post
          (packExitArgs p dstId w) m next
          (sumReturn m (p.base dstId) (countNZ f srcLen)) := by
  obtain ⟨p, srcId, dstId, srcLen, dstLen, f, g, di, base,
    hpp, hfit, hargs, hpl0, hv, hpl1, hprefix, hsuffix, hsrc, hframe⟩ := hfin
  have hcnt : countNZ f srcLen ≤ 2 ^ 63 := by
    have := countNZ_le f srcLen
    omega
  have hread : SumReadable m (p.base dstId) (countNZ f srcLen) := by
    intro j hj
    exact ⟨nthNZ f srcLen j, hprefix j hj⟩
  have hbridge : packExitArgs p dstId
        (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen)))) =
      sumArgs (p.base dstId) (countNZ f srcLen) :=
    packExitArgs_return p dstId (countNZ f srcLen)
  have hpre : (sumContract (p.base dstId) (countNZ f srcLen)).pre
      (packExitArgs p dstId (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))))) m next :=
    ⟨hbridge, hcnt, hread⟩
  have hsat := sum_satisfies (p.base dstId) (countNZ f srcLen)
  obtain ⟨hcomp, hpostAll⟩ :=
    hsat (packExitArgs p dstId (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))))) m next hpre
  obtain ⟨rv, rm, hcomp⟩ := hcomp
  have hpost := hpostAll (.ret rv rm) (Or.inr ⟨_, hcomp⟩)
  have hbud : (sumContract (p.base dstId) (countNZ f srcLen)).budget
      (packExitArgs p dstId (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))))) m
      = 2 * countNZ f srcLen + 3 := rfl
  rw [hbud] at hcomp
  have hret : (.ret rv rm : Outcome) = sumReturn m (p.base dstId) (countNZ f srcLen) := hpost
  refine ⟨f, p, dstId, srcLen,
    scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))),
    hv, rfl, hread, hbridge, hpre, ?_, ?_⟩
  · rw [hcomp, hret]
  · rfl

theorem pack_finished_zero_witness :
    PackFinished (packArgs witnessPlacement 0 1 1 1) sumWitnessMem
        (some (scalarTarget (.usize (UInt64.ofNat (countNZ zeroF 1))))) sumWitnessMem ∧
      countNZ zeroF 1 = 0 ∧
      ¬ SumReadable sumWitnessMem (witnessPlacement.base 1) 1 := by
  have hcount : countNZ zeroF 1 = 0 := by simp [countNZ, zeroF]
  have hb0 : ∀ {x : Zjson.Core.AllocId} {a : Zjson.Semantics.Model.Alloc},
      (heapAt 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase).lookup x = some a →
      x = 0 → a = srcAlloc 1 zeroF := by
    intro x a hx h
    subst h
    have h' : (heapAt 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase).lookup 0 =
        some (srcAlloc 1 zeroF) := by
      simp [heapAt, Zjson.Semantics.Model.Heap.lookup]
    rw [h'] at hx
    exact (Option.some.inj hx).symm
  have hb1 : ∀ {x : Zjson.Core.AllocId} {a : Zjson.Semantics.Model.Alloc},
      (heapAt 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase).lookup x = some a →
      x = 1 → a = dstAlloc 1 zeroF witnessG witnessDi 0 0 := by
    intro x a hx h
    subst h
    have h' : (heapAt 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase).lookup 1 =
        some (dstAlloc 1 zeroF witnessG witnessDi 0 0) := by
      simp [heapAt, Zjson.Semantics.Model.Heap.lookup]
    rw [h'] at hx
    exact (Option.some.inj hx).symm
  have hplaced0 : Placed (heapAt 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase)
      witnessPlacement sumWitnessMem := by
    refine ⟨?_, ?_, ?_⟩
    · intro id
      constructor
      · intro hmem
        simp [witnessPlacement] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨srcAlloc 1 zeroF, by simp [heapAt, Zjson.Semantics.Model.Heap.lookup]⟩
        · exact ⟨dstAlloc 1 zeroF witnessG witnessDi 0 0,
            by simp [heapAt, Zjson.Semantics.Model.Heap.lookup]⟩
      · intro h
        obtain ⟨a, ha⟩ := h
        by_cases h0 : id = 0
        · subst h0
          simp [witnessPlacement]
        · by_cases h1 : id = 1
          · subst h1
            simp [witnessPlacement]
          · rw [heapAt_lookup_other 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase h0 h1] at ha
            simp [witnessBase, Zjson.Semantics.Model.Heap.empty,
              Zjson.Semantics.Model.Heap.lookup] at ha
    · intro id id' a a' hid hid' hne ha ha' i hi j hj
      have hx : id = 0 ∨ id = 1 := by simpa [witnessPlacement] using hid
      have hy : id' = 0 ∨ id' = 1 := by simpa [witnessPlacement] using hid'
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne
      · have hae := hb0 ha rfl
        have ha'e := hb1 ha' rfl
        subst hae
        subst ha'e
        have hi0 : i = 0 := by
          have h1 : i < 1 := by simpa [srcAlloc] using hi
          omega
        have hj0 : j = 0 := by
          have h1 : j < 1 := by simpa [dstAlloc] using hj
          omega
        subst hi0
        subst hj0
        simp [witnessPlacement]
      · have hae := hb1 ha rfl
        have ha'e := hb0 ha' rfl
        subst hae
        subst ha'e
        have hi0 : i = 0 := by
          have h1 : i < 1 := by simpa [dstAlloc] using hi
          omega
        have hj0 : j = 0 := by
          have h1 : j < 1 := by simpa [srcAlloc] using hj
          omega
        subst hi0
        subst hj0
        simp [witnessPlacement]
      · exact absurd rfl hne
    · intro id a hid ha i hi
      have hx : id = 0 ∨ id = 1 := by simpa [witnessPlacement] using hid
      rcases hx with rfl | rfl
      · have hae := hb0 ha rfl
        subst hae
        have hi0 : i = 0 := by
          have h1 : i < 1 := by simpa [srcAlloc] using hi
          omega
        subst hi0
        simp [sumWitnessMem, readByte, srcAlloc, zeroF, witnessPlacement]
      · have hae := hb1 ha rfl
        subst hae
        have hi0 : i = 0 := by
          have h1 : i < 1 := by simpa [dstAlloc] using hi
          omega
        subst hi0
        simp [sumWitnessMem, readByte, dstAlloc, dstInit, dstBytes, witnessDi, witnessG,
          witnessPlacement]
  have hheap : heapAt 0 1 1 1 zeroF witnessG witnessDi 1 (countNZ zeroF 1) witnessBase =
      heapAt 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase := by
    rw [hcount]
    exact heapAt_zero 0 1 1 1 zeroF witnessG witnessDi 0 0 witnessBase (by rfl)
  have hnot : ¬ SumReadable sumWitnessMem (witnessPlacement.base 1) 1 := by
    intro h
    obtain ⟨b, hb⟩ := h 0 (by decide)
    rw [show witnessPlacement.base 1 + 0 = 32 from by simp [witnessPlacement]] at hb
    simp [sumWitnessMem, readByte] at hb
  refine ⟨?_, hcount, hnot⟩
  refine ⟨witnessPlacement, 0, 1, 1, 1, zeroF, witnessG, witnessDi, witnessBase,
    ⟨by decide, by decide, by decide, by decide⟩, by decide, rfl, hplaced0, rfl, ?_, ?_, ?_, ?_,
    dstFrame_refl witnessPlacement 1 1 sumWitnessMem⟩
  · rw [hheap]
    exact hplaced0
  · intro j hj
    rw [hcount] at hj
    omega
  · intro j hkj hjd
    have hj : j = 0 := by
      rw [hcount] at hkj
      omega
    subst hj
    simp [sumWitnessMem, readByte, witnessPlacement, witnessDi, witnessG]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [sumWitnessMem, readByte, witnessPlacement, zeroF]

theorem pack_finished_k_plus_one_unprovable :
    ¬ (∀ (f g : Nat → UInt8) (di : Nat → Bool) (p : Placement)
        (srcId dstId srcLen dstLen : Nat) (v : Value) (mem m : Mem),
        PackFinished (packArgs p srcId dstId srcLen dstLen) mem (some v) m →
        SumReadable m (p.base dstId) (countNZ f srcLen + 1)) := by
  intro H
  obtain ⟨hfin, hcount, hnot⟩ := pack_finished_zero_witness
  have hread := H zeroF witnessG witnessDi witnessPlacement 0 1 1 1
    (scalarTarget (.usize (UInt64.ofNat (countNZ zeroF 1)))) sumWitnessMem sumWitnessMem hfin
  exact hnot (by simpa [hcount] using hread)

#print axioms sumBytesFunction
#print axioms sumRun
#print axioms sumArgs
#print axioms SumReadable
#print axioms sumReturn
#print axioms sumContract
#print axioms packExitArgs
#print axioms zeroF
#print axioms sumWitnessMem
#print axioms packExitArgs_return
#print axioms sum_satisfies
#print axioms sum_witness
#print axioms pack_finished_sum_composes
#print axioms pack_finished_zero_witness
#print axioms pack_finished_k_plus_one_unprovable

end Zjson.Lowering.Pack
