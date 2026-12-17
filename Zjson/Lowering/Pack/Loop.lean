import Zjson.Theory.Source.PackNonzero
import Zjson.Lowering.Rel.State
import LeanLLVM.Memory
import LeanLLVM.Refinement.Relation
import Zjson.Lowering.Pack.Equality
import Zjson.Lowering.Pack.Eval

namespace Zjson.Lowering.Pack

open Zjson.Core (AllocId)
open Zjson.Semantics.Model
open Zjson.Lowering.Rel
open Zjson.Lowering.Emit
open Zjson.Theory.Source
open LeanLLVM
open LeanLLVM.Refinement

/-- The argument list the emitted parameters take: the placed source pointer and
its length, then the placed destination pointer and its length. -/
def packArgs (p : Placement) (srcId dstId srcLen dstLen : Nat) : List Value :=
  [.ptr (p.base srcId), .int 64 (BitVec.ofNat 64 srcLen),
   .ptr (p.base dstId), .int 64 (BitVec.ofNat 64 dstLen)]

/-- Every address outside the destination region reads as in the initial memory. -/
def DstFrame (p : Placement) (dstId dstLen : Nat) (mem mem' : Mem) : Prop :=
  ∀ a, (∀ j, j < dstLen → a ≠ p.base dstId + j) → readByte mem' a = readByte mem a

/-- The memory half of the post: the final heap is the placed canonical heap after
`srcLen` source bytes, and the initial memory is unchanged outside the destination. -/
def PackResult (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem0 m : Mem) : Prop :=
  ∃ k, k = countNZ f srcLen ∧
    Placed (heapAt srcId dstId srcLen dstLen f g di srcLen k base) p m ∧
    DstFrame p dstId dstLen mem0 m

/-- The guarded loop head: the state after `bb1` has selected its phis and tested
the counter, carrying the operand map of every live source local, the placed
canonical heap at `(i, k)`, and the frame from the caller's memory. -/
structure PackHead (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem0 : Mem) (i k : Nat) (grd : Bool) (s : State) : Prop where
  pc : s.pc = if grd then "bb2" else "bb3"
  predecessor : s.pre = some "bb1"
  guard_eq : grd = decide (i < srcLen)
  i_le : i ≤ srcLen
  k_eq : k = countNZ f i
  guard : lookupName s.env "%r2" =
    some (.int 1 (BitVec.ofNat 1 (if i < srcLen then 1 else 0)))
  src_ptr : lookupName s.env "%p0" = some (.ptr (p.base srcId))
  src_len : lookupName s.env "%p0_len" = some (.int 64 (BitVec.ofNat 64 srcLen))
  dst_ptr : lookupName s.env "%p1" = some (.ptr (p.base dstId))
  dst_len : lookupName s.env "%p1_len" = some (.int 64 (BitVec.ofNat 64 dstLen))
  k_reg : lookupName s.env "%r0" = some (.int 64 (BitVec.ofNat 64 k))
  i_reg : lookupName s.env "%r1" = some (.int 64 (BitVec.ofNat 64 i))
  placed : Placed (heapAt srcId dstId srcLen dstLen f g di i k base) p s.mem
  frame : DstFrame p dstId dstLen mem0 s.mem

/-- The source length the budget reads out of an argument list. -/
def argLen (args : List Value) : Nat :=
  match args with
  | [_, .int 64 n, _, _] => n.toNat
  | _ => 0

/-- What the caller promises: the arguments are the placed slices of one canonical
heap at `(0, 0)`, the source and destination lengths are representable, and the
source length keeps every sign-extended index nonnegative. -/
def PackPreState (args : List Value) (mem : Mem) (_next : Nat) : Prop :=
  ∃ (p : Placement) (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc),
    PackPre srcId dstId srcLen dstLen ∧
    srcLen ≤ 2 ^ 63 ∧
    args = packArgs p srcId dstId srcLen dstLen ∧
    Placed (heapAt srcId dstId srcLen dstLen f g di 0 0 base) p mem

/-- What a completed run must guarantee: the returned value is the compaction
count; the final heap is the placed canonical heap at `srcLen` and `countNZ`;
the destination prefix holds the compaction bytes and is initialized; the suffix
keeps the original bytes and initialization; the source bytes are unchanged; and
the caller's memory is unchanged outside the destination. -/
def PackFinished (args : List Value) (mem : Mem) (v : Option Value) (m : Mem) : Prop :=
  ∃ (p : Placement) (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc),
    PackPre srcId dstId srcLen dstLen ∧
    srcLen ≤ 2 ^ 63 ∧
    args = packArgs p srcId dstId srcLen dstLen ∧
    Placed (heapAt srcId dstId srcLen dstLen f g di 0 0 base) p mem ∧
    v = some (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen)))) ∧
    Placed (heapAt srcId dstId srcLen dstLen f g di srcLen (countNZ f srcLen) base) p m ∧
    (∀ j, j < countNZ f srcLen → readByte m (p.base dstId + j) = some (nthNZ f srcLen j)) ∧
    (∀ j, countNZ f srcLen ≤ j → j < dstLen →
      readByte m (p.base dstId + j) = if di j then some (g j) else none) ∧
    (∀ j, j < srcLen → readByte m (p.base srcId + j) = some (f j)) ∧
    DstFrame p dstId dstLen mem m

/-- The contract post: only a defined return carrying a value is admitted. -/
def liftedPackPost (args : List Value) (mem : Mem) (_next : Nat) : Outcome → Prop
  | .ret (some v) m => PackFinished args mem v m
  | _ => False

/-- The memory-aware contract of the emitted body: the budget is the source-variant
step count, the pre is the placed entry state, the post is the compaction result. -/
def liftedPackContract : MemContract where
  budget := fun args _ => 4 * argLen args + 3
  pre := PackPreState
  post := liftedPackPost


def witnessPlacement : Placement := ⟨fun id => if id = 0 then 16 else 32, [0, 1]⟩

def witnessBase : AllocId → Option Alloc := fun id => Heap.empty.lookup id

def witnessF : Nat → UInt8 := fun _ => 42

def witnessG : Nat → UInt8 := fun _ => 0

def witnessDi : Nat → Bool := fun _ => false

def witnessMem : Mem := [(16, 42)]


set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem emittedPack_bb0 :
    emittedPack.findBlock "bb0" = some { name := "bb0", instrs := [], term := .br "bb1" } := by
  rfl

private theorem emittedPack_bb2 :
    emittedPack.findBlock "bb2" = some
      { name := "bb2"
        instrs :=
          [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
           .load "%r4" (.int 8) (.reg "%r3"),
           .icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))]
        term := .condbr (.reg "%r5") "bb4" "bb5" } := by
  rfl

private theorem emittedPack_bb4 :
    emittedPack.findBlock "bb4" = some
      { name := "bb4"
        instrs :=
          [.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0"),
           .store (.int 8) (.reg "%r4") (.reg "%r6"),
           .binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))]
        term := .br "bb6" } := by
  rfl

private theorem emittedPack_bb5 :
    emittedPack.findBlock "bb5" = some { name := "bb5", instrs := [], term := .br "bb6" } := by
  rfl

private theorem emittedPack_bb6 :
    emittedPack.findBlock "bb6" = some
      { name := "bb6"
        instrs :=
          [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
           .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))]
        term := .br "bb1" } := by
  rfl

private theorem emittedPack_bb3 :
    emittedPack.findBlock "bb3" = some
      { name := "bb3", instrs := [], term := .ret (.int 64) (some (.reg "%r0")) } := by
  rfl


theorem emittedPack_bb1 :
    emittedPack.findBlock "bb1" = some
      { name := "bb1"
        instrs :=
          [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")],
           .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")],
           .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")]
        term := .condbr (.reg "%r2") "bb2" "bb3" } := by
  rfl


private theorem runFuel_jump {calls : Calls} {f : Function} {s s' : State}
    (h : step calls f s = .jump s') (n : Nat) :
    runFuel calls (n + 1) f s = runFuel calls n f s' := by
  simp only [runFuel, h]

private theorem runFuel_ret {calls : Calls} {f : Function} {s s' : State} {v : Option Value}
    (h : step calls f s = .ret v s') (n : Nat) :
    runFuel calls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, h]

theorem runFuel_two_jumps {calls : Calls} {f : Function} {s s1 s2 : State}
    (h1 : step calls f s = .jump s1) (h2 : step calls f s1 = .jump s2) (n : Nat) :
    runFuel calls (n + 2) f s = runFuel calls n f s2 := by
  rw [show n + 2 = (n + 1) + 1 from rfl, runFuel_jump h1 (n + 1), runFuel_jump h2 n]

private theorem ofNat_toNat {w n : Nat} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem signExtend64_ofNat {i : Nat} (hi : i < 2 ^ 63) :
    (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat = i := by
  have h : BitVec.signExtend 64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 i := by simp
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ult_guard (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalICmpNat .ult 64 a b = BitVec.ofNat 1 (if a < b then 1 else 0) := by
  simp only [evalICmpNat, evalICmp, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [BitVec.ofBool, h]

private theorem ne_zero_guard (b : UInt8) :
    evalICmpNat .ne 8 b.toNat 0 = BitVec.ofNat 1 (if b = 0 then 0 else 1) := by
  have key : (b.toBitVec = 0#8) ↔ b = 0 := by
    constructor
    · intro h
      exact UInt8.toNat_inj.mp (by simpa using congrArg BitVec.toNat h)
    · intro h
      subst h
      rfl
  by_cases h : b = 0 <;> simp [evalICmpNat, evalICmp, BitVec.ofBool, key, h]

private theorem add_one_ofNat (n : Nat) :
    BitVec.ofNat 64 n + (1 : BitVec 64) = BitVec.ofNat 64 (n + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem natToBytes_byte (b : UInt8) :
    natToBytes (BitVec.ofNat 8 b.toNat).toNat 1 = [b] := by
  simp only [BitVec.toNat_ofNat, natToBytes]
  have h : b.toNat % 2 ^ 8 % 256 = b.toNat := by
    rw [show (2 : Nat) ^ 8 = 256 from by decide, Nat.mod_eq_of_lt b.toNat_lt,
      Nat.mod_eq_of_lt b.toNat_lt]
  rw [h, UInt8.ofNat_toNat]

private theorem bytesToNat_singleton (b : UInt8) : bytesToNat [b] = b.toNat := by
  simp [bytesToNat]

private theorem readBytes_one {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) : readBytes m addr 1 = some [b] := by
  simp [readBytes, h]

private theorem loadValue_byte {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) :
    loadValue m (.int 8) addr = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  simp [loadValue, readBytes_one h, bytesToNat_singleton]

private theorem uint64_toNat (n : Nat) :
    BitVec.ofNat 64 (UInt64.ofNat n).toNat = BitVec.ofNat 64 n := by
  apply BitVec.toNat_inj.1
  simp [BitVec.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_mod]


theorem dstFrame_refl (p : Placement) (dstId dstLen : Nat) (m : Mem) :
    DstFrame p dstId dstLen m m := by
  intro a _
  rfl

private theorem dstFrame_write {p : Placement} {dstId dstLen : Nat} {mem0 mem : Mem}
    {a : Nat} {b : UInt8}
    (hframe : DstFrame p dstId dstLen mem0 mem)
    (hin : ∃ j, j < dstLen ∧ a = p.base dstId + j) :
    DstFrame p dstId dstLen mem0 (writeByte mem a b) := by
  obtain ⟨j, hj, rfl⟩ := hin
  intro x hx
  rw [readByte_writeByte_other mem b (Ne.symm (hx j hj))]
  exact hframe x hx


theorem pack_budget (p : Placement) (srcId dstId srcLen dstLen : Nat) (mem : Mem)
    (h : srcLen < 2 ^ 64) :
    liftedPackContract.budget (packArgs p srcId dstId srcLen dstLen) mem = 4 * srcLen + 3 := by
  simp [liftedPackContract, argLen, packArgs, ofNat_toNat h]


/-! ### Evaluation of the emitted blocks

Each lemma below steps one block from a state whose live operands are named by
hypotheses, and states the state the block's instructions and terminator
produce.  The path theorems compose these instead of unfolding the instruction
lists again. -/

theorem ofNat_ofNat_toNat {w : Nat} (x : BitVec w) : BitVec.ofNat w x.toNat = x := by
  apply BitVec.toNat_inj.1
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem add_one_value (k : Nat) :
    Value.int 64 (BitVec.ofNat 64 (BitVec.ofNat 64 k + BitVec.ofNat 64 1).toNat) =
      Value.int 64 (BitVec.ofNat 64 (k + 1)) := by
  have hs : BitVec.ofNat 64 k + BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) :=
    add_one_ofNat k
  rw [hs, ofNat_ofNat_toNat]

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

private theorem step_bb0 (env : Env) (mem : Mem) (next : Nat) (pre : Option String) :
    step noCalls emittedPack ⟨env, mem, next, "bb0", pre⟩ =
      .jump ⟨env, mem, next, "bb1", some "bb0"⟩ := by
  simp only [step, emittedPack_bb0, denoteCode, denoteRun, State.bindAll]
  exact execTerm_br

private theorem step_bb1_bb0 (env : Env) (mem : Mem) (next : Nat) {srcLen : Nat}
    (hlen : lookupName env "%p0_len" = some (.int 64 (BitVec.ofNat 64 srcLen)))
    (hlen64 : srcLen < 2 ^ 64) :
    step noCalls emittedPack ⟨env, mem, next, "bb1", some "bb0"⟩ =
      .jump ⟨("%r2", .int 1 (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0))) ::
              ("%r1", .int 64 (BitVec.ofNat 64 0)) ::
              ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env,
            mem, next,
            (if decide (0 < srcLen) then "bb2" else "bb3"), some "bb1"⟩ := by
  have hphi1 : phiSelect ⟨env, mem, next, "bb1", some "bb0"⟩
      [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")] =
      some (.int 64 (BitVec.ofNat 64 0)) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue]
  have hphi2 : phiSelect ⟨env, mem, next, "bb1", some "bb0"⟩
      [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")] =
      some (.int 64 (BitVec.ofNat 64 0)) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue]
  have h1 : evalOperand ⟨("%r1", .int 64 (BitVec.ofNat 64 0)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.reg "%r1") = some (.int 64 (BitVec.ofNat 64 0)) := by
    simp [evalOperand, lookupName]
  have hlen' : lookupName (("%r1", .int 64 (BitVec.ofNat 64 0)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env) "%p0_len" =
      some (.int 64 (BitVec.ofNat 64 srcLen)) := by
    simp [lookupName, hlen]
  have h2 : evalOperand ⟨("%r1", .int 64 (BitVec.ofNat 64 0)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.reg "%p0_len") = some (.int 64 (BitVec.ofNat 64 srcLen)) := evalOperand_reg_of hlen'
  have h1n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 0)) = some 0 := by
    simp [Value.intToNat, ofNat_toNat (show 0 < 2 ^ 64 by decide)]
  have h2n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 srcLen)) = some srcLen := by
    simp [Value.intToNat, ofNat_toNat hlen64]
  have hg : evalICmpNat .ult 64 0 srcLen = BitVec.ofNat 1 (if 0 < srcLen then 1 else 0) :=
    ult_guard 0 srcLen (by decide) hlen64
  have hicmp : evalInstr noCalls ⟨("%r1", .int 64 (BitVec.ofNat 64 0)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")) =
      some ⟨("%r2", .int 1 (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0))) ::
        ("%r1", .int 64 (BitVec.ofNat 64 0)) ::
        ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩ := by
    simp only [evalInstr, h1, h2, h1n, h2n, hg, State.bind]
  have hcode : denoteCode noCalls
      [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")],
       .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")],
       .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")]
      ⟨env, mem, next, "bb1", some "bb0"⟩ =
      some ⟨("%r2", .int 1 (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0))) ::
        ("%r1", .int 64 (BitVec.ofNat 64 0)) ::
        ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, State.bind, hphi1, hphi2, hicmp,
      List.nil_append, List.singleton_append, List.append_assoc]
  have hbit : evalOperand ⟨("%r2", .int 1 (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0))) ::
        ("%r1", .int 64 (BitVec.ofNat 64 0)) ::
        ("%r0", .int 64 (BitVec.ofNat 64 0)) :: env, mem, next, "bb1", some "bb0"⟩
      (.reg "%r2") = some (.int 1 (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0))) := by
    simp [evalOperand, lookupName]
  simp only [step, emittedPack_bb1, hcode]
  by_cases h : 0 < srcLen
  · have hb : (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0)) = (1 : BitVec 1) := by
      rw [if_pos h]; rfl
    have hpc : (if decide (0 < srcLen) then "bb2" else "bb3") = "bb2" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_tag hbit hb
  · have hb : (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0)) = (0 : BitVec 1) := by
      rw [if_neg h]; rfl
    have hpc : (if decide (0 < srcLen) then "bb2" else "bb3") = "bb3" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_untag hbit hb

private theorem step_bb2_store (env : Env) (mem : Mem) (next : Nat) (pre : Option String)
    {srcId : Nat} {p : Placement} {f : Nat → UInt8} {i : Nat}
    (hp0 : lookupName env "%p0" = some (.ptr (p.base srcId)))
    (hr1 : lookupName env "%r1" = some (.int 64 (BitVec.ofNat 64 i)))
    (hread : readByte mem (p.base srcId + i) = some (f i))
    (hi : i < 2 ^ 63) (hb : f i ≠ 0) :
    step noCalls emittedPack ⟨env, mem, next, "bb2", pre⟩ =
      .jump ⟨("%r5", .int 1 (BitVec.ofNat 1 1)) ::
              ("%r4", .int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", .ptr (p.base srcId + i)) :: env,
            mem, next, "bb4", some "bb2"⟩ := by
  have hb0 : evalOperand ⟨env, mem, next, "bb2", pre⟩ (.reg "%p0") =
      some (.ptr (p.base srcId)) := evalOperand_reg_of hp0
  have hb1 : evalOperand ⟨env, mem, next, "bb2", pre⟩ (.reg "%r1") =
      some (.int 64 (BitVec.ofNat 64 i)) := evalOperand_reg_of hr1
  have hs : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat = i := signExtend64_ofNat hi
  have hpos : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat < 2 ^ 63 := by rw [hs]; exact hi
  have hgep : evalInstr noCalls ⟨env, mem, next, "bb2", pre⟩
      (.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1")) =
      some (State.bind ⟨env, mem, next, "bb2", pre⟩ "%r3" (.ptr (p.base srcId + i))) := by
    rw [evalInstr_gep_i8 hb0 hb1 hpos, hs]
  have hload : evalInstr noCalls
      ⟨("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
      (.load "%r4" (.int 8) (.reg "%r3")) =
      some ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩ := by
    have hp : evalOperand ⟨("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
        (.reg "%r3") = some (.ptr (p.base srcId + i)) := by
      simp [evalOperand, lookupName]
    simp only [evalInstr, hp, loadValue_byte hread, State.bind]
  have hicmp : evalInstr noCalls
      ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
      (.icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))) =
      some ⟨("%r5", Value.int 1 (BitVec.ofNat 1 1)) ::
        ("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩ := by
    have h4 : evalOperand ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
        (.reg "%r4") = some (.int 8 (BitVec.ofNat 8 (f i).toNat)) := by
      simp [evalOperand, lookupName]
    have hv : evalOperand ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
        (.imm (.int 8 0)) = some (.int 8 0) := rfl
    have h4n : Value.intToNat 8 (.int 8 (BitVec.ofNat 8 (f i).toNat)) = some (f i).toNat := by
      simp [Value.intToNat, ofNat_toNat (f i).toNat_lt]
    have h0n : Value.intToNat 8 (.int 8 0) = some 0 := by
      simp [Value.intToNat]
    have hz : evalICmpNat .ne 8 (f i).toNat 0 =
        BitVec.ofNat 1 (if f i = 0 then 0 else 1) := ne_zero_guard (f i)
    rw [if_neg hb] at hz
    simp only [evalInstr, h4, hv, h4n, h0n, hz, State.bind]
  have hcode : denoteCode noCalls
      [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
       .load "%r4" (.int 8) (.reg "%r3"),
       .icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))]
      ⟨env, mem, next, "bb2", pre⟩ =
      some ⟨("%r5", .int 1 (BitVec.ofNat 1 1)) ::
              ("%r4", .int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", .ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, hgep, hload, hicmp, State.bind]
  have h5 : evalOperand ⟨("%r5", .int 1 (BitVec.ofNat 1 1)) ::
              ("%r4", .int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", .ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%r5") = some (.int 1 (BitVec.ofNat 1 1)) := by
    simp [evalOperand, lookupName]
  simp only [step, emittedPack_bb2, hcode]
  exact execTerm_condbr_tag h5 rfl

private theorem step_bb2_skip (env : Env) (mem : Mem) (next : Nat) (pre : Option String)
    {srcId : Nat} {p : Placement} {f : Nat → UInt8} {i : Nat}
    (hp0 : lookupName env "%p0" = some (.ptr (p.base srcId)))
    (hr1 : lookupName env "%r1" = some (.int 64 (BitVec.ofNat 64 i)))
    (hread : readByte mem (p.base srcId + i) = some (f i))
    (hi : i < 2 ^ 63) (hb : f i = 0) :
    step noCalls emittedPack ⟨env, mem, next, "bb2", pre⟩ =
      .jump ⟨("%r5", .int 1 (BitVec.ofNat 1 0)) ::
              ("%r4", .int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", .ptr (p.base srcId + i)) :: env,
            mem, next, "bb5", some "bb2"⟩ := by
  have hb0 : evalOperand ⟨env, mem, next, "bb2", pre⟩ (.reg "%p0") =
      some (.ptr (p.base srcId)) := evalOperand_reg_of hp0
  have hb1 : evalOperand ⟨env, mem, next, "bb2", pre⟩ (.reg "%r1") =
      some (.int 64 (BitVec.ofNat 64 i)) := evalOperand_reg_of hr1
  have hs : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat = i := signExtend64_ofNat hi
  have hpos : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat < 2 ^ 63 := by rw [hs]; exact hi
  have hgep : evalInstr noCalls ⟨env, mem, next, "bb2", pre⟩
      (.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1")) =
      some (State.bind ⟨env, mem, next, "bb2", pre⟩ "%r3" (.ptr (p.base srcId + i))) := by
    rw [evalInstr_gep_i8 hb0 hb1 hpos, hs]
  have hload : evalInstr noCalls
      ⟨("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
      (.load "%r4" (.int 8) (.reg "%r3")) =
      some ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩ := by
    have hp : evalOperand ⟨("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
        (.reg "%r3") = some (.ptr (p.base srcId + i)) := by
      simp [evalOperand, lookupName]
    simp only [evalInstr, hp, loadValue_byte hread, State.bind]
  have hicmp : evalInstr noCalls
      ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
      (.icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))) =
      some ⟨("%r5", Value.int 1 (BitVec.ofNat 1 0)) ::
        ("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩ := by
    have h4 : evalOperand ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
        (.reg "%r4") = some (.int 8 (BitVec.ofNat 8 (f i).toNat)) := by
      simp [evalOperand, lookupName]
    have hv : evalOperand ⟨("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
        ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
        (.imm (.int 8 0)) = some (.int 8 0) := rfl
    have h4n : Value.intToNat 8 (.int 8 (BitVec.ofNat 8 (f i).toNat)) = some (f i).toNat := by
      simp [Value.intToNat, ofNat_toNat (f i).toNat_lt]
    have h0n : Value.intToNat 8 (.int 8 0) = some 0 := by
      simp [Value.intToNat]
    have hz : evalICmpNat .ne 8 (f i).toNat 0 =
        BitVec.ofNat 1 (if f i = 0 then 0 else 1) := ne_zero_guard (f i)
    rw [if_pos hb] at hz
    simp only [evalInstr, h4, hv, h4n, h0n, hz, State.bind]
  have hcode : denoteCode noCalls
      [.gep "%r3" (.int 8) (.reg "%p0") (.reg "%r1"),
       .load "%r4" (.int 8) (.reg "%r3"),
       .icmp "%r5" .ne 8 (.reg "%r4") (.imm (.int 8 0))]
      ⟨env, mem, next, "bb2", pre⟩ =
      some ⟨("%r5", .int 1 (BitVec.ofNat 1 0)) ::
              ("%r4", .int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", .ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, hgep, hload, hicmp, State.bind]
  have h5 : evalOperand ⟨("%r5", .int 1 (BitVec.ofNat 1 0)) ::
              ("%r4", .int 8 (BitVec.ofNat 8 (f i).toNat)) ::
              ("%r3", .ptr (p.base srcId + i)) :: env, mem, next, "bb2", pre⟩
      (.reg "%r5") = some (.int 1 (BitVec.ofNat 1 0)) := by
    simp [evalOperand, lookupName]
  simp only [step, emittedPack_bb2, hcode]
  exact execTerm_condbr_untag h5 rfl

private theorem step_bb4 (env : Env) (mem : Mem) (next : Nat) (pre : Option String)
    {dstId : Nat} {p : Placement} {k : Nat} {b : UInt8}
    (hp1 : lookupName env "%p1" = some (.ptr (p.base dstId)))
    (hr0 : lookupName env "%r0" = some (.int 64 (BitVec.ofNat 64 k)))
    (hr4 : lookupName env "%r4" = some (.int 8 (BitVec.ofNat 8 b.toNat)))
    (hk : k < 2 ^ 63) :
    step noCalls emittedPack ⟨env, mem, next, "bb4", pre⟩ =
      .jump ⟨("%r7", .int 64 (BitVec.ofNat 64 (k + 1))) ::
              ("%r6", .ptr (p.base dstId + k)) ::
              env, writeByte mem (p.base dstId + k) b, next, "bb6", some "bb4"⟩ := by
  have hb1 : evalOperand ⟨env, mem, next, "bb4", pre⟩ (.reg "%p1") =
      some (.ptr (p.base dstId)) := evalOperand_reg_of hp1
  have hb0 : evalOperand ⟨env, mem, next, "bb4", pre⟩ (.reg "%r0") =
      some (.int 64 (BitVec.ofNat 64 k)) := evalOperand_reg_of hr0
  have hs : (BitVec.signExtend 64 (BitVec.ofNat 64 k)).toNat = k := signExtend64_ofNat hk
  have hpos : (BitVec.signExtend 64 (BitVec.ofNat 64 k)).toNat < 2 ^ 63 := by rw [hs]; exact hk
  have hgep : evalInstr noCalls ⟨env, mem, next, "bb4", pre⟩
      (.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0")) =
      some (State.bind ⟨env, mem, next, "bb4", pre⟩ "%r6" (.ptr (p.base dstId + k))) := by
    rw [evalInstr_gep_i8 hb1 hb0 hpos, hs]
  have h4 : evalOperand ⟨("%r6", Value.ptr (p.base dstId + k)) :: env, mem, next, "bb4", pre⟩
      (.reg "%r4") = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
    simp [evalOperand, lookupName, hr4]
  have hstore : evalInstr noCalls
      ⟨("%r6", Value.ptr (p.base dstId + k)) :: env, mem, next, "bb4", pre⟩
      (.store (.int 8) (.reg "%r4") (.reg "%r6")) =
      some ⟨("%r6", .ptr (p.base dstId + k)) :: env,
        writeByte mem (p.base dstId + k) b, next, "bb4", pre⟩ := by
    have hp : evalOperand ⟨("%r6", Value.ptr (p.base dstId + k)) :: env, mem, next, "bb4", pre⟩
        (.reg "%r6") = some (.ptr (p.base dstId + k)) := by
      simp [evalOperand, lookupName]
    simp only [evalInstr, h4, hp, storeValue, State.bind, ite_true]
    rw [show (8 + 7) / 8 = 1 from rfl, natToBytes_byte]
    rfl
  have hadd : evalInstr noCalls
      ⟨("%r6", .ptr (p.base dstId + k)) :: env, writeByte mem (p.base dstId + k) b,
        next, "bb4", pre⟩
      (.binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))) =
      some ⟨("%r7", .int 64 (BitVec.ofNat 64 (k + 1))) ::
              ("%r6", .ptr (p.base dstId + k)) :: env,
            writeByte mem (p.base dstId + k) b, next, "bb4", pre⟩ := by
    have h0 : evalOperand ⟨("%r6", .ptr (p.base dstId + k)) :: env,
        writeByte mem (p.base dstId + k) b, next, "bb4", pre⟩
        (.reg "%r0") = some (.int 64 (BitVec.ofNat 64 k)) := by
      simp [evalOperand, State.bind, lookupName, hr0]
    have h0n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 k)) = some k := by
      simp [Value.intToNat, ofNat_toNat (show k < 2 ^ 64 by omega)]
    have hv : evalOperand ⟨("%r6", Value.ptr (p.base dstId + k)) :: env,
        writeByte mem (p.base dstId + k) b, next, "bb4", pre⟩
        (.imm (.int 64 1)) = some (.int 64 1) := rfl
    have h1n : Value.intToNat 64 (.int 64 1) = some 1 := by
      simp [Value.intToNat]
    simp only [evalInstr, h0, hv, h0n, h1n, evalBinopNat, evalBinop, Option.map_some,
      State.bind, add_one_value]
  have hcode : denoteCode noCalls
      [.gep "%r6" (.int 8) (.reg "%p1") (.reg "%r0"),
       .store (.int 8) (.reg "%r4") (.reg "%r6"),
       .binop "%r7" .add 64 (.reg "%r0") (.imm (.int 64 1))]
      ⟨env, mem, next, "bb4", pre⟩ =
      some ⟨("%r7", .int 64 (BitVec.ofNat 64 (k + 1))) ::
              ("%r6", .ptr (p.base dstId + k)) :: env,
            writeByte mem (p.base dstId + k) b, next, "bb4", pre⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, hgep, hstore, hadd, State.bind]
  simp only [step, emittedPack_bb4, hcode]
  exact execTerm_br

private theorem step_bb5 (env : Env) (mem : Mem) (next : Nat) (pre : Option String) :
    step noCalls emittedPack ⟨env, mem, next, "bb5", pre⟩ =
      .jump ⟨env, mem, next, "bb6", some "bb5"⟩ := by
  simp only [step, emittedPack_bb5, denoteCode, denoteRun, State.bindAll]
  exact execTerm_br

private theorem step_bb6_store (env : Env) (mem : Mem) (next : Nat)
    {k i : Nat}
    (hr7 : lookupName env "%r7" = some (.int 64 (BitVec.ofNat 64 k)))
    (hr1 : lookupName env "%r1" = some (.int 64 (BitVec.ofNat 64 i)))
    (hi : i < 2 ^ 64) :
    step noCalls emittedPack ⟨env, mem, next, "bb6", some "bb4"⟩ =
      .jump ⟨("%r9", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%r8", .int 64 (BitVec.ofNat 64 k)) ::
              env, mem, next, "bb1", some "bb6"⟩ := by
  have hop : evalOperand ⟨env, mem, next, "bb6", some "bb4"⟩ (.reg "%r7") =
      some (.int 64 (BitVec.ofNat 64 k)) := evalOperand_reg_of hr7
  have hphi : phiSelect ⟨env, mem, next, "bb6", some "bb4"⟩
      [("bb4", .reg "%r7"), ("bb5", .reg "%r0")] = some (.int 64 (BitVec.ofNat 64 k)) := by
    have hinc : phiIncoming "bb4" [("bb4", .reg "%r7"), ("bb5", .reg "%r0")] = some (.reg "%r7") := rfl
    exact phiSelect_eq rfl hinc hop
  have h1 : evalOperand ⟨("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
      mem, next, "bb6", some "bb4"⟩ (.reg "%r1") =
      some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [evalOperand, lookupName, hr1]
  have h1n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 i)) = some i := by
    simp [Value.intToNat, ofNat_toNat hi]
  have hv : evalOperand ⟨("%r8", Value.int 64 (BitVec.ofNat 64 k)) :: env,
      mem, next, "bb6", some "bb4"⟩ (.imm (.int 64 1)) = some (.int 64 1) := rfl
  have hb1n : Value.intToNat 64 (.int 64 1) = some 1 := by
    simp [Value.intToNat]
  have hbin : evalInstr noCalls ⟨("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
      mem, next, "bb6", some "bb4"⟩
      (.binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))) =
      some ⟨("%r9", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
            mem, next, "bb6", some "bb4"⟩ := by
    simp only [evalInstr, h1, hv, h1n, hb1n, evalBinopNat, evalBinop, Option.map_some,
      State.bind, add_one_value]
  have hcode : denoteCode noCalls
      [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
       .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))]
      ⟨env, mem, next, "bb6", some "bb4"⟩ =
      some ⟨("%r9", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
            mem, next, "bb6", some "bb4"⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, State.bind, hphi, hbin,
      List.nil_append, List.singleton_append]
  simp only [step, emittedPack_bb6, hcode]
  exact execTerm_br

private theorem step_bb6_skip (env : Env) (mem : Mem) (next : Nat)
    {k i : Nat}
    (hr0 : lookupName env "%r0" = some (.int 64 (BitVec.ofNat 64 k)))
    (hr1 : lookupName env "%r1" = some (.int 64 (BitVec.ofNat 64 i)))
    (hi : i < 2 ^ 64) :
    step noCalls emittedPack ⟨env, mem, next, "bb6", some "bb5"⟩ =
      .jump ⟨("%r9", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%r8", .int 64 (BitVec.ofNat 64 k)) ::
              env, mem, next, "bb1", some "bb6"⟩ := by
  have hop : evalOperand ⟨env, mem, next, "bb6", some "bb5"⟩ (.reg "%r0") =
      some (.int 64 (BitVec.ofNat 64 k)) := evalOperand_reg_of hr0
  have hphi : phiSelect ⟨env, mem, next, "bb6", some "bb5"⟩
      [("bb4", .reg "%r7"), ("bb5", .reg "%r0")] = some (.int 64 (BitVec.ofNat 64 k)) := by
    have hinc : phiIncoming "bb5" [("bb4", .reg "%r7"), ("bb5", .reg "%r0")] = some (.reg "%r0") := rfl
    exact phiSelect_eq rfl hinc hop
  have h1 : evalOperand ⟨("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
      mem, next, "bb6", some "bb5"⟩ (.reg "%r1") =
      some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [evalOperand, lookupName, hr1]
  have h1n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 i)) = some i := by
    simp [Value.intToNat, ofNat_toNat hi]
  have hv : evalOperand ⟨("%r8", Value.int 64 (BitVec.ofNat 64 k)) :: env,
      mem, next, "bb6", some "bb5"⟩ (.imm (.int 64 1)) = some (.int 64 1) := rfl
  have hb1n : Value.intToNat 64 (.int 64 1) = some 1 := by
    simp [Value.intToNat]
  have hbin : evalInstr noCalls ⟨("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
      mem, next, "bb6", some "bb5"⟩
      (.binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))) =
      some ⟨("%r9", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
            mem, next, "bb6", some "bb5"⟩ := by
    simp only [evalInstr, h1, hv, h1n, hb1n, evalBinopNat, evalBinop, Option.map_some,
      State.bind, add_one_value]
  have hcode : denoteCode noCalls
      [.phi "%r8" (.int 64) [("bb4", .reg "%r7"), ("bb5", .reg "%r0")],
       .binop "%r9" .add 64 (.reg "%r1") (.imm (.int 64 1))]
      ⟨env, mem, next, "bb6", some "bb5"⟩ =
      some ⟨("%r9", .int 64 (BitVec.ofNat 64 (i + 1))) ::
              ("%r8", .int 64 (BitVec.ofNat 64 k)) :: env,
            mem, next, "bb6", some "bb5"⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, State.bind, hphi, hbin,
      List.nil_append, List.singleton_append]
  simp only [step, emittedPack_bb6, hcode]
  exact execTerm_br

private theorem step_bb1_bb6 (env : Env) (mem : Mem) (next : Nat)
    {k i srcLen : Nat}
    (hr8 : lookupName env "%r8" = some (.int 64 (BitVec.ofNat 64 k)))
    (hr9 : lookupName env "%r9" = some (.int 64 (BitVec.ofNat 64 i)))
    (hlen : lookupName env "%p0_len" = some (.int 64 (BitVec.ofNat 64 srcLen)))
    (hi64 : i < 2 ^ 64) (hlen64 : srcLen < 2 ^ 64) :
    step noCalls emittedPack ⟨env, mem, next, "bb1", some "bb6"⟩ =
      .jump ⟨("%r2", .int 1 (BitVec.ofNat 1 (if i < srcLen then 1 else 0))) ::
              ("%r1", .int 64 (BitVec.ofNat 64 i)) ::
              ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env,
            mem, next,
            (if decide (i < srcLen) then "bb2" else "bb3"), some "bb1"⟩ := by
  have hphi1 : phiSelect ⟨env, mem, next, "bb1", some "bb6"⟩
      [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")] = some (.int 64 (BitVec.ofNat 64 k)) := by
    have hop : evalOperand ⟨env, mem, next, "bb1", some "bb6"⟩ (.reg "%r8") =
        some (.int 64 (BitVec.ofNat 64 k)) := evalOperand_reg_of hr8
    have hinc : phiIncoming "bb6" [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")] =
        some (.reg "%r8") := rfl
    exact phiSelect_eq rfl hinc hop
  have hphi2 : phiSelect ⟨env, mem, next, "bb1", some "bb6"⟩
      [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")] = some (.int 64 (BitVec.ofNat 64 i)) := by
    have hop : evalOperand ⟨env, mem, next, "bb1", some "bb6"⟩ (.reg "%r9") =
        some (.int 64 (BitVec.ofNat 64 i)) := evalOperand_reg_of hr9
    have hinc : phiIncoming "bb6" [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")] =
        some (.reg "%r9") := rfl
    exact phiSelect_eq rfl hinc hop
  have h1 : evalOperand ⟨("%r1", .int 64 (BitVec.ofNat 64 i)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env, mem, next, "bb1", some "bb6"⟩
      (.reg "%r1") = some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [evalOperand, lookupName]
  have hlen' : lookupName (("%r1", .int 64 (BitVec.ofNat 64 i)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env) "%p0_len" =
      some (.int 64 (BitVec.ofNat 64 srcLen)) := by
    simp [lookupName, hlen]
  have h2 : evalOperand ⟨("%r1", .int 64 (BitVec.ofNat 64 i)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env, mem, next, "bb1", some "bb6"⟩
      (.reg "%p0_len") = some (.int 64 (BitVec.ofNat 64 srcLen)) := evalOperand_reg_of hlen'
  have h1n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 i)) = some i := by
    simp [Value.intToNat, ofNat_toNat hi64]
  have h2n : Value.intToNat 64 (.int 64 (BitVec.ofNat 64 srcLen)) = some srcLen := by
    simp [Value.intToNat, ofNat_toNat hlen64]
  have hg : evalICmpNat .ult 64 i srcLen = BitVec.ofNat 1 (if i < srcLen then 1 else 0) :=
    ult_guard i srcLen hi64 hlen64
  have hicmp : evalInstr noCalls ⟨("%r1", .int 64 (BitVec.ofNat 64 i)) ::
      ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env, mem, next, "bb1", some "bb6"⟩
      (.icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")) =
      some ⟨("%r2", .int 1 (BitVec.ofNat 1 (if i < srcLen then 1 else 0))) ::
        ("%r1", .int 64 (BitVec.ofNat 64 i)) ::
        ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env, mem, next, "bb1", some "bb6"⟩ := by
    simp only [evalInstr, h1, h2, h1n, h2n, hg, State.bind]
  have hcode : denoteCode noCalls
      [.phi "%r0" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r8")],
       .phi "%r1" (.int 64) [("bb0", .imm (.int 64 0)), ("bb6", .reg "%r9")],
       .icmp "%r2" .ult 64 (.reg "%r1") (.reg "%p0_len")]
      ⟨env, mem, next, "bb1", some "bb6"⟩ =
      some ⟨("%r2", .int 1 (BitVec.ofNat 1 (if i < srcLen then 1 else 0))) ::
        ("%r1", .int 64 (BitVec.ofNat 64 i)) ::
        ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env, mem, next, "bb1", some "bb6"⟩ := by
    simp only [denoteCode, denoteRun, State.bindAll, State.bind, hphi1, hphi2, hicmp,
      List.nil_append, List.singleton_append, List.append_assoc]
  have hbit : evalOperand ⟨("%r2", .int 1 (BitVec.ofNat 1 (if i < srcLen then 1 else 0))) ::
        ("%r1", .int 64 (BitVec.ofNat 64 i)) ::
        ("%r0", .int 64 (BitVec.ofNat 64 k)) :: env, mem, next, "bb1", some "bb6"⟩
      (.reg "%r2") = some (.int 1 (BitVec.ofNat 1 (if i < srcLen then 1 else 0))) := by
    simp [evalOperand, lookupName]
  simp only [step, emittedPack_bb1, hcode]
  by_cases h : i < srcLen
  · have hb : (BitVec.ofNat 1 (if i < srcLen then 1 else 0)) = (1 : BitVec 1) := by
      rw [if_pos h]; rfl
    have hpc : (if decide (i < srcLen) then "bb2" else "bb3") = "bb2" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_tag hbit hb
  · have hb : (BitVec.ofNat 1 (if i < srcLen then 1 else 0)) = (0 : BitVec 1) := by
      rw [if_neg h]; rfl
    have hpc : (if decide (i < srcLen) then "bb2" else "bb3") = "bb3" := by simp [h]
    rw [hpc]
    exact execTerm_condbr_untag hbit hb

private theorem step_bb3 (env : Env) (mem : Mem) (next : Nat) (pre : Option String)
    {v : Value}
    (hr0 : evalOperand ⟨env, mem, next, "bb3", pre⟩ (.reg "%r0") = some v) :
    step noCalls emittedPack ⟨env, mem, next, "bb3", pre⟩ =
      .ret (some v) ⟨env, mem, next, "bb3", pre⟩ := by
  simp only [step, emittedPack_bb3, denoteCode, denoteRun, State.bindAll]
  exact execTerm_ret_int64 hr0


theorem pack_preheader (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem : Mem) (next : Nat)
    (hpre : PackPre srcId dstId srcLen dstLen) (hfit : srcLen ≤ 2 ^ 63)
    (hpl : Placed (heapAt srcId dstId srcLen dstLen f g di 0 0 base) p mem) :
    ∃ s1 s2 : State,
      step noCalls emittedPack
          (EntryState emittedPack (packArgs p srcId dstId srcLen dstLen) mem next) = .jump s1 ∧
      step noCalls emittedPack s1 = .jump s2 ∧
      s1.pc = "bb1" ∧ s1.pre = some "bb0" ∧ s1.mem = mem ∧
      PackHead p srcId dstId srcLen dstLen f g di base mem 0 0 (decide (0 < srcLen)) s2 ∧
      lookupName s2.env "%p0" = some (.ptr (p.base srcId)) ∧
      lookupName s2.env "%p0_len" = some (.int 64 (BitVec.ofNat 64 srcLen)) ∧
      lookupName s2.env "%p1" = some (.ptr (p.base dstId)) ∧
      lookupName s2.env "%p1_len" = some (.int 64 (BitVec.ofNat 64 dstLen)) ∧
      lookupName s2.env "%r0" = some (.int 64 (BitVec.ofNat 64 0)) ∧
      lookupName s2.env "%r1" = some (.int 64 (BitVec.ofNat 64 0)) := by
  have hstate : EntryState emittedPack (packArgs p srcId dstId srcLen dstLen) mem next =
      ⟨[("%p0", Value.ptr (p.base srcId)),
        ("%p0_len", Value.int 64 (BitVec.ofNat 64 srcLen)),
        ("%p1", Value.ptr (p.base dstId)),
        ("%p1_len", Value.int 64 (BitVec.ofNat 64 dstLen))], mem, next, "bb0", none⟩ := rfl
  rw [hstate]
  have hlen : lookupName [("%p0", Value.ptr (p.base srcId)),
      ("%p0_len", Value.int 64 (BitVec.ofNat 64 srcLen)),
      ("%p1", Value.ptr (p.base dstId)),
      ("%p1_len", Value.int 64 (BitVec.ofNat 64 dstLen))] "%p0_len" =
      some (.int 64 (BitVec.ofNat 64 srcLen)) := by simp [lookupName]
  refine ⟨⟨[("%p0", Value.ptr (p.base srcId)),
        ("%p0_len", Value.int 64 (BitVec.ofNat 64 srcLen)),
        ("%p1", Value.ptr (p.base dstId)),
        ("%p1_len", Value.int 64 (BitVec.ofNat 64 dstLen))], mem, next, "bb1", some "bb0"⟩,
      ⟨("%r2", Value.int 1 (BitVec.ofNat 1 (if 0 < srcLen then 1 else 0))) ::
        ("%r1", Value.int 64 (BitVec.ofNat 64 0)) ::
        ("%r0", Value.int 64 (BitVec.ofNat 64 0)) ::
        [("%p0", Value.ptr (p.base srcId)),
         ("%p0_len", Value.int 64 (BitVec.ofNat 64 srcLen)),
         ("%p1", Value.ptr (p.base dstId)),
         ("%p1_len", Value.int 64 (BitVec.ofNat 64 dstLen))],
        mem, next, (if decide (0 < srcLen) then "bb2" else "bb3"), some "bb1"⟩,
      step_bb0 _ mem next none, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact step_bb1_bb0 _ mem next hlen hpre.srcLenLt
  · refine ⟨rfl, rfl, rfl, Nat.zero_le srcLen, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lookupName]
    · simp [lookupName]
    · simp [lookupName]
    · simp [lookupName]
    · simp [lookupName]
    · simp [lookupName]
    · simp [lookupName]
    · exact hpl
    · exact dstFrame_refl p dstId dstLen mem
  · simp [lookupName]
  · simp [lookupName]
  · simp [lookupName]
  · simp [lookupName]
  · simp [lookupName]
  · simp [lookupName]


theorem pack_iter_store (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem0 : Mem) (i k : Nat) (s : State)
    (hpre : PackPre srcId dstId srcLen dstLen) (hfit : srcLen ≤ 2 ^ 63)
    (hhead : PackHead p srcId dstId srcLen dstLen f g di base mem0 i k true s)
    (hb : f i ≠ 0) :
    ∃ s1 s2 s3 s4 : State,
      step noCalls emittedPack s = .jump s1 ∧
      step noCalls emittedPack s1 = .jump s2 ∧
      step noCalls emittedPack s2 = .jump s3 ∧
      step noCalls emittedPack s3 = .jump s4 ∧
      s1.pc = "bb4" ∧ s1.pre = some "bb2" ∧ s1.mem = s.mem ∧ s1.next = s.next ∧
      lookupName s1.env "%r3" = some (.ptr (p.base srcId + i)) ∧
      lookupName s1.env "%r4" = some (.int 8 (BitVec.ofNat 8 (f i).toNat)) ∧
      lookupName s1.env "%r5" = some (.int 1 (BitVec.ofNat 1 1)) ∧
      s2.pc = "bb6" ∧ s2.pre = some "bb4" ∧ s2.next = s.next ∧
      s2.mem = writeByte s.mem (p.base dstId + k) (f i) ∧
      lookupName s2.env "%r6" = some (.ptr (p.base dstId + k)) ∧
      lookupName s2.env "%r7" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      s3.pc = "bb1" ∧ s3.pre = some "bb6" ∧ s3.next = s.next ∧ s3.mem = s2.mem ∧
      lookupName s3.env "%r8" = some (.int 64 (BitVec.ofNat 64 (k + 1))) ∧
      lookupName s3.env "%r9" = some (.int 64 (BitVec.ofNat 64 (i + 1))) ∧
      PackHead p srcId dstId srcLen dstLen f g di base mem0 (i + 1) (k + 1)
        (decide (i + 1 < srcLen)) s4 := by
  obtain ⟨env, mem, next, pc, pre⟩ := s
  have hpc : pc = "bb2" := by simpa using hhead.pc
  subst hpc
  have hlt : i < srcLen := of_decide_eq_true (by simpa using hhead.guard_eq.symm)
  have hcap : srcLen ≤ dstLen := hpre.capacity
  have hkeq : k = countNZ f i := hhead.k_eq
  have hcl : countNZ f i ≤ i := countNZ_le f i
  have hi63 : i < 2 ^ 63 := by omega
  have hklt : k < dstLen := by omega
  have hk63 : k < 2 ^ 63 := by omega
  have hread : readByte mem (p.base srcId + i) = some (f i) :=
    hhead.placed.read (heapAt_lookup_src srcId dstId srcLen dstLen f g di i k base)
      (by simpa [srcAlloc] using hlt) (by simp [srcAlloc, hlt])
  let s1 : State := ⟨("%r5", Value.int 1 (BitVec.ofNat 1 1)) ::
      ("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
      ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb4", some "bb2"⟩
  let s2 : State := ⟨("%r7", Value.int 64 (BitVec.ofNat 64 (k + 1))) ::
      ("%r6", Value.ptr (p.base dstId + k)) :: s1.env,
      writeByte mem (p.base dstId + k) (f i), next, "bb6", some "bb4"⟩
  let s3 : State := ⟨("%r9", Value.int 64 (BitVec.ofNat 64 (i + 1))) ::
      ("%r8", Value.int 64 (BitVec.ofNat 64 (k + 1))) :: s2.env,
      s2.mem, next, "bb1", some "bb6"⟩
  let s4 : State := ⟨("%r2", Value.int 1 (BitVec.ofNat 1 (if i + 1 < srcLen then 1 else 0))) ::
      ("%r1", Value.int 64 (BitVec.ofNat 64 (i + 1))) ::
      ("%r0", Value.int 64 (BitVec.ofNat 64 (k + 1))) :: s3.env,
      s3.mem, next, (if decide (i + 1 < srcLen) then "bb2" else "bb3"), some "bb1"⟩
  have h1 : step noCalls emittedPack ⟨env, mem, next, "bb2", pre⟩ = .jump s1 :=
    step_bb2_store env mem next pre hhead.src_ptr hhead.i_reg hread hi63 hb
  have hp1 : lookupName s1.env "%p1" = some (.ptr (p.base dstId)) := by
    simp [s1, lookupName, hhead.dst_ptr]
  have hr0 : lookupName s1.env "%r0" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp [s1, lookupName, hhead.k_reg]
  have hr4 : lookupName s1.env "%r4" = some (.int 8 (BitVec.ofNat 8 (f i).toNat)) := by
    simp [s1, lookupName]
  have h2 : step noCalls emittedPack s1 = .jump s2 :=
    step_bb4 s1.env s1.mem s1.next s1.pre hp1 hr0 hr4 hk63
  have hr7 : lookupName s2.env "%r7" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp [s2, lookupName]
  have hi1 : lookupName s2.env "%r1" = some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [s2, s1, lookupName, hhead.i_reg]
  have h3 : step noCalls emittedPack s2 = .jump s3 :=
    step_bb6_store s2.env s2.mem s2.next hr7 hi1 (by omega)
  have hr8 : lookupName s3.env "%r8" = some (.int 64 (BitVec.ofNat 64 (k + 1))) := by
    simp [s3, lookupName]
  have hr9 : lookupName s3.env "%r9" = some (.int 64 (BitVec.ofNat 64 (i + 1))) := by
    simp [s3, lookupName]
  have hlen3 : lookupName s3.env "%p0_len" = some (.int 64 (BitVec.ofNat 64 srcLen)) := by
    simp [s3, s2, s1, lookupName, hhead.src_len]
  have h4 : step noCalls emittedPack s3 = .jump s4 :=
    step_bb1_bb6 s3.env s3.mem s3.next hr8 hr9 hlen3 (by omega) hpre.srcLenLt
  have hplaced : Placed (heapAt srcId dstId srcLen dstLen f g di (i + 1) (k + 1) base) p
      (writeByte mem (p.base dstId + k) (f i)) := by
    have hw := hhead.placed.write
      (heapAt_lookup_dst srcId dstId srcLen dstLen f g di i k base (Ne.symm hpre.distinct))
      hklt (f i)
    rwa [heapAt_setByte srcId dstId srcLen dstLen f g di i k base hpre.distinct
      hhead.k_eq hb] at hw
  have hh4 : PackHead p srcId dstId srcLen dstLen f g di base mem0 (i + 1) (k + 1)
      (decide (i + 1 < srcLen)) s4 := by
    refine ⟨rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countNZ_succ_pos f i hb, hhead.k_eq]
    · simp [s4, lookupName]
    · simp [s4, s3, s2, s1, lookupName, hhead.src_ptr]
    · simp [s4, s3, s2, s1, lookupName, hhead.src_len]
    · simp [s4, s3, s2, s1, lookupName, hhead.dst_ptr]
    · simp [s4, s3, s2, s1, lookupName, hhead.dst_len]
    · simp [s4, lookupName]
    · simp [s4, lookupName]
    · show Placed (heapAt srcId dstId srcLen dstLen f g di (i + 1) (k + 1) base) p
        (writeByte mem (p.base dstId + k) (f i))
      exact hplaced
    · exact dstFrame_write (b := f i) hhead.frame ⟨k, hklt, rfl⟩
  exact ⟨s1, s2, s3, s4, h1, h2, h3, h4, rfl, rfl, rfl, rfl,
    by simp [s1, lookupName], by simp [s1, lookupName], by simp [s1, lookupName],
    rfl, rfl, rfl, rfl,
    by simp [s2, lookupName], by simp [s2, lookupName],
    rfl, rfl, rfl, rfl,
    by simp [s3, lookupName], by simp [s3, lookupName], hh4⟩


theorem pack_iter_skip (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem0 : Mem) (i k : Nat) (s : State)
    (hpre : PackPre srcId dstId srcLen dstLen) (hfit : srcLen ≤ 2 ^ 63)
    (hhead : PackHead p srcId dstId srcLen dstLen f g di base mem0 i k true s)
    (hb : f i = 0) :
    ∃ s1 s2 s3 s4 : State,
      step noCalls emittedPack s = .jump s1 ∧
      step noCalls emittedPack s1 = .jump s2 ∧
      step noCalls emittedPack s2 = .jump s3 ∧
      step noCalls emittedPack s3 = .jump s4 ∧
      s1.pc = "bb5" ∧ s1.pre = some "bb2" ∧ s1.mem = s.mem ∧ s1.next = s.next ∧
      lookupName s1.env "%r3" = some (.ptr (p.base srcId + i)) ∧
      lookupName s1.env "%r4" = some (.int 8 (BitVec.ofNat 8 (f i).toNat)) ∧
      lookupName s1.env "%r5" = some (.int 1 (BitVec.ofNat 1 0)) ∧
      s2.pc = "bb6" ∧ s2.pre = some "bb5" ∧ s2.next = s.next ∧ s2.mem = s.mem ∧
      s3.pc = "bb1" ∧ s3.pre = some "bb6" ∧ s3.next = s.next ∧ s3.mem = s.mem ∧
      lookupName s3.env "%r8" = some (.int 64 (BitVec.ofNat 64 k)) ∧
      lookupName s3.env "%r9" = some (.int 64 (BitVec.ofNat 64 (i + 1))) ∧
      PackHead p srcId dstId srcLen dstLen f g di base mem0 (i + 1) k
        (decide (i + 1 < srcLen)) s4 := by
  obtain ⟨env, mem, next, pc, pre⟩ := s
  have hpc : pc = "bb2" := by simpa using hhead.pc
  subst hpc
  have hlt : i < srcLen := of_decide_eq_true (by simpa using hhead.guard_eq.symm)
  have hcap : srcLen ≤ dstLen := hpre.capacity
  have hkeq : k = countNZ f i := hhead.k_eq
  have hi63 : i < 2 ^ 63 := by omega
  have hcl : countNZ f i ≤ i := countNZ_le f i
  have hklt : k < dstLen := by omega
  have hread : readByte mem (p.base srcId + i) = some (f i) :=
    hhead.placed.read (heapAt_lookup_src srcId dstId srcLen dstLen f g di i k base)
      (by simpa [srcAlloc] using hlt) (by simp [srcAlloc, hlt])
  let s1 : State := ⟨("%r5", Value.int 1 (BitVec.ofNat 1 0)) ::
      ("%r4", Value.int 8 (BitVec.ofNat 8 (f i).toNat)) ::
      ("%r3", Value.ptr (p.base srcId + i)) :: env, mem, next, "bb5", some "bb2"⟩
  let s2 : State := ⟨s1.env, s1.mem, next, "bb6", some "bb5"⟩
  let s3 : State := ⟨("%r9", Value.int 64 (BitVec.ofNat 64 (i + 1))) ::
      ("%r8", Value.int 64 (BitVec.ofNat 64 k)) :: s2.env,
      s2.mem, next, "bb1", some "bb6"⟩
  let s4 : State := ⟨("%r2", Value.int 1 (BitVec.ofNat 1 (if i + 1 < srcLen then 1 else 0))) ::
      ("%r1", Value.int 64 (BitVec.ofNat 64 (i + 1))) ::
      ("%r0", Value.int 64 (BitVec.ofNat 64 k)) :: s3.env,
      s3.mem, next, (if decide (i + 1 < srcLen) then "bb2" else "bb3"), some "bb1"⟩
  have h1 : step noCalls emittedPack ⟨env, mem, next, "bb2", pre⟩ = .jump s1 :=
    step_bb2_skip env mem next pre hhead.src_ptr hhead.i_reg hread hi63 hb
  have h2 : step noCalls emittedPack s1 = .jump s2 :=
    step_bb5 s1.env s1.mem s1.next s1.pre
  have hr0 : lookupName s2.env "%r0" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp [s2, s1, lookupName, hhead.k_reg]
  have hr1 : lookupName s2.env "%r1" = some (.int 64 (BitVec.ofNat 64 i)) := by
    simp [s2, s1, lookupName, hhead.i_reg]
  have h3 : step noCalls emittedPack s2 = .jump s3 :=
    step_bb6_skip s2.env s2.mem s2.next hr0 hr1 (by omega)
  have hr8 : lookupName s3.env "%r8" = some (.int 64 (BitVec.ofNat 64 k)) := by
    simp [s3, lookupName]
  have hr9 : lookupName s3.env "%r9" = some (.int 64 (BitVec.ofNat 64 (i + 1))) := by
    simp [s3, lookupName]
  have hlen3 : lookupName s3.env "%p0_len" = some (.int 64 (BitVec.ofNat 64 srcLen)) := by
    simp [s3, s2, s1, lookupName, hhead.src_len]
  have h4 : step noCalls emittedPack s3 = .jump s4 :=
    step_bb1_bb6 s3.env s3.mem s3.next hr8 hr9 hlen3 (by omega) hpre.srcLenLt
  have hh4 : PackHead p srcId dstId srcLen dstLen f g di base mem0 (i + 1) k
      (decide (i + 1 < srcLen)) s4 := by
    refine ⟨rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [countNZ_succ_zero f i hb]; exact hhead.k_eq
    · simp [s4, lookupName]
    · simp [s4, s3, s2, s1, lookupName, hhead.src_ptr]
    · simp [s4, s3, s2, s1, lookupName, hhead.src_len]
    · simp [s4, s3, s2, s1, lookupName, hhead.dst_ptr]
    · simp [s4, s3, s2, s1, lookupName, hhead.dst_len]
    · simp [s4, lookupName]
    · simp [s4, lookupName]
    · show Placed (heapAt srcId dstId srcLen dstLen f g di (i + 1) k base) p s4.mem
      rw [heapAt_zero srcId dstId srcLen dstLen f g di i k base hb]
      exact hhead.placed
    · exact hhead.frame
  exact ⟨s1, s2, s3, s4, h1, h2, h3, h4, rfl, rfl, rfl, rfl,
    by simp [s1, lookupName], by simp [s1, lookupName], by simp [s1, lookupName],
    rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl,
    by simp [s3, lookupName], by simp [s3, lookupName], hh4⟩


theorem pack_exit (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem0 : Mem) (k : Nat) (s : State)
    (hpre : PackPre srcId dstId srcLen dstLen) (hfit : srcLen ≤ 2 ^ 63)
    (hhead : PackHead p srcId dstId srcLen dstLen f g di base mem0 srcLen k false s) :
    step noCalls emittedPack s =
        .ret (some (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))))) s ∧
      PackResult p srcId dstId srcLen dstLen f g di base mem0 s.mem := by
  obtain ⟨env, mem, next, pc, pre⟩ := s
  have hpc : pc = "bb3" := by simpa using hhead.pc
  subst hpc
  have hr0 : evalOperand ⟨env, mem, next, "bb3", pre⟩ (.reg "%r0") =
      some (.int 64 (BitVec.ofNat 64 k)) := evalOperand_reg_of hhead.k_reg
  have hstep : step noCalls emittedPack ⟨env, mem, next, "bb3", pre⟩ =
      .ret (some (.int 64 (BitVec.ofNat 64 k))) ⟨env, mem, next, "bb3", pre⟩ :=
    step_bb3 env mem next pre hr0
  have hval : Value.int 64 (BitVec.ofNat 64 k) =
      scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen))) := by
    rw [hhead.k_eq]
    show Value.int 64 (BitVec.ofNat 64 (countNZ f srcLen)) =
      Value.int 64 (BitVec.ofNat 64 (UInt64.ofNat (countNZ f srcLen)).toNat)
    rw [uint64_toNat]
  refine ⟨?_, ?_⟩
  · rw [hstep, hval]
  · exact ⟨k, hhead.k_eq, hhead.placed, hhead.frame⟩


theorem pack_head_run (p : Placement) (srcId dstId srcLen dstLen : Nat)
    (f g : Nat → UInt8) (di : Nat → Bool) (base : AllocId → Option Alloc)
    (mem0 : Mem) (i k : Nat) (grd : Bool) (s : State)
    (hpre : PackPre srcId dstId srcLen dstLen) (hfit : srcLen ≤ 2 ^ 63)
    (hhead : PackHead p srcId dstId srcLen dstLen f g di base mem0 i k grd s) :
    ∃ v m, runFuel noCalls (4 * (srcLen - i) + 1) emittedPack s = some (.ret v m) ∧
      v = some (scalarTarget (.usize (UInt64.ofNat (countNZ f srcLen)))) ∧
      PackResult p srcId dstId srcLen dstLen f g di base mem0 m := by
  let H : Nat → State → Prop := fun j s =>
    ∃ k grd, PackHead p srcId dstId srcLen dstLen f g di base mem0 j k grd s
  have hiN : i ≤ srcLen := hhead.i_le
  have hiter : ∀ j, i ≤ j → j < srcLen → ∀ s, H j s →
      ∃ s', Jumps 4 emittedPack s s' ∧ H (j + 1) s' := by
    intro j _ hjN s hHs
    obtain ⟨k, grd, hh⟩ := hHs
    have hgrd : grd = true := by
      rw [hh.guard_eq]
      simp [hjN]
    subst hgrd
    by_cases hb : f j = 0
    · obtain ⟨s1, s2, s3, s4, hstep1, hstep2, hstep3, hstep4, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, hhead4⟩ :=
          pack_iter_skip p srcId dstId srcLen dstLen f g di base mem0 j k s hpre hfit hh hb
      exact ⟨s4,
        Jumps.step hstep1 (Jumps.step hstep2 (Jumps.step hstep3 (Jumps.step hstep4
          (Jumps.zero emittedPack s4)))),
        ⟨k, decide (j + 1 < srcLen), hhead4⟩⟩
    · obtain ⟨s1, s2, s3, s4, hstep1, hstep2, hstep3, hstep4, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, hhead4⟩ :=
          pack_iter_store p srcId dstId srcLen dstLen f g di base mem0 j k s hpre hfit hh hb
      exact ⟨s4,
        Jumps.step hstep1 (Jumps.step hstep2 (Jumps.step hstep3 (Jumps.step hstep4
          (Jumps.zero emittedPack s4)))),
        ⟨k + 1, decide (j + 1 < srcLen), hhead4⟩⟩
  have hexit : ∀ s, H srcLen s → ∃ v s', step noCalls emittedPack s = .ret v s' := by
    intro s hHs
    obtain ⟨k', grd', hh⟩ := hHs
    have hgrd : grd' = false := by
      rw [hh.guard_eq]
      simp
    subst hgrd
    exact ⟨_, _, (pack_exit p srcId dstId srcLen dstLen f g di base mem0 k' s hpre hfit hh).1⟩
  obtain ⟨s1, v, s2, _hjumps, hHN, hstep, hrun⟩ :=
    loop_walk emittedPack H i srcLen 4 hiN hiter hexit s ⟨k, grd, hhead⟩
  obtain ⟨k', grd', hhN⟩ := hHN
  have hgrd' : grd' = false := by
    rw [hhN.guard_eq]
    simp
  subst hgrd'
  obtain ⟨hstep', hres⟩ :=
    pack_exit p srcId dstId srcLen dstLen f g di base mem0 k' s1 hpre hfit hhN
  rw [hstep'] at hstep
  injection hstep with hv hs
  subst v
  subst s2
  exact ⟨_, _, hrun, rfl, hres⟩


theorem pack_satisfies : Satisfies noCalls emittedPack liftedPackContract := by
  intro args mem next hpre
  obtain ⟨p, srcId, dstId, srcLen, dstLen, f, g, di, base, hpp, hfit, hargs, hpl⟩ := hpre
  subst hargs
  have hcap : srcLen ≤ dstLen := hpp.capacity
  have hbud := pack_budget p srcId dstId srcLen dstLen mem hpp.srcLenLt
  obtain ⟨s1, s2, hstep1, hstep2, _, _, _, hhead, _, _, _, _, _, _⟩ :=
    pack_preheader p srcId dstId srcLen dstLen f g di base mem next hpp hfit hpl
  obtain ⟨v, m, hrun, hv, hres⟩ :=
    pack_head_run p srcId dstId srcLen dstLen f g di base mem 0 0 (decide (0 < srcLen)) s2
      hpp hfit hhead
  have hdone : runFuel noCalls (4 * srcLen + 3) emittedPack
      (EntryState emittedPack (packArgs p srcId dstId srcLen dstLen) mem next) =
      some (.ret v m) := by
    have hX : 4 * srcLen + 3 = (4 * (srcLen - 0) + 1) + 2 := by omega
    rw [hX, runFuel_two_jumps hstep1 hstep2 (4 * (srcLen - 0) + 1)]
    exact hrun
  constructor
  · refine ⟨v, m, ?_⟩
    rw [hbud]
    exact hdone
  · intro o hbeh
    rcases hbeh with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hbad : (Outcome.ub : Outcome) = .ret v m := runFuel_outcome_unique hn hdone
      cases hbad
    · have ho : o = .ret v m := runFuel_outcome_unique hn hdone
      subst ho
      rw [hv]
      simp only [liftedPackContract, liftedPackPost]
      obtain ⟨k, hk, hpl', hframe⟩ := hres
      have hcle : countNZ f srcLen ≤ srcLen := countNZ_le f srcLen
      refine ⟨p, srcId, dstId, srcLen, dstLen, f, g, di, base, hpp, hfit, rfl, hpl, rfl,
        ?_, ?_, ?_, ?_, hframe⟩
      · rw [← hk]
        exact hpl'
      · intro j hj
        have hjk : j < k := by omega
        have hjd : j < dstLen := by omega
        have hlook := heapAt_lookup_dst srcId dstId srcLen dstLen f g di srcLen k base
          (Ne.symm hpp.distinct)
        have hmem : dstId ∈ p.live := (hpl'.covers dstId).mpr ⟨_, hlook⟩
        have hb := hpl'.bytes dstId (dstAlloc dstLen f g di srcLen k) hmem hlook j hjd
        rw [hb]
        simp [dstAlloc, dstBytes, dstInit, hjk]
      · intro j hkj hjd
        have hnk : ¬ j < k := by omega
        have hlook := heapAt_lookup_dst srcId dstId srcLen dstLen f g di srcLen k base
          (Ne.symm hpp.distinct)
        have hmem : dstId ∈ p.live := (hpl'.covers dstId).mpr ⟨_, hlook⟩
        have hb := hpl'.bytes dstId (dstAlloc dstLen f g di srcLen k) hmem hlook j hjd
        rw [hb]
        simp [dstAlloc, dstBytes, dstInit, hnk]
      · intro j hj
        have hlook := heapAt_lookup_src srcId dstId srcLen dstLen f g di srcLen k base
        have hmem : srcId ∈ p.live := (hpl'.covers srcId).mpr ⟨_, hlook⟩
        have hb := hpl'.bytes srcId (srcAlloc srcLen f) hmem hlook j
          (by simpa [srcAlloc] using hj)
        rw [hb]
        simp [srcAlloc, hj]


theorem pack_lower_satisfies (f : Function) (h : lower packNonzeroCore = .ok f) :
    Satisfies noCalls f liftedPackContract := by
  rw [pack_lower] at h
  cases h
  exact pack_satisfies


theorem pack_witness :
    PackPre 0 1 1 1 ∧
    (1 : Nat) ≤ 2 ^ 63 ∧
    packArgs witnessPlacement 0 1 1 1 =
      [.ptr 16, .int 64 (BitVec.ofNat 64 1), .ptr 32, .int 64 (BitVec.ofNat 64 1)] ∧
    Placed (heapAt 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase) witnessPlacement witnessMem ∧
    PackPreState (packArgs witnessPlacement 0 1 1 1) witnessMem 1 ∧
    PackFinished (packArgs witnessPlacement 0 1 1 1) witnessMem
      (some (scalarTarget (.usize (UInt64.ofNat (countNZ witnessF 1)))))
      (writeByte witnessMem 32 42) ∧
    runFuel noCalls (liftedPackContract.budget (packArgs witnessPlacement 0 1 1 1) witnessMem)
        emittedPack (EntryState emittedPack (packArgs witnessPlacement 0 1 1 1) witnessMem 1) =
      some (.ret (some (scalarTarget (.usize (UInt64.ofNat (countNZ witnessF 1)))))
        (writeByte witnessMem 32 42)) ∧
    liftedPackContract.post (packArgs witnessPlacement 0 1 1 1) witnessMem 1
      (.ret (some (scalarTarget (.usize (UInt64.ofNat (countNZ witnessF 1)))))
        (writeByte witnessMem 32 42)) := by
  have hb0 : ∀ {x : AllocId} {a : Alloc},
      (heapAt 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase).lookup x = some a →
      x = 0 → a = srcAlloc 1 witnessF := by
    intro x a hx h
    subst h
    have h' : (heapAt 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase).lookup 0 =
        some (srcAlloc 1 witnessF) := by simp [heapAt, Heap.lookup]
    rw [h'] at hx
    exact (Option.some.inj hx).symm
  have hb1 : ∀ {x : AllocId} {a : Alloc},
      (heapAt 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase).lookup x = some a →
      x = 1 → a = dstAlloc 1 witnessF witnessG witnessDi 0 0 := by
    intro x a hx h
    subst h
    have h' : (heapAt 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase).lookup 1 =
        some (dstAlloc 1 witnessF witnessG witnessDi 0 0) := by simp [heapAt, Heap.lookup]
    rw [h'] at hx
    exact (Option.some.inj hx).symm
  have hplaced : Placed (heapAt 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase)
      witnessPlacement witnessMem := by
    refine ⟨?_, ?_, ?_⟩
    · intro id
      constructor
      · intro hmem
        simp [witnessPlacement] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨srcAlloc 1 witnessF, by simp [heapAt, Heap.lookup]⟩
        · exact ⟨dstAlloc 1 witnessF witnessG witnessDi 0 0, by simp [heapAt, Heap.lookup]⟩
      · intro h
        obtain ⟨a, ha⟩ := h
        by_cases h0 : id = 0
        · subst h0
          simp [witnessPlacement]
        · by_cases h1 : id = 1
          · subst h1
            simp [witnessPlacement]
          · rw [heapAt_lookup_other 0 1 1 1 witnessF witnessG witnessDi 0 0 witnessBase h0 h1] at ha
            simp [witnessBase, Heap.empty, Heap.lookup] at ha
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
        simp [witnessMem, readByte, srcAlloc, witnessF, witnessPlacement]
      · have hae := hb1 ha rfl
        subst hae
        have hi0 : i = 0 := by
          have h1 : i < 1 := by simpa [dstAlloc] using hi
          omega
        subst hi0
        simp [witnessMem, readByte, dstAlloc, dstInit, dstBytes, witnessDi, witnessG,
          witnessPlacement]
  have hpre : PackPreState (packArgs witnessPlacement 0 1 1 1) witnessMem 1 := by
    refine ⟨witnessPlacement, 0, 1, 1, 1, witnessF, witnessG, witnessDi, witnessBase,
      ⟨by decide, by decide, by decide, by decide⟩, by decide, rfl, hplaced⟩
  have hpost : ∀ o, BehFromState noCalls emittedPack
      (EntryState emittedPack (packArgs witnessPlacement 0 1 1 1) witnessMem 1) o →
      liftedPackContract.post (packArgs witnessPlacement 0 1 1 1) witnessMem 1 o :=
    (pack_satisfies (packArgs witnessPlacement 0 1 1 1) witnessMem 1 hpre).2
  have hrun7 : runFuel noCalls
      (liftedPackContract.budget (packArgs witnessPlacement 0 1 1 1) witnessMem)
      emittedPack (EntryState emittedPack (packArgs witnessPlacement 0 1 1 1) witnessMem 1) =
      some (.ret (some (scalarTarget (.usize (UInt64.ofNat (countNZ witnessF 1)))))
        (writeByte witnessMem 32 42)) := by
    decide
  have hpost8 : liftedPackContract.post (packArgs witnessPlacement 0 1 1 1) witnessMem 1
      (.ret (some (scalarTarget (.usize (UInt64.ofNat (countNZ witnessF 1)))))
        (writeByte witnessMem 32 42)) :=
    hpost _ (Or.inr ⟨_, hrun7⟩)
  exact ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, rfl, hplaced, hpre, hpost8,
    hrun7, hpost8⟩


-- appended trailer, one line per declaration, all of them printed before sign-off
#print axioms emittedPack
#print axioms packArgs
#print axioms DstFrame
#print axioms PackResult
#print axioms PackHead
#print axioms argLen
#print axioms PackPreState
#print axioms PackFinished
#print axioms liftedPackPost
#print axioms liftedPackContract
#print axioms pack_lower
#print axioms emittedPack_bb1
#print axioms pack_budget
#print axioms pack_preheader
#print axioms pack_iter_store
#print axioms pack_iter_skip
#print axioms pack_exit
#print axioms pack_head_run
#print axioms pack_satisfies
#print axioms pack_lower_satisfies
#print axioms pack_witness
#print axioms runFuel_two_jumps
#print axioms signExtend64_ofNat
#print axioms ult_guard
#print axioms dstFrame_refl
#print axioms ofNat_ofNat_toNat


end Zjson.Lowering.Pack
