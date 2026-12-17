/-
Per-segment simulation for a byte store, a byte load, and a branch join: the
emitted function, the control path it takes, the justified accesses it makes,
the related state it leaves, and the fuel that reaches the return.
-/

import Zjson.Lowering.Rel.State
import LeanLLVM.Memory
import LeanLLVM.Refinement.Relation

namespace Zjson.Lowering.Rel

open Zjson.Core (AllocId LocalId)
open Zjson.Semantics.Model
open LeanLLVM
open LeanLLVM.Refinement
open Zjson.Lowering.Emit (paramName)

/-- An access at `addr` of `width` bytes lies wholly inside one live allocation's
placed extent. -/
def Justified (h : Heap) (p : Placement) (addr width : Nat) : Prop :=
  ∃ (id : AllocId) (a : Alloc) (k : Nat),
    id ∈ p.live ∧ h.lookup id = some a ∧ k + width ≤ a.extent ∧ addr = p.base id + k

/-- A one-byte literal operand. -/
def byteImm (b : UInt8) : Operand := .imm (.int 8 (BitVec.ofNat 8 b.toNat))

/-- The emitted byte store at a slice's `i`th byte: the address is computed
from the slice pointer, then stored through. -/
def storeFunction (x : LocalId) (r : String) (i : Nat) (b : UInt8) : Function where
  name := "store"
  retTy := .void
  params := [(paramName x, .ptr), (paramName x ++ "_len", .int 64)]
  blocks :=
    [{ name := "bb0"
       instrs := [.gep r (.int 8) (.reg (paramName x)) (.imm (.int 64 i)),
                  .store (.int 8) (byteImm b) (.reg r)]
       term := .br "bb1" },
     { name := "bb1", instrs := [], term := .ret .void none }]

/-- The emitted byte load at a slice's `i`th byte: the address is computed
from the slice pointer, then loaded through. -/
def loadFunction (x : LocalId) (r : String) (i : Nat) : Function where
  name := "load"
  retTy := .int 8
  params := [(paramName x, .ptr), (paramName x ++ "_len", .int 64)]
  blocks :=
    [{ name := "bb0"
       instrs := [.gep r (.int 8) (.reg (paramName x)) (.imm (.int 64 i)),
                  .load r (.int 8) (.reg r)]
       term := .br "bb1" },
     { name := "bb1", instrs := [], term := .ret (.int 8) (some (.reg r)) }]

/-- The emitted join: a condition selects one arm, both arms branch to the join
block, and a `phi` selects the taken arm's scalar. -/
def joinFunction (c a b : LocalId) (r : String) : Function where
  name := "join"
  retTy := .int 8
  params := [(paramName c, .int 1), (paramName a, .int 8), (paramName b, .int 8)]
  blocks :=
    [{ name := "bb0", instrs := [], term := .condbr (.reg (paramName c)) "then" "else" },
     { name := "then", instrs := [], term := .br "join" },
     { name := "else", instrs := [], term := .br "join" },
     { name := "join"
       instrs := [.phi r (.int 8) [("then", .reg (paramName a)), ("else", .reg (paramName b))]]
       term := .ret (.int 8) (some (.reg r)) }]

/-! ### Fuel monotonicity -/

private theorem runFuel_jump {calls : Calls} {f : Function} {s s' : State}
    (h : step calls f s = .jump s') (n : Nat) :
    runFuel calls (n + 1) f s = runFuel calls n f s' := by
  simp only [runFuel, h]

private theorem runFuel_ret {calls : Calls} {f : Function} {s s' : State} {v : Option Value}
    (h : step calls f s = .ret v s') (n : Nat) :
    runFuel calls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, h]

/-! ### Address arithmetic and immediate bytes -/

theorem signExtend_ofNat_toNat (i : Nat) :
    (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat = i % 2 ^ 64 := by
  have h : BitVec.signExtend 64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 i := by simp
  rw [h, BitVec.toNat_ofNat]

private theorem natToBytes_byte (b : UInt8) :
    natToBytes (BitVec.ofNat 8 b.toNat).toNat 1 = [b] := by
  simp only [BitVec.toNat_ofNat, natToBytes]
  have h : b.toNat % 2 ^ 8 % 256 = b.toNat := by
    rw [show (2 : Nat) ^ 8 = 256 from by decide,
      Nat.mod_eq_of_lt b.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]
  rw [h, UInt8.ofNat_toNat]

/-! ### Block lookup -/

private theorem store_find_bb0 (x : LocalId) (r : String) (i : Nat) (b : UInt8) :
    (storeFunction x r i b).findBlock "bb0" = some
      { name := "bb0"
        instrs := [.gep r (.int 8) (.reg (paramName x)) (.imm (.int 64 i)),
                   .store (.int 8) (byteImm b) (.reg r)]
        term := .br "bb1" } := rfl

private theorem store_find_bb1 (x : LocalId) (r : String) (i : Nat) (b : UInt8) :
    (storeFunction x r i b).findBlock "bb1" = some
      { name := "bb1", instrs := [], term := .ret .void none } := rfl

private theorem load_find_bb0 (x : LocalId) (r : String) (i : Nat) :
    (loadFunction x r i).findBlock "bb0" = some
      { name := "bb0"
        instrs := [.gep r (.int 8) (.reg (paramName x)) (.imm (.int 64 i)),
                   .load r (.int 8) (.reg r)]
        term := .br "bb1" } := rfl

private theorem load_find_bb1 (x : LocalId) (r : String) (i : Nat) :
    (loadFunction x r i).findBlock "bb1" = some
      { name := "bb1", instrs := [], term := .ret (.int 8) (some (.reg r)) } := rfl

private theorem join_find_bb0 (c a b : LocalId) (r : String) :
    (joinFunction c a b r).findBlock "bb0" = some
      { name := "bb0", instrs := [], term := .condbr (.reg (paramName c)) "then" "else" } := rfl

private theorem join_find_then (c a b : LocalId) (r : String) :
    (joinFunction c a b r).findBlock "then" = some
      { name := "then", instrs := [], term := .br "join" } := rfl

private theorem join_find_else (c a b : LocalId) (r : String) :
    (joinFunction c a b r).findBlock "else" = some
      { name := "else", instrs := [], term := .br "join" } := rfl

private theorem join_find_join (c a b : LocalId) (r : String) :
    (joinFunction c a b r).findBlock "join" = some
      { name := "join"
        instrs := [.phi r (.int 8) [("then", .reg (paramName a)), ("else", .reg (paramName b))]]
        term := .ret (.int 8) (some (.reg r)) } := rfl

/-! ### Instruction evaluation -/

theorem gep_eval (env : Env) (mem : Mem) (next addr i : Nat)
    (r s : String) (pre0 : Option String)
    (hptr : lookupName env s = some (.ptr addr)) (hi : i < 2 ^ 63) :
    evalInstr noCalls ⟨env, mem, next, "bb0", pre0⟩
        (.gep r (.int 8) (.reg s) (.imm (.int 64 i)))
      = some (State.bind ⟨env, mem, next, "bb0", pre0⟩ r (.ptr (addr + i))) := by
  have hb : evalOperand ⟨env, mem, next, "bb0", pre0⟩ (.reg s) = some (.ptr addr) :=
    evalOperand_reg_of hptr
  have hs : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat = i := by
    rw [signExtend_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
  have hpos : (BitVec.signExtend 64 (BitVec.ofNat 64 i)).toNat < 2 ^ 63 := by
    rw [hs]; exact hi
  rw [evalInstr_gep_i8 hb rfl hpos, hs]

private theorem store_eval (env : Env) (mem : Mem) (next addr i : Nat) (b : UInt8)
    (r : String) (pre0 : Option String) :
    evalInstr noCalls ⟨(r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩
        (.store (.int 8) (byteImm b) (.reg r))
      = some ⟨(r, .ptr (addr + i)) :: env, writeByte mem (addr + i) b, next, "bb0", pre0⟩ := by
  have hv : evalOperand ⟨(r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩
      (byteImm b) = some (.int 8 (BitVec.ofNat 8 b.toNat)) := rfl
  have hp : evalOperand ⟨(r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩
      (.reg r) = some (.ptr (addr + i)) := by
    simp only [evalOperand, lookupName_cons_self]
  simp only [evalInstr, hv, hp, storeValue, ite_true]
  rw [show (8 + 7) / 8 = 1 from rfl, natToBytes_byte]
  rfl

private theorem store_code (env : Env) (mem : Mem) (next addr i : Nat) (b : UInt8)
    (r s : String) (pre0 : Option String)
    (hptr : lookupName env s = some (.ptr addr)) (hi : i < 2 ^ 63) :
    denoteCode noCalls [.gep r (.int 8) (.reg s) (.imm (.int 64 i)),
                        .store (.int 8) (byteImm b) (.reg r)]
        ⟨env, mem, next, "bb0", pre0⟩
      = some ⟨(r, .ptr (addr + i)) :: env, writeByte mem (addr + i) b, next, "bb0", pre0⟩ := by
  have h1 := gep_eval env mem next addr i r s pre0 hptr hi
  have h2 := store_eval env mem next addr i b r pre0
  simp only [denoteCode, denoteRun, State.bindAll, h1, State.bind, h2]

private theorem store_step (x : LocalId) (r : String) (i : Nat) (b : UInt8)
    (env : Env) (mem : Mem) (next addr : Nat) (pre0 : Option String)
    (hptr : lookupName env (paramName x) = some (.ptr addr)) (hi : i < 2 ^ 63) :
    step noCalls (storeFunction x r i b) ⟨env, mem, next, "bb0", pre0⟩
      = .jump ⟨(r, .ptr (addr + i)) :: env, writeByte mem (addr + i) b, next, "bb1",
          some "bb0"⟩ := by
  have hc := store_code env mem next addr i b r (paramName x) pre0 hptr hi
  simp only [step, store_find_bb0]
  rw [hc]
  simp [execTerm]

private theorem store_exit_step (x : LocalId) (r : String) (i : Nat) (b : UInt8)
    (env : Env) (mem : Mem) (next : Nat) :
    step noCalls (storeFunction x r i b) ⟨env, mem, next, "bb1", some "bb0"⟩
      = .ret none ⟨env, mem, next, "bb1", some "bb0"⟩ := by
  simp only [step, store_find_bb1]
  simp [denoteCode, denoteRun, State.bindAll, execTerm]

private theorem readBytes_one_of_readByte {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) : readBytes m addr 1 = some [b] := by
  simp [readBytes, h]

private theorem loadValue_byte {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) :
    loadValue m (.int 8) addr = some (.int 8 (BitVec.ofNat 8 b.toNat)) := by
  simp [loadValue, readBytes_one_of_readByte h, bytesToNat]

private theorem load_eval (env : Env) (mem : Mem) (next addr i : Nat) (b : UInt8)
    (r : String) (pre0 : Option String)
    (hread : readByte mem (addr + i) = some b) :
    evalInstr noCalls ⟨(r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩
        (.load r (.int 8) (.reg r))
      = some ⟨(r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
          (r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩ := by
  have hp : evalOperand ⟨(r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩
      (.reg r) = some (.ptr (addr + i)) := by
    simp only [evalOperand, lookupName_cons_self]
  simp only [evalInstr, hp, loadValue_byte hread, State.bind]

private theorem load_code (env : Env) (mem : Mem) (next addr i : Nat) (b : UInt8)
    (r s : String) (pre0 : Option String)
    (hptr : lookupName env s = some (.ptr addr)) (hi : i < 2 ^ 63)
    (hread : readByte mem (addr + i) = some b) :
    denoteCode noCalls [.gep r (.int 8) (.reg s) (.imm (.int 64 i)),
                        .load r (.int 8) (.reg r)]
        ⟨env, mem, next, "bb0", pre0⟩
      = some ⟨(r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
          (r, .ptr (addr + i)) :: env, mem, next, "bb0", pre0⟩ := by
  have h1 := gep_eval env mem next addr i r s pre0 hptr hi
  have h2 := load_eval env mem next addr i b r pre0 hread
  simp only [denoteCode, denoteRun, State.bindAll, h1, State.bind, h2]

private theorem load_step (x : LocalId) (r : String) (i : Nat)
    (env : Env) (mem : Mem) (next addr : Nat) (b : UInt8) (pre0 : Option String)
    (hptr : lookupName env (paramName x) = some (.ptr addr)) (hi : i < 2 ^ 63)
    (hread : readByte mem (addr + i) = some b) :
    step noCalls (loadFunction x r i) ⟨env, mem, next, "bb0", pre0⟩
      = .jump ⟨(r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
          (r, .ptr (addr + i)) :: env, mem, next, "bb1", some "bb0"⟩ := by
  have hc := load_code env mem next addr i b r (paramName x) pre0 hptr hi hread
  simp only [step, load_find_bb0]
  rw [hc]
  simp [execTerm]

private theorem load_exit_step (x : LocalId) (r : String) (i : Nat)
    (env : Env) (mem : Mem) (next addr : Nat) (b : UInt8) :
    step noCalls (loadFunction x r i)
        ⟨(r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
          (r, .ptr (addr + i)) :: env, mem, next, "bb1", some "bb0"⟩
      = .ret (some (.int 8 (BitVec.ofNat 8 b.toNat)))
          ⟨(r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
            (r, .ptr (addr + i)) :: env, mem, next, "bb1", some "bb0"⟩ := by
  simp only [step, load_find_bb1]
  simp [denoteCode, denoteRun, State.bindAll, execTerm, evalOperand, lookupName_cons_self]

/-! ### Join evaluation -/

private theorem join_entry_true (c a b : LocalId) (r : String)
    (env : Env) (mem : Mem) (next : Nat) (pre0 : Option String)
    (hc : lookupName env (paramName c) = some (.int 1 1)) :
    step noCalls (joinFunction c a b r) ⟨env, mem, next, "bb0", pre0⟩
      = .jump ⟨env, mem, next, "then", some "bb0"⟩ := by
  simp only [step, join_find_bb0]
  simp [denoteCode, denoteRun, State.bindAll, execTerm, evalOperand, hc]

private theorem join_entry_false (c a b : LocalId) (r : String)
    (env : Env) (mem : Mem) (next : Nat) (pre0 : Option String)
    (hc : lookupName env (paramName c) = some (.int 1 0)) :
    step noCalls (joinFunction c a b r) ⟨env, mem, next, "bb0", pre0⟩
      = .jump ⟨env, mem, next, "else", some "bb0"⟩ := by
  simp only [step, join_find_bb0]
  simp [denoteCode, denoteRun, State.bindAll, execTerm, evalOperand, hc]

private theorem join_then_step (c a b : LocalId) (r : String) (env : Env) (mem : Mem) (next : Nat) :
    step noCalls (joinFunction c a b r) ⟨env, mem, next, "then", some "bb0"⟩
      = .jump ⟨env, mem, next, "join", some "then"⟩ := by
  simp only [step, join_find_then]
  simp [denoteCode, denoteRun, State.bindAll, execTerm]

private theorem join_else_step (c a b : LocalId) (r : String) (env : Env) (mem : Mem) (next : Nat) :
    step noCalls (joinFunction c a b r) ⟨env, mem, next, "else", some "bb0"⟩
      = .jump ⟨env, mem, next, "join", some "else"⟩ := by
  simp only [step, join_find_else]
  simp [denoteCode, denoteRun, State.bindAll, execTerm]

private theorem join_join_true (c a b : LocalId) (r : String)
    (env : Env) (mem : Mem) (next : Nat) (x : BitVec 8)
    (ha : lookupName env (paramName a) = some (.int 8 x)) :
    step noCalls (joinFunction c a b r) ⟨env, mem, next, "join", some "then"⟩
      = .ret (some (.int 8 x)) ⟨(r, .int 8 x) :: env, mem, next, "join", some "then"⟩ := by
  have hpre : (⟨env, mem, next, "join", some "then"⟩ : State).pre = some "then" := rfl
  have hinc : phiIncoming "then"
      [("then", .reg (paramName a)), ("else", .reg (paramName b))] = some (.reg (paramName a)) := rfl
  have hop : evalOperand ⟨env, mem, next, "join", some "then"⟩ (.reg (paramName a)) =
      some (.int 8 x) := evalOperand_reg_of ha
  have hsel : phiSelect ⟨env, mem, next, "join", some "then"⟩
      [("then", .reg (paramName a)), ("else", .reg (paramName b))] = some (.int 8 x) :=
    phiSelect_eq hpre hinc hop
  simp only [step, join_find_join]
  simp [denoteCode, denoteRun, State.bindAll, State.bind, hsel, execTerm,
    evalOperand, lookupName_cons_self]

private theorem join_join_false (c a b : LocalId) (r : String)
    (env : Env) (mem : Mem) (next : Nat) (x : BitVec 8)
    (hb : lookupName env (paramName b) = some (.int 8 x)) :
    step noCalls (joinFunction c a b r) ⟨env, mem, next, "join", some "else"⟩
      = .ret (some (.int 8 x)) ⟨(r, .int 8 x) :: env, mem, next, "join", some "else"⟩ := by
  have hpre : (⟨env, mem, next, "join", some "else"⟩ : State).pre = some "else" := rfl
  have hinc : phiIncoming "else"
      [("then", .reg (paramName a)), ("else", .reg (paramName b))] = some (.reg (paramName b)) := rfl
  have hop : evalOperand ⟨env, mem, next, "join", some "else"⟩ (.reg (paramName b)) =
      some (.int 8 x) := evalOperand_reg_of hb
  have hsel : phiSelect ⟨env, mem, next, "join", some "else"⟩
      [("then", .reg (paramName a)), ("else", .reg (paramName b))] = some (.int 8 x) :=
    phiSelect_eq hpre hinc hop
  simp only [step, join_find_join]
  simp [denoteCode, denoteRun, State.bindAll, State.bind, hsel, execTerm,
    evalOperand, lookupName_cons_self]

/-! ### Placement helpers for the segment statements -/

private theorem placed_write {h : Heap} {p : Placement} {mem : Mem}
    {d : Slice} {a : Alloc} {i : Nat} {b : UInt8}
    (hp : Placed h p mem) (ha : h.lookup d.alloc = some a)
    (hk : d.offset + i < a.extent) :
    Placed (Heap.setByte h d.alloc (d.offset + i) b) p
      (writeByte mem (p.addr d + i) b) := by
  have h := Placed.write (p := p) (mem := mem) (id := d.alloc) hp ha hk b
  rwa [show p.base d.alloc + (d.offset + i) = p.addr d + i by
    simp [Placement.addr, Nat.add_assoc]] at h

private theorem justified_of_slice {h : Heap} {p : Placement} {d : Slice} {a : Alloc}
    {i : Nat} (ha : h.lookup d.alloc = some a) (hmem : d.alloc ∈ p.live)
    (hk : d.offset + i + 1 ≤ a.extent) :
    Justified h p (p.addr d + i) 1 := by
  refine ⟨d.alloc, a, d.offset + i, hmem, ha, hk, ?_⟩
  show p.addr d + i = p.base d.alloc + (d.offset + i)
  simp [Placement.addr, Nat.add_assoc]

/-! ### The segments -/

theorem store_segment {p : Placement} {h : Heap} {mem : Mem} {locals : Locals} {env : Env} (hr : RelatedState p h mem locals env) {x : LocalId} {d : Slice} (hx : (x, .slice d) ∈ locals) {r : String} (hf : Fresh r locals) {i : Nat} {b : UInt8} {h' : Heap} (hw : Slice.write? d h i b = .ok h') (hi : i < 2 ^ 63) (s : State) (hpc : s.pc = "bb0") (henv : s.env = env) (hmem : s.mem = mem) : ∃ s1 : State, step noCalls (storeFunction x r i b) s = .jump s1 ∧ s1.pc = "bb1" ∧ s1.mem = writeByte mem (p.addr d + i) b ∧ s1.next = s.next ∧ RelatedState p h' s1.mem locals s1.env ∧ Justified h p (p.addr d + i) 1 ∧ runFuel noCalls 2 (storeFunction x r i b) s = some (.ret none (writeByte mem (p.addr d + i) b)) := by
  obtain ⟨a, ha, _hwritable, _hilen, hk, hh'⟩ := slice_write?_ok hw
  subst hh'
  obtain ⟨env0, mem0, next0, pc0, pre0⟩ := s
  dsimp only at henv hmem hpc
  rw [henv]
  rw [hmem]
  rw [hpc]
  have hptr : lookupName env (paramName x) = some (.ptr (p.addr d)) := (hr.slice x d hx).1
  have hlive : d.alloc ∈ p.live := (hr.placed.covers d.alloc).mpr ⟨a, ha⟩
  have hpl : Placed (Heap.setByte h d.alloc (d.offset + i) b) p
      (writeByte mem (p.addr d + i) b) := placed_write hr.placed ha hk
  have hrel : RelatedState p (Heap.setByte h d.alloc (d.offset + i) b)
      (writeByte mem (p.addr d + i) b) locals ((r, .ptr (p.addr d + i)) :: env) :=
    { (hr.bind_fresh hf) with placed := hpl }
  refine ⟨⟨(r, .ptr (p.addr d + i)) :: env, writeByte mem (p.addr d + i) b,
      next0, "bb1", some "bb0"⟩, ?_, rfl, rfl, rfl, hrel, ?_, ?_⟩
  · exact store_step x r i b env mem next0 (p.addr d) pre0 hptr hi
  · exact justified_of_slice ha hlive (by omega)
  · rw [show (2 : Nat) = 1 + 1 from rfl,
      runFuel_jump (store_step x r i b env mem next0 (p.addr d) pre0 hptr hi) 1]
    rw [show (1 : Nat) = 0 + 1 from rfl,
      runFuel_ret (store_exit_step x r i b _ _ next0) 0]

theorem load_segment {p : Placement} {h : Heap} {mem : Mem} {locals : Locals} {env : Env} (hr : RelatedState p h mem locals env) {x : LocalId} {d : Slice} (hx : (x, .slice d) ∈ locals) {r : String} (hf : Fresh r locals) {i : Nat} {b : UInt8} (hread : Slice.read? d h i = .ok b) (hi : i < 2 ^ 63) (s : State) (hpc : s.pc = "bb0") (henv : s.env = env) (hmem : s.mem = mem) : ∃ s1 : State, step noCalls (loadFunction x r i) s = .jump s1 ∧ s1.pc = "bb1" ∧ s1.mem = mem ∧ s1.next = s.next ∧ RelatedState p h mem locals s1.env ∧ Justified h p (p.addr d + i) 1 ∧ runFuel noCalls 2 (loadFunction x r i) s = some (.ret (some (scalarTarget (.u8 b))) mem) := by
  obtain ⟨a, ha, hk, _hinit, _hb⟩ := slice_read?_ok hread
  obtain ⟨env0, mem0, next0, pc0, pre0⟩ := s
  dsimp only at henv hmem hpc
  rw [henv]
  rw [hmem]
  rw [hpc]
  have hptr : lookupName env (paramName x) = some (.ptr (p.addr d)) := (hr.slice x d hx).1
  have hlive : d.alloc ∈ p.live := (hr.placed.covers d.alloc).mpr ⟨a, ha⟩
  have hr' : readByte mem (p.addr d + i) = some b := hr.read hx hread
  have hrel1 : RelatedState p h mem locals ((r, .ptr (p.addr d + i)) :: env) :=
    hr.bind_fresh hf
  have hrel2 : RelatedState p h mem locals
      ((r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
        (r, .ptr (p.addr d + i)) :: env) := hrel1.bind_fresh hf
  refine ⟨⟨(r, .int 8 (BitVec.ofNat 8 b.toNat)) ::
      (r, .ptr (p.addr d + i)) :: env, mem, next0, "bb1", some "bb0"⟩,
      ?_, rfl, rfl, rfl, hrel2, ?_, ?_⟩
  · exact load_step x r i env mem next0 (p.addr d) b pre0 hptr hi hr'
  · exact justified_of_slice ha hlive (by omega)
  · rw [show (2 : Nat) = 1 + 1 from rfl,
      runFuel_jump (load_step x r i env mem next0 (p.addr d) b pre0 hptr hi hr') 1]
    rw [show (1 : Nat) = 0 + 1 from rfl,
      runFuel_ret (load_exit_step x r i _ mem next0 (p.addr d) b) 0]
    rfl

theorem join_segment {p : Placement} {h : Heap} {mem : Mem} {locals : Locals} {env : Env} (hr : RelatedState p h mem locals env) {c : LocalId} {cv : Bool} {a b : LocalId} {av bv : UInt8} (hc : (c, .scalar (.bool cv)) ∈ locals) (ha : (a, .scalar (.u8 av)) ∈ locals) (hb : (b, .scalar (.u8 bv)) ∈ locals) {r : String} (hf : Fresh r locals) (s : State) (hpc : s.pc = "bb0") (henv : s.env = env) (hmem : s.mem = mem) :
    ∃ s1 s2 : State, step noCalls (joinFunction c a b r) s = .jump s1 ∧ s1.pc = (if cv then "then" else "else") ∧ step noCalls (joinFunction c a b r) s1 = .jump s2 ∧ s2.pc = "join" ∧ s2.mem = mem ∧ s2.next = s.next ∧ RelatedState p h mem locals s2.env ∧ runFuel noCalls 3 (joinFunction c a b r) s = some (.ret (some (if cv then scalarTarget (.u8 av) else scalarTarget (.u8 bv))) mem) := by
  obtain ⟨env0, mem0, next0, pc0, pre0⟩ := s
  dsimp only at henv hmem hpc
  rw [henv]
  rw [hmem]
  rw [hpc]
  cases cv
  · have hcf : lookupName env (paramName c) = some (.int 1 0) := by
      have := hr.scalar c (.bool false) hc
      simpa [scalarTarget] using this
    have hbt : lookupName env (paramName b) = some (.int 8 (BitVec.ofNat 8 bv.toNat)) := by
      have := hr.scalar b (.u8 bv) hb
      simpa [scalarTarget] using this
    refine ⟨⟨env, mem, next0, "else", some "bb0"⟩,
      ⟨env, mem, next0, "join", some "else"⟩, ?_, by simp, ?_, rfl, rfl, rfl, hr, ?_⟩
    · exact join_entry_false c a b r env mem next0 pre0 hcf
    · exact join_else_step c a b r env mem next0
    · rw [show (3 : Nat) = 2 + 1 from rfl,
        runFuel_jump (join_entry_false c a b r env mem next0 pre0 hcf) 2]
      rw [show (2 : Nat) = 1 + 1 from rfl,
        runFuel_jump (join_else_step c a b r env mem next0) 1]
      rw [show (1 : Nat) = 0 + 1 from rfl,
        runFuel_ret (join_join_false c a b r env mem next0 (BitVec.ofNat 8 bv.toNat) hbt) 0]
      simp [scalarTarget, UInt8.toBitVec]
  · have hct : lookupName env (paramName c) = some (.int 1 1) := by
      have := hr.scalar c (.bool true) hc
      simpa [scalarTarget] using this
    have hat : lookupName env (paramName a) = some (.int 8 (BitVec.ofNat 8 av.toNat)) := by
      have := hr.scalar a (.u8 av) ha
      simpa [scalarTarget] using this
    refine ⟨⟨env, mem, next0, "then", some "bb0"⟩,
      ⟨env, mem, next0, "join", some "then"⟩, ?_, by simp, ?_, rfl, rfl, rfl, hr, ?_⟩
    · exact join_entry_true c a b r env mem next0 pre0 hct
    · exact join_then_step c a b r env mem next0
    · rw [show (3 : Nat) = 2 + 1 from rfl,
        runFuel_jump (join_entry_true c a b r env mem next0 pre0 hct) 2]
      rw [show (2 : Nat) = 1 + 1 from rfl,
        runFuel_jump (join_then_step c a b r env mem next0) 1]
      rw [show (1 : Nat) = 0 + 1 from rfl,
        runFuel_ret (join_join_true c a b r env mem next0 (BitVec.ofNat 8 av.toNat) hat) 0]
      simp [scalarTarget, UInt8.toBitVec]

/-! ### Entry scalars -/

private theorem entry_env_lookup (xs : List (LocalId × Zjson.Core.Value))
    (params : List (String × Ty))
    (h : params.map Prod.fst = xs.map (fun kv => paramName kv.1))
    (hnodup : (params.map Prod.fst).Nodup) :
    ∀ (x : LocalId) (v : Zjson.Core.Value), (x, v) ∈ xs →
      lookupName ((params.zip (xs.map (fun kv => scalarTarget kv.2))).map
        (fun pa => (pa.1.1, pa.2))) (paramName x) = some (scalarTarget v) := by
  revert params
  induction xs with
  | nil =>
      intro params h hnodup x v hmem
      simp at hmem
  | cons x0 xs' ih =>
      intro params h hnodup x v hmem
      cases params with
      | nil => simp at h
      | cons p ps =>
          obtain ⟨xl, xv⟩ := x0
          simp only [List.map_cons, List.zip_cons_cons, List.map_map,
            Function.comp_apply] at h ⊢
          obtain ⟨hp1, hps⟩ := List.cons.inj h
          have hnd : (p.1 :: ps.map Prod.fst).Nodup := hnodup
          rw [hp1] at hnd
          rw [List.nodup_cons] at hnd
          have hpsnd : (ps.map Prod.fst).Nodup := hnd.2
          rcases List.mem_cons.mp hmem with hpair | htail
          · obtain ⟨rfl, rfl⟩ := hpair
            rw [hp1]
            exact lookupName_cons_self _ _ _
          · have hne : p.fst ≠ paramName x := by
              rw [hp1]
              intro heq
              apply hnd.1
              rw [hps]
              rw [heq]
              exact List.mem_map_of_mem htail
            rw [lookupName_cons_ne _ _ hne]
            exact ih ps hps hpsnd x v htail

theorem entry_scalar {p : Placement} {h : Heap} {mem : Mem} {next : Nat} (hp : Placed h p mem) (xs : List (LocalId × Zjson.Core.Value)) (params : List (String × Ty)) (args : List Value) (hparams : params.map Prod.fst = xs.map (fun kv => paramName kv.1)) (hargs : args = xs.map (fun kv => scalarTarget kv.2)) (hnodup : (params.map Prod.fst).Nodup) : RelatedState p h mem (xs.map (fun kv => (kv.1, .scalar kv.2))) (EntryState ⟨"", .void, params, []⟩ args mem next).env := by
  refine ⟨hp, ?_, ?_⟩
  · intro x v hmem
    subst hargs
    have := entry_env_lookup xs params hparams hnodup x v (by simpa using hmem)
    simpa [EntryState] using this
  · intro x d hmem
    simp [List.mem_map] at hmem

#print axioms Justified
#print axioms byteImm
#print axioms storeFunction
#print axioms loadFunction
#print axioms joinFunction
#print axioms runFuel_jump
#print axioms runFuel_ret
#print axioms signExtend_ofNat_toNat
#print axioms natToBytes_byte
#print axioms store_find_bb0
#print axioms store_find_bb1
#print axioms load_find_bb0
#print axioms load_find_bb1
#print axioms join_find_bb0
#print axioms join_find_then
#print axioms join_find_else
#print axioms join_find_join
#print axioms gep_eval
#print axioms store_eval
#print axioms store_code
#print axioms store_step
#print axioms store_exit_step
#print axioms readBytes_one_of_readByte
#print axioms loadValue_byte
#print axioms load_eval
#print axioms load_code
#print axioms load_step
#print axioms load_exit_step
#print axioms join_entry_true
#print axioms join_entry_false
#print axioms join_then_step
#print axioms join_else_step
#print axioms join_join_true
#print axioms join_join_false
#print axioms placed_write
#print axioms justified_of_slice
#print axioms store_segment
#print axioms load_segment
#print axioms join_segment
#print axioms entry_env_lookup
#print axioms entry_scalar

end Zjson.Lowering.Rel
