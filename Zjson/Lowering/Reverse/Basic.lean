/-
The emitted in-place reversal body and its execution proof.

The body is the lowered shape of the admitted `reverse` unit: a preheader, a
loop header whose two phis carry the reversed prefix's head and the remaining
chain's head, a body that reads the old link before writing the new one, and a
return of the reversed head. One loop iteration is two control steps (body then
header); the empty header and the exit add one each.
-/

import Zjson.Representation.Reverse
import Zjson.Lowering.Load.Basic
import LeanLLVM.Refinement.Relation

namespace Zjson.Lowering.Reverse

open Zjson.Core (AllocId LocalId)
open Zjson.Semantics.Model
open Zjson.Lowering.Rel
open Zjson.Lowering.Load (targetAddress AdmittedEncoding)
open Zjson.Memory
open Zjson.Representation
open Zjson.Lowering.Emit (paramName)
open Zjson.Surface.Record
open LeanLLVM
open LeanLLVM.Refinement

/-- The emitted reversal: `prev = null; curr = head; while (curr != null) {
next = curr.next; curr.next = prev; prev = curr; curr = next; } return prev;`
as one body. The body block reads `curr.next` before it writes `curr.next`. -/
def emittedReverse : Function where
  name := "reverse"
  retTy := .ptr
  params := [(paramName 0, .ptr)]
  blocks :=
    [{ name := "bb0", instrs := [], term := .br "bb1" },
     { name := "bb1"
       instrs :=
         [.phi "%r0" .ptr [("bb0", .imm .null), ("bb2", .reg "%r1")],
          .phi "%r1" .ptr [("bb0", .reg (paramName 0)), ("bb2", .reg "%r4")],
          .icmpPtr "%r2" .ne (.reg "%r1") (.imm .null)]
       term := .condbr (.reg "%r2") "bb2" "bb3" },
     { name := "bb2"
       instrs :=
         [.gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
          .load "%r4" .ptr (.reg "%r3"),
          .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
          .store .ptr (.reg "%r0") (.reg "%r5")]
       term := .br "bb1" },
     { name := "bb3", instrs := [], term := .ret .ptr (some (.reg "%r0")) }]

theorem emittedReverse_find_bb0 :
    emittedReverse.findBlock "bb0" = some
      { name := "bb0", instrs := [], term := .br "bb1" } := rfl

theorem emittedReverse_find_bb1 :
    emittedReverse.findBlock "bb1" = some
      { name := "bb1"
        instrs :=
          [.phi "%r0" .ptr [("bb0", .imm .null), ("bb2", .reg "%r1")],
           .phi "%r1" .ptr [("bb0", .reg (paramName 0)), ("bb2", .reg "%r4")],
           .icmpPtr "%r2" .ne (.reg "%r1") (.imm .null)]
        term := .condbr (.reg "%r2") "bb2" "bb3" } := rfl

theorem emittedReverse_find_bb2 :
    emittedReverse.findBlock "bb2" = some
      { name := "bb2"
        instrs :=
          [.gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
           .load "%r4" .ptr (.reg "%r3"),
           .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
           .store .ptr (.reg "%r0") (.reg "%r5")]
        term := .br "bb1" } := rfl

theorem emittedReverse_find_bb3 :
    emittedReverse.findBlock "bb3" = some
      { name := "bb3", instrs := [], term := .ret .ptr (some (.reg "%r0")) } := rfl

/-- The instruction census: the entry branch, the header's two phis and null
test, the body's two address computations with the load before the store, and
the return. -/
theorem emittedReverse_instrs :
    emittedReverse.blocks.flatMap (·.instrs) =
      [.phi "%r0" .ptr [("bb0", .imm .null), ("bb2", .reg "%r1")],
       .phi "%r1" .ptr [("bb0", .reg (paramName 0)), ("bb2", .reg "%r4")],
       .icmpPtr "%r2" .ne (.reg "%r1") (.imm .null),
       .gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
       .load "%r4" .ptr (.reg "%r3"),
       .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
       .store .ptr (.reg "%r0") (.reg "%r5")] := rfl

/-! ## Instruction evaluation at the body's blocks -/

/-- The `getelementptr i8` step, at any program counter. -/
private theorem gep_eval_pc (env : Env) (mem : Mem) (next addr i : Nat)
    (r s pc : String) (pre0 : Option String)
    (hptr : lookupName env s = some (.ptr addr)) (hi : i < 2 ^ 63) :
    evalInstr noCalls ⟨env, mem, next, pc, pre0⟩
        (.gep r (.int 8) (.reg s) (.imm (.int 64 i)))
      = some (State.bind ⟨env, mem, next, pc, pre0⟩ r (.ptr (addr + i))) := by
  have hb : evalOperand ⟨env, mem, next, pc, pre0⟩ (.reg s) = some (.ptr addr) :=
    evalOperand_reg_of hptr
  have hs : (BitVec.signExtend 64 (↑i : BitVec 64)).toNat = i := by
    have hcoe : (↑i : BitVec 64) = BitVec.ofNat 64 i := rfl
    rw [hcoe]
    have h : BitVec.signExtend 64 (BitVec.ofNat 64 i) = BitVec.ofNat 64 i := by simp
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [evalInstr_gep_i8 hb rfl (by rw [hs]; exact hi), hs]


/-- The `load ptr` at a computed field address, at any program counter. -/
private theorem load_ptr_eval_pc (env : Env) (mem : Mem) (next addr : Nat)
    (r pc : String) (pre0 : Option String) (bs : List UInt8)
    (hread : readBytes mem addr 8 = some bs) :
    evalInstr noCalls ⟨(r, .ptr addr) :: env, mem, next, pc, pre0⟩
        (.load r .ptr (.reg r))
      = some ⟨(r, .ptr (bytesToNat bs)) :: (r, .ptr addr) :: env,
              mem, next, pc, pre0⟩ := by
  have hp : evalOperand ⟨(r, .ptr addr) :: env, mem, next, pc, pre0⟩ (.reg r) = some (.ptr addr) := by
    simp only [evalOperand, lookupName_cons_self]
  simp only [evalInstr, hp, loadValue, hread, State.bind]


/-- The `load ptr` at a computed field address, with the destination and the
address register distinct. -/
private theorem load_ptr_eval_reg (env : Env) (mem : Mem) (next addr : Nat)
    (r s pc : String) (pre0 : Option String) (bs : List UInt8)
    (hptr : lookupName env s = some (.ptr addr))
    (hread : readBytes mem addr 8 = some bs) :
    evalInstr noCalls ⟨env, mem, next, pc, pre0⟩
        (.load r .ptr (.reg s))
      = some ⟨(r, .ptr (bytesToNat bs)) :: env, mem, next, pc, pre0⟩ := by
  have hp : evalOperand ⟨env, mem, next, pc, pre0⟩ (.reg s) = some (.ptr addr) :=
    evalOperand_reg_of hptr
  simp only [evalInstr, hp, loadValue, hread, State.bind]

/-- The `store ptr` of a register value to a computed field address. -/
private theorem store_ptr_eval_pc {env : Env} {mem : Mem} {next : Nat} {pc : String}
    {pre0 : Option String} {rv av : String} {addr prev : Nat}
    (ha : lookupName env av = some (.ptr addr))
    (hv : lookupName env rv = some (.ptr prev)) :
    evalInstr noCalls ⟨env, mem, next, pc, pre0⟩
        (.store .ptr (.reg rv) (.reg av))
      = some ⟨env, writeBytes mem addr (natToBytes prev 8), next, pc, pre0⟩ := by
  have hva : evalOperand ⟨env, mem, next, pc, pre0⟩ (.reg rv) = some (.ptr prev) :=
    evalOperand_reg_of hv
  have hpa : evalOperand ⟨env, mem, next, pc, pre0⟩ (.reg av) = some (.ptr addr) :=
    evalOperand_reg_of ha
  simp only [evalInstr, hva, hpa, storeValue]


/-- The body's four instructions: both field addresses lie at the node's
`nextOffset`, the old link is loaded through the first, and the new link is
written through the second. -/
private theorem reverse_body_code (env : Env) (mem : Mem) (next curr prev : Nat)
    (pre0 : Option String) (bs : List UInt8)
    (h1 : lookupName env "%r1" = some (.ptr curr))
    (h0 : lookupName env "%r0" = some (.ptr prev))
    (hread : readBytes mem (curr + nextOffset) 8 = some bs) :
    denoteCode noCalls
      [.gep "%r3" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
       .load "%r4" .ptr (.reg "%r3"),
       .gep "%r5" (.int 8) (.reg "%r1") (.imm (.int 64 nextOffset)),
       .store .ptr (.reg "%r0") (.reg "%r5")]
      ⟨env, mem, next, "bb2", pre0⟩
      = some ⟨("%r5", .ptr (curr + nextOffset)) ::
              ("%r4", .ptr (bytesToNat bs)) ::
              ("%r3", .ptr (curr + nextOffset)) :: env,
             writeBytes mem (curr + nextOffset) (natToBytes prev 8),
             next, "bb2", pre0⟩ := by
  have hold : nextOffset < 2 ^ 63 := by decide
  have hg1 := gep_eval_pc env mem next curr nextOffset "%r3" "%r1" "bb2" pre0 h1 hold
  have hld : evalInstr noCalls
      ⟨("%r3", .ptr (curr + nextOffset)) :: env, mem, next, "bb2", pre0⟩
      (.load "%r4" .ptr (.reg "%r3"))
      = some ⟨("%r4", .ptr (bytesToNat bs)) ::
              ("%r3", .ptr (curr + nextOffset)) :: env,
              mem, next, "bb2", pre0⟩ :=
    load_ptr_eval_reg (("%r3", .ptr (curr + nextOffset)) :: env) mem next
      (curr + nextOffset) "%r4" "%r3" "bb2" pre0 bs
      (lookupName_cons_self "%r3" (.ptr (curr + nextOffset)) env) hread
  have hg2 := gep_eval_pc
    (("%r4", .ptr (bytesToNat bs)) :: ("%r3", .ptr (curr + nextOffset)) :: env)
    mem next curr nextOffset "%r5" "%r1" "bb2" pre0
    (by rw [lookupName_cons_ne _ _ (by decide : ("%r4" : String) ≠ "%r1"),
            lookupName_cons_ne _ _ (by decide : ("%r3" : String) ≠ "%r1"), h1])
    hold
  have hst : evalInstr noCalls
      ⟨("%r5", .ptr (curr + nextOffset)) ::
       ("%r4", .ptr (bytesToNat bs)) ::
       ("%r3", .ptr (curr + nextOffset)) :: env, mem, next, "bb2", pre0⟩
      (.store .ptr (.reg "%r0") (.reg "%r5"))
      = some ⟨("%r5", .ptr (curr + nextOffset)) ::
              ("%r4", .ptr (bytesToNat bs)) ::
              ("%r3", .ptr (curr + nextOffset)) :: env,
             writeBytes mem (curr + nextOffset) (natToBytes prev 8),
             next, "bb2", pre0⟩ :=
    store_ptr_eval_pc
      (ha := lookupName_cons_self "%r5" (.ptr (curr + nextOffset))
        (("%r4", .ptr (bytesToNat bs)) :: ("%r3", .ptr (curr + nextOffset)) :: env))
      (hv := by
        rw [lookupName_cons_ne _ _ (by decide : ("%r5" : String) ≠ "%r0"),
            lookupName_cons_ne _ _ (by decide : ("%r4" : String) ≠ "%r0"),
            lookupName_cons_ne _ _ (by decide : ("%r3" : String) ≠ "%r0"), h0])
  simp only [denoteCode, denoteRun, State.bindAll, hg1, hld, hg2, hst, State.bind]


/-- The preheader: one branch to the loop header. -/
theorem reverse_entry_step {env : Env} {mem : Mem} {next : Nat} {pre : Option String} :
    step noCalls emittedReverse ⟨env, mem, next, "bb0", pre⟩ =
      .jump ⟨env, mem, next, "bb1", some "bb0"⟩ := by
  simp only [step, emittedReverse_find_bb0, denoteCode, denoteRun, State.bindAll]
  simp [execTerm]


/-- The first header execution from the entry block's branch. -/
theorem reverse_header_entry_step {addr next : Nat} {mem : Mem} :
    step noCalls emittedReverse
      ⟨[(paramName 0, .ptr addr)], mem, next, "bb1", some "bb0"⟩ =
      .jump ⟨[("%r2", .int 1 (BitVec.ofBool (addr ≠ nullAddress))),
        ("%r1", .ptr addr), ("%r0", .ptr nullAddress),
        (paramName 0, .ptr addr)],
        mem, next, (if addr ≠ nullAddress then "bb2" else "bb3"), some "bb1"⟩ := by
  have hsel0 : phiSelect (⟨[(paramName 0, .ptr addr)], mem, next, "bb1", some "bb0"⟩ : State)
      [("bb0", .imm .null), ("bb2", .reg "%r1")] = some (.ptr 0) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue]
  have hsel1 : phiSelect (⟨[(paramName 0, .ptr addr)], mem, next, "bb1", some "bb0"⟩ : State)
      [("bb0", .reg (paramName 0)), ("bb2", .reg "%r4")] = some (.ptr addr) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue, lookupName_cons_self]
  simp only [step, emittedReverse_find_bb1, nullAddress]
  by_cases h : addr = 0
  · subst h
    simp [denoteCode, denoteRun, hsel0, hsel1, State.bindAll, State.bind, execTerm,
      evalInstr, evalOperand, evalICmpPtr, lookupName_cons_self, Const.toValue,
      BitVec.ofBool]
  · simp [denoteCode, denoteRun, hsel0, hsel1, State.bindAll, State.bind, execTerm,
      evalInstr, evalOperand, evalICmpPtr, lookupName_cons_self, Const.toValue,
      BitVec.ofBool, h]


/-- The first header execution: the entry phis select null and the head, the
null test is true exactly at a nonzero placed head, and the branch reaches the
body. -/
theorem reverse_first_header {codec : PointerCodec} {p : Placement} {h : Heap}
    {mem0 : Mem} {head : Loc} {xs : List UInt32} {ns : List Loc} {addr nextAlloc : Nat}
    (hpre : ReversalPre codec p h head xs ns [.ptr addr] mem0 nextAlloc)
    (haddr : addr = p.base head.alloc + head.off) :
    ∃ s, step noCalls emittedReverse
        ⟨[(paramName 0, .ptr addr)], mem0, nextAlloc, "bb1", some "bb0"⟩ = .jump s ∧
      ReverseHead codec p h mem0 xs ns [] [] xs ns h s := by
  obtain ⟨-, hplaced, henc, hvalid, hnz, hcodec⟩ := hpre
  have hopt : optHead ns = some head := (ListEnc_head henc).symm
  have hhead_mem : head ∈ ns := by
    cases ns with
    | nil => simp [optHead] at hopt
    | cons k ks =>
        simp only [optHead, Option.some.injEq] at hopt
        subst hopt
        exact List.mem_cons_self
  have hne_ns : ns ≠ [] := by
    intro hnil
    rw [hnil] at hopt
    simp [optHead] at hopt
  have hne_addr : addr ≠ nullAddress := by
    rw [haddr]
    exact hnz head hhead_mem
  have hta : targetAddress p (optHead ns) = addr := by
    rw [hopt]
    exact haddr.symm
  refine ⟨⟨[("%r2", .int 1 (BitVec.ofBool (addr ≠ nullAddress))),
      ("%r1", .ptr addr), ("%r0", .ptr nullAddress), (paramName 0, .ptr addr)],
      mem0, nextAlloc, (if addr ≠ nullAddress then "bb2" else "bb3"), some "bb1"⟩, ?_, ?_⟩
  · exact reverse_header_entry_step
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hne_addr, hne_ns]
    · rfl
    · rw [lookupName_cons_ne _ _ (by decide : ("%r2" : String) ≠ "%r0"),
          lookupName_cons_ne _ _ (by decide : ("%r1" : String) ≠ "%r0")]
      rfl
    · rw [hta]
      rw [lookupName_cons_ne _ _ (by decide : ("%r2" : String) ≠ "%r1"),
          lookupName_cons_self]
    · rw [hta]
      exact lookupName_cons_self "%r2" _ _
    · exact hplaced
    · simp [reverseHeapAux]
    · exact hvalid
    · exact hcodec
    · exact (ListRep_nil_holds _).mpr trivial
    · rw [hopt]
      exact henc
    · exact fun l hl _ => Footprint.mem_empty l hl
    · rfl
    · rfl
    · intro a _
      rfl


/-- Every access the body makes at a ghost node's link field lies inside one
live allocation's placed extent: the placement covers the node's allocation and
`NodeValid` puts the whole link field inside it. -/
private theorem reverse_body_justified {hcur : Heap} {p : Placement} {mem : Mem}
    {ns : List Loc} {n : Loc} (hplaced : Placed hcur p mem)
    (hvalid : NodeValid hcur ns) (hn : n ∈ ns) :
    Justified hcur p (nextAddr p n) nextSize := by
  have hns : nextSize = 8 := rfl
  have hmem : (⟨n.alloc, n.off + nextOffset + (nextSize - 1)⟩ : Loc) ∈ nodeFootprint n := by
    show _ ∈ (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
              (Footprint.range n.alloc (n.off + nextOffset) nextSize)
    rw [Footprint.mem_union]
    right
    rw [Footprint.mem_range_iff]
    refine ⟨rfl, ?_, ?_⟩
    · show n.off + nextOffset ≤ n.off + nextOffset + (nextSize - 1)
      exact Nat.le_add_right _ _
    · show n.off + nextOffset + (nextSize - 1) < n.off + nextOffset + nextSize
      have hp : nextSize ≠ 0 := by rw [hns]; decide
      exact Nat.add_lt_add_left (Nat.sub_one_lt hp) (n.off + nextOffset)
  obtain ⟨a, ha, hlt⟩ := hvalid n hn _ hmem
  have hlt' : n.off + nextOffset + (nextSize - 1) < a.extent := hlt
  refine ⟨n.alloc, a, n.off + nextOffset, (hplaced.covers n.alloc).mpr ⟨a, ha⟩, ha, ?_, ?_⟩
  · show (n.off + nextOffset) + nextSize ≤ a.extent
    rw [hns] at hlt' ⊢
    exact Nat.succ_le_of_lt hlt'
  · show p.base n.alloc + n.off + nextOffset = p.base n.alloc + (n.off + nextOffset)
    omega

/-- A store at a ghost node's link field changes no address outside the ghost
link fields. -/
private theorem reverse_store_frame {p : Placement} {ns : List Loc} {mem0 mem : Mem}
    {n : Loc} {bs : List UInt8} (hn : n ∈ ns) (hlen : bs.length ≤ nextSize)
    (hframe : LinkFrame p ns mem0 mem) :
    LinkFrame p ns mem0 (writeBytes mem (nextAddr p n) bs) := by
  intro a ha
  have hout : a < nextAddr p n ∨ nextAddr p n + bs.length ≤ a := by
    by_cases hlt : a < nextAddr p n
    · exact Or.inl hlt
    · right
      have hge : nextAddr p n ≤ a := Nat.le_of_not_lt hlt
      have hnot := ha n hn
      omega
  rw [readByte_writeBytes_outside mem bs (start := nextAddr p n) (addr := a) hout]
  exact hframe a ha

/-- The body: the old link is read at the placed field and the new link is
written to it, with every access justified, and the state is at the header with
the body as predecessor. -/
theorem reverse_body_step {codec : PointerCodec} {p : Placement} {h0 : Heap}
    {mem0 : Mem} {xs : List UInt32} {ns : List Loc} {donePayloads : List UInt32}
    {doneNodes : List Loc} {x : UInt32} {todoPayloads : List UInt32} {n : Loc}
    {todoNodes : List Loc} {hcur : Heap} {s : State}
    (hinv : ReverseHead codec p h0 mem0 xs ns donePayloads doneNodes
      (x :: todoPayloads) (n :: todoNodes) hcur s) :
    ∃ (bs : List UInt8) (q : Option Loc) (s1 : State),
      readBytes s.mem (nextAddr p n) codec.width = some bs ∧
      AdmittedEncoding codec p bs q ∧
      step noCalls emittedReverse s = .jump s1 ∧
      s1.pc = "bb1" ∧ s1.pre = some "bb2" ∧
      lookupName s1.env "%r1" = some (.ptr (targetAddress p (some n))) ∧
      lookupName s1.env "%r4" = some (.ptr (targetAddress p q)) ∧
      s1.mem = writeBytes s.mem (nextAddr p n) (reverseBytes p (optHead doneNodes)) ∧
      Justified hcur p (nextAddr p n) nextSize ∧
      LinkFrame p ns mem0 s1.mem := by
  obtain ⟨env, mem, next, pc, pre⟩ := s
  have hpc : pc = "bb2" := by simpa using hinv.pc
  have hcurr : lookupName env "%r1" = some (.ptr (targetAddress p (some n))) := by
    simpa [optHead] using hinv.curr_reg
  have hprev : lookupName env "%r0" =
      some (.ptr (targetAddress p (optHead doneNodes))) := hinv.prev_reg
  have hwide : codec.width = nextSize := hinv.codec_places.1
  have htodo : ListEnc codec p (some n) (x :: todoPayloads) (n :: todoNodes) mem := by
    simpa [optHead] using hinv.todo_enc
  obtain ⟨-, bs, q, hread, henc, hnf, htail, hdisj_tail⟩ := ListEnc_cons_split htodo
  have hnext : nextAddr p n = targetAddress p (some n) + nextOffset := by
    simp [nextAddr, targetAddress]
  have hread8 : readBytes mem (targetAddress p (some n) + nextOffset) 8 = some bs := by
    have h := hread
    rw [hnext, hwide] at h
    exact h
  have hbody := reverse_body_code env mem next (targetAddress p (some n))
    (targetAddress p (optHead doneNodes)) pre bs hcurr hprev hread8
  have hn_ns : n ∈ ns := by
    rw [← hinv.node_split]
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hlen : (reverseBytes p (optHead doneNodes)).length ≤ nextSize := by
    simp [reverseBytes, natToBytes_length]
  refine ⟨bs, q, ⟨("%r5", .ptr (targetAddress p (some n) + nextOffset)) ::
      ("%r4", .ptr (targetAddress p q)) ::
      ("%r3", .ptr (targetAddress p (some n) + nextOffset)) :: env,
      writeBytes mem (nextAddr p n) (reverseBytes p (optHead doneNodes)),
      next, "bb1", some "bb2"⟩, hread, henc, ?_, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · subst hpc
    simp only [step, emittedReverse_find_bb2]
    rw [hbody]
    simp only [henc.2, execTerm, reverseBytes, nextSize, hnext]
  · rw [lookupName_cons_ne _ _ (by decide : ("%r5" : String) ≠ "%r1"),
        lookupName_cons_ne _ _ (by decide : ("%r4" : String) ≠ "%r1"),
        lookupName_cons_ne _ _ (by decide : ("%r3" : String) ≠ "%r1")]
    exact hcurr
  · rw [lookupName_cons_ne _ _ (by decide : ("%r5" : String) ≠ "%r4")]
    exact lookupName_cons_self "%r4" _ _
  · exact reverse_body_justified hinv.placed hinv.node_valid hn_ns
  · exact reverse_store_frame hn_ns hlen hinv.frame

theorem runFuel_jump {calls : Calls} {f : Function} {s s' : State}
    (h : step calls f s = .jump s') (n : Nat) :
    runFuel calls (n + 1) f s = runFuel calls n f s' := by
  simp only [runFuel, h]

theorem runFuel_ret {calls : Calls} {f : Function} {s s' : State} {v : Option Value}
    (h : step calls f s = .ret v s') (n : Nat) :
    runFuel calls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, h]

/-- A header execution on the body's back edge: the two latch phis select the
current node and its old successor, and the null test is on that successor. -/
theorem reverse_header_latch_step {env : Env} {mem : Mem} {next curr nextv : Nat}
    (h1 : lookupName env "%r1" = some (.ptr curr))
    (h4 : lookupName env "%r4" = some (.ptr nextv)) :
    step noCalls emittedReverse ⟨env, mem, next, "bb1", some "bb2"⟩ =
      .jump ⟨[("%r2", .int 1 (BitVec.ofBool (nextv ≠ nullAddress))),
        ("%r1", .ptr nextv), ("%r0", .ptr curr)] ++ env,
        mem, next, (if nextv ≠ nullAddress then "bb2" else "bb3"), some "bb1"⟩ := by
  have hsel0 : phiSelect (⟨env, mem, next, "bb1", some "bb2"⟩ : State)
      [("bb0", .imm .null), ("bb2", .reg "%r1")] = some (.ptr curr) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue, h1]
  have hsel1 : phiSelect (⟨env, mem, next, "bb1", some "bb2"⟩ : State)
      [("bb0", .reg (paramName 0)), ("bb2", .reg "%r4")] = some (.ptr nextv) := by
    simp [phiSelect, phiIncoming, evalOperand, Const.toValue, h4]
  simp only [step, emittedReverse_find_bb1, nullAddress]
  by_cases h : nextv = 0
  · subst h
    simp [denoteCode, denoteRun, hsel0, hsel1, State.bindAll, State.bind, execTerm,
      evalInstr, evalOperand, evalICmpPtr, lookupName_cons_self, Const.toValue,
      BitVec.ofBool]
  · simp [denoteCode, denoteRun, hsel0, hsel1, State.bindAll, State.bind, execTerm,
      evalInstr, evalOperand, evalICmpPtr, lookupName_cons_self, Const.toValue,
      BitVec.ofBool, h]


/-- The exit block returns the reversed head. -/
theorem reverse_exit_step {env : Env} {mem : Mem} {next prev : Nat}
    (h0 : lookupName env "%r0" = some (.ptr prev)) :
    step noCalls emittedReverse ⟨env, mem, next, "bb3", some "bb1"⟩ =
      .ret (some (.ptr prev)) ⟨env, mem, next, "bb3", some "bb1"⟩ := by
  simp only [step, emittedReverse_find_bb3, denoteCode, denoteRun, State.bindAll]
  simp [execTerm, evalOperand, h0]


/-- A node's placed address is not the reserved null address: the codec decodes
the null encoding to `none` and the node's own encoding to that node. -/
private theorem placedNonzero_of_codec {codec : PointerCodec} {p : Placement}
    {ns : List Loc} (hc : CodecPlacesOn codec p ns) {m : Loc} (hm : m ∈ ns) :
    p.base m.alloc + m.off ≠ nullAddress := by
  intro h
  have h1 := hc.2.2 m hm
  have h2 := hc.2.1
  rw [h] at h1
  rw [h2] at h1
  cases h1

/-- The head of a nonempty ghost sequence is one of its elements. -/
private theorem mem_of_optHead {ns : List Loc} {m : Loc} (h : optHead ns = some m) :
    m ∈ ns := by
  cases ns with
  | nil => simp [optHead] at h
  | cons k ks =>
      simp only [optHead, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self

/-- Footprint membership is monotone in the node sequence. -/
private theorem listFootprint_mono {a b : List Loc} (h : ∀ l, l ∈ a → l ∈ b) :
    ∀ l, l ∈ listFootprint a → l ∈ listFootprint b := by
  intro l hl
  obtain ⟨m, hm, hml⟩ := mem_listFootprint.mp hl
  exact mem_listFootprint.mpr ⟨m, h m hm, hml⟩

/-- A write at a node's link field leaves the target image of a footprint that
is disjoint from that node's footprint alone. -/
private theorem link_write_image_disjoint {hcur : Heap} {p : Placement} {mem : Mem}
    {ns : List Loc} {fp : Footprint} {n : Loc} {bs : List UInt8}
    (hplaced : Placed hcur p mem) (hvalid : NodeValid hcur ns)
    (hn : n ∈ ns) (hfp_ns : ∀ l, l ∈ fp → l ∈ listFootprint ns)
    (hnfp : (nodeFootprint n).Disjoint fp)
    (hlen : bs.length ≤ nextSize) :
    ∀ a, imageFootprint p fp a →
      ¬ (nextAddr p n ≤ a ∧ a < nextAddr p n + bs.length) := by
  rintro a ⟨l, hl, rfl⟩ ⟨hlo, hhi⟩
  have hk_lt : p.base l.alloc + l.off - nextAddr p n < bs.length :=
    Nat.sub_lt_right_of_lt_add hlo (Nat.lt_of_lt_of_eq hhi (Nat.add_comm _ _))
  have hk_le : p.base l.alloc + l.off - nextAddr p n < nextSize :=
    Nat.lt_of_lt_of_le hk_lt hlen
  have hkey : p.base l.alloc + l.off =
      nextAddr p n + (p.base l.alloc + l.off - nextAddr p n) :=
    (Nat.add_sub_of_le hlo).symm
  obtain ⟨al, hal, hlt_l⟩ := footprintValid_listFootprint hvalid l (hfp_ns l hl)
  have hlink_fp :
      (⟨n.alloc, n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n)⟩ : Loc) ∈
        nodeFootprint n := by
    show _ ∈ (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
              (Footprint.range n.alloc (n.off + nextOffset) nextSize)
    rw [Footprint.mem_union]
    right
    rw [Footprint.mem_range_iff]
    exact ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hk_le _⟩
  obtain ⟨an, han, hn_ext⟩ := footprintValid_listFootprint hvalid _
    (mem_listFootprint.mpr ⟨n, hn, hlink_fp⟩)
  have hshift :
      (p.base n.alloc + n.off + nextOffset) + (p.base l.alloc + l.off - nextAddr p n) =
        p.base n.alloc + (n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n)) := by
    rw [Nat.add_assoc (p.base n.alloc + n.off) nextOffset
        (p.base l.alloc + l.off - nextAddr p n),
      Nat.add_assoc (p.base n.alloc) n.off
        (nextOffset + (p.base l.alloc + l.off - nextAddr p n)),
      ← Nat.add_assoc n.off nextOffset (p.base l.alloc + l.off - nextAddr p n)]
  by_cases halloc : l.alloc = n.alloc
  · refine hnfp l ?_ hl
    show l ∈ nodeFootprint n
    rw [show nodeFootprint n =
      (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
        (Footprint.range n.alloc (n.off + nextOffset) nextSize) from rfl, Footprint.mem_union]
    right
    rw [Footprint.mem_range_iff]
    have hoff : l.off = n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n) := by
      have h2 : p.base n.alloc + l.off =
          p.base n.alloc + (n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n)) := by
        calc p.base n.alloc + l.off = p.base l.alloc + l.off := by rw [halloc]
          _ = nextAddr p n + (p.base l.alloc + l.off - nextAddr p n) := hkey
          _ = (p.base n.alloc + n.off + nextOffset) +
                (p.base l.alloc + l.off - nextAddr p n) := by rw [nextAddr]
          _ = p.base n.alloc +
                (n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n)) := hshift
      exact Nat.add_left_cancel h2
    refine ⟨halloc, ?_, ?_⟩
    · rw [hoff]
      exact Nat.le_add_right _ _
    · rw [hoff]
      exact Nat.add_lt_add_left hk_le _
  · refine hplaced.separated l.alloc n.alloc al an
      ((hplaced.covers l.alloc).mpr ⟨al, hal⟩)
      ((hplaced.covers n.alloc).mpr ⟨an, han⟩) halloc hal han
      l.off hlt_l (n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n)) hn_ext ?_
    calc p.base l.alloc + l.off = nextAddr p n + (p.base l.alloc + l.off - nextAddr p n) := hkey
      _ = (p.base n.alloc + n.off + nextOffset) +
            (p.base l.alloc + l.off - nextAddr p n) := by rw [nextAddr]
      _ = p.base n.alloc +
            (n.off + nextOffset + (p.base l.alloc + l.off - nextAddr p n)) := hshift

/-- One iteration of the loop: the body step followed by the header step lands
in the invariant for the shortened todo chain and the lengthened done chain. -/
theorem reverse_step {codec : PointerCodec} {p : Placement} {h0 : Heap} {mem0 : Mem}
    {xs : List UInt32} {ns : List Loc} {donePayloads : List UInt32} {doneNodes : List Loc}
    {x : UInt32} {todoPayloads : List UInt32} {n : Loc} {todoNodes : List Loc}
    {hcur : Heap} {s : State}
    (hinv : ReverseHead codec p h0 mem0 xs ns donePayloads doneNodes
      (x :: todoPayloads) (n :: todoNodes) hcur s) :
    ∃ (mid s' : State),
      step noCalls emittedReverse s = .jump mid ∧
      step noCalls emittedReverse mid = .jump s' ∧
      ReverseHead codec p h0 mem0 xs ns (x :: donePayloads) (n :: doneNodes)
        todoPayloads todoNodes (nextWrite p hcur n (optHead doneNodes)) s' := by
  obtain ⟨bs, q, s1, hread, henc, hstep1, hpc1, hpre1, hreg1, hreg4, hmem1, hjust,
    hframe1⟩ := reverse_body_step hinv
  -- re-split the todo encoding to recover its tail and head
  have htodo : ListEnc codec p (some n) (x :: todoPayloads) (n :: todoNodes) s.mem := by
    simpa [optHead] using hinv.todo_enc
  obtain ⟨-, bs0, q0, hread0, henc0, hnf, htail, hdisj_tail⟩ := ListEnc_cons_split htodo
  have hbs : bs0 = bs := by
    have h : some bs0 = some bs := by rw [← hread0, ← hread]
    exact Option.some.inj h
  have hq : q0 = q := by
    have h1 : codec.decode bs0 = some q0 := henc0.1
    rw [hbs, henc.1] at h1
    exact (Option.some.inj h1).symm
  rw [hq] at hnf htail hdisj_tail
  have hq_head : q = optHead todoNodes := ListEnc_head htail
  have hwide : codec.width = nextSize := hinv.codec_places.1
  have hn_ns : n ∈ ns := by
    rw [← hinv.node_split]
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hvalid_single : NodeValid hcur [n] := by
    intro l hl
    rw [List.mem_singleton] at hl
    rw [hl]
    exact hinv.node_valid n hn_ns
  have hlen : (reverseBytes p (optHead doneNodes)).length ≤ nextSize := by
    simp [reverseBytes, natToBytes_length]
  -- the latch step from the body's exit state
  obtain ⟨env, mem, next, pc, pre⟩ := s1
  have hmem1' : mem = writeBytes s.mem (nextAddr p n) (reverseBytes p (optHead doneNodes)) :=
    hmem1
  subst hpc1
  subst hpre1
  have hlatch := reverse_header_latch_step (env := env) (mem := mem) (next := next)
    (curr := targetAddress p (some n)) (nextv := targetAddress p q) hreg1 hreg4
  -- image disjointness of the write window with both other chain footprints
  have hnfp_done : (nodeFootprint n).Disjoint (listFootprint doneNodes) := by
    intro l hl hq'
    exact hinv.disjoint l hq' (mem_listFootprint.mpr ⟨n, List.mem_cons_self, hl⟩)
  have hnfp_todo : (nodeFootprint n).Disjoint (listFootprint todoNodes) := by
    have h := hdisj_tail
    rw [nodeFields_fp] at h
    exact h
  have hfp_done : ∀ l, l ∈ listFootprint doneNodes → l ∈ listFootprint ns :=
    listFootprint_mono (by
      intro l hl
      rw [← hinv.node_split]
      exact List.mem_append.mpr (Or.inl (List.mem_reverse.mpr hl)))
  have hfp_todo : ∀ l, l ∈ listFootprint todoNodes → l ∈ listFootprint ns :=
    listFootprint_mono (by
      intro l hl
      rw [← hinv.node_split]
      exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem n hl)))
  have hsep_done : ∀ a, imageFootprint p (listFootprint doneNodes) a →
      ¬ (nextAddr p n ≤ a ∧ a < nextAddr p n + (reverseBytes p (optHead doneNodes)).length) :=
    link_write_image_disjoint hinv.placed hinv.node_valid hn_ns hfp_done hnfp_done hlen
  have hsep_todo : ∀ a, imageFootprint p (listFootprint todoNodes) a →
      ¬ (nextAddr p n ≤ a ∧ a < nextAddr p n + (reverseBytes p (optHead doneNodes)).length) :=
    link_write_image_disjoint hinv.placed hinv.node_valid hn_ns hfp_todo hnfp_todo hlen
  -- the two chain assertions survive the write
  have hdone' : (ListRep (optHead doneNodes) donePayloads doneNodes).holds
      (sourceMemOfMem codec p mem) := by
    rw [hmem1']
    exact ListRep_frame_writeBytes hinv.done_holds hwide.symm hsep_done
  have htail' : ListEnc codec p q todoPayloads todoNodes mem := by
    rw [hmem1']
    exact ListEnc_frame htail hwide.symm hsep_todo rfl
  -- the new node's fields at the written memory
  have hnf_new : (NodeFields n x (optHead doneNodes)).holds
      (sourceMemOfMem codec p mem) := by
    have hparts := (nodeFields_holds_iff n x q (sourceMemOfMem codec p s.mem)).mp hnf
    obtain ⟨hscalar, hpointer, -⟩ := hparts
    rw [nodeFields_holds_iff]
    refine ⟨?_, ?_, nodeFields_disjoint n x (optHead doneNodes)⟩
    · intro k hk
      have hk4 : k < payloadSize := by simpa [u32Bytes_length] using hk
      show readByte mem (p.base n.alloc + (n.off + payloadOffset + k)) =
        some ((u32Bytes x)[k]'hk)
      rw [hmem1']
      rw [readByte_writeBytes_below s.mem (reverseBytes p (optHead doneNodes))
        (start := nextAddr p n)
        (addr := p.base n.alloc + (n.off + payloadOffset + k)) (by
          rw [nextAddr]
          have h1 : payloadOffset + k < nextOffset := by
            have h2 : payloadOffset + payloadSize ≤ nextOffset := payload_fits_before_next
            omega
          rw [Nat.add_assoc n.off payloadOffset k,
            Nat.add_assoc (p.base n.alloc) n.off nextOffset]
          exact Nat.add_lt_add_left (Nat.add_lt_add_left h1 n.off) (p.base n.alloc))]
      exact hscalar k hk
    · show (readBytes mem (p.base n.alloc + (n.off + nextOffset)) codec.width).bind
        codec.decode = some (optHead doneNodes)
      rw [hmem1']
      have hlenw : (reverseBytes p (optHead doneNodes)).length = codec.width := by
        simp [reverseBytes, natToBytes_length, hwide]
      rw [show p.base n.alloc + (n.off + nextOffset) = nextAddr p n from
          (Nat.add_assoc (p.base n.alloc) n.off nextOffset).symm, ← hlenw]
      rw [readBytes_writeBytes_same s.mem (reverseBytes p (optHead doneNodes))]
      refine CodecPlacesOn_target hinv.codec_places ?_
      intro m hm
      rw [← hinv.node_split]
      exact List.mem_append.mpr (Or.inl (List.mem_reverse.mpr (mem_of_optHead hm)))
  -- the new invariants
  have hdisj_new : (listFootprint (n :: doneNodes)).Disjoint (listFootprint todoNodes) := by
    intro l hl hq'
    rw [listFootprint_cons, Footprint.mem_union] at hl
    rcases hl with hl | hl
    · exact hnfp_todo l hl hq'
    · refine hinv.disjoint l hl ?_
      rw [listFootprint_cons, Footprint.mem_union]
      exact Or.inr hq'
  have hguard_ne : targetAddress p (optHead todoNodes) ≠ nullAddress ↔ todoNodes ≠ [] := by
    constructor
    · intro hne hnil
      rw [hnil] at hne
      exact hne (by simp [optHead, targetAddress])
    · intro hne
      cases todoNodes with
      | nil => exact absurd rfl hne
      | cons m ms =>
          have hm_ns : m ∈ ns := by
            rw [← hinv.node_split]
            exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem n List.mem_cons_self))
          show p.base m.alloc + m.off ≠ nullAddress
          exact placedNonzero_of_codec hinv.codec_places hm_ns
  refine ⟨⟨env, mem, next, "bb1", some "bb2"⟩,
    ⟨("%r2", .int 1 (BitVec.ofBool (targetAddress p q ≠ nullAddress))) ::
      ("%r1", .ptr (targetAddress p q)) ::
      ("%r0", .ptr (targetAddress p (some n))) :: env,
      mem, next, (if targetAddress p q ≠ nullAddress then "bb2" else "bb3"), some "bb1"⟩,
    hstep1, hlatch, ?_⟩
  -- the invariant at the latch state
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hinv.codec_places, ?_, ?_, hdisj_new, ?_, ?_,
    hframe1⟩
  · -- pc
    rw [hq_head]
    by_cases hnil : todoNodes = []
    · subst hnil
      simp [optHead, targetAddress]
    · have hne : targetAddress p (optHead todoNodes) ≠ nullAddress := hguard_ne.mpr hnil
      rw [ite_eq_left hne, ite_eq_right hnil]
  · -- prev_reg
    rw [lookupName_cons_ne _ _ (by decide : ("%r2" : String) ≠ "%r0"),
      lookupName_cons_ne _ _ (by decide : ("%r1" : String) ≠ "%r0")]
    exact lookupName_cons_self "%r0" _ _
  · -- curr_reg
    rw [lookupName_cons_ne _ _ (by decide : ("%r2" : String) ≠ "%r1"), ← hq_head]
    exact lookupName_cons_self "%r1" _ _
  · -- guard
    rw [← hq_head]
    exact lookupName_cons_self "%r2" _ _
  · -- placed
    rw [hmem1']
    exact reverseHeapAux_placed hinv.placed hvalid_single hjust (optHead doneNodes)
  · -- heap_eq
    rw [List.reverse_cons, hinv.heap_eq, ← lastOpt_none_reverse doneNodes,
      ← reverseHeapAux_append_single p h0 none doneNodes.reverse n]
  · -- node_valid
    exact NodeValid_nextWrite hinv.node_valid (optHead doneNodes)
  · -- done_holds
    show (ListRep (some n) (x :: donePayloads) (n :: doneNodes)).holds
      (sourceMemOfMem codec p mem)
    exact ListRep_cons_fold rfl ⟨hnf_new, hdone',
      by simpa [nodeFields_fp, ListRep_fp] using hnfp_done⟩
  · -- todo_enc
    show ListEnc codec p (optHead todoNodes) todoPayloads todoNodes mem
    rw [← hq_head]
    exact htail'
  · -- payload_split
    rw [List.reverse_cons, List.append_assoc, ← hinv.payload_split]
    rfl
  · -- node_split
    rw [List.reverse_cons, List.append_assoc, ← hinv.node_split]
    rfl

/-- Distinct nodes of a represented list have disjoint node footprints. -/
private theorem ListRep_nodeFootprint_disjoint {head : Option Loc} {xs : List UInt32}
    {ns : List Loc} {m : SourceMem} (h : (ListRep head xs ns).holds m) :
    ∀ n, n ∈ ns → ∀ n', n' ∈ ns → n ≠ n' →
      (nodeFootprint n).Disjoint (nodeFootprint n') := by
  induction ns generalizing head xs with
  | nil => intro n hn; exact absurd hn (by simp)
  | cons k ks ih =>
      intro n hn n' hn' hne
      rcases head with _ | hd
      · simp only [ListRep, listHolds] at h
      · rcases xs with _ | ⟨x, xs'⟩
        · simp only [ListRep, listHolds] at h
        · rw [ListRep_cons_unfold] at h
          obtain ⟨-, q, hNF, htail, hdisj⟩ := h
          rw [nodeFields_fp] at hdisj
          have ih' := ih htail
          by_cases hnk : n = k
          · rw [hnk]
            by_cases hnk' : n' = k
            · exact absurd (hnk.trans hnk'.symm) hne
            · intro l hl hq
              exact hdisj l hl
                (mem_listFootprint.mpr ⟨n', (List.mem_cons.mp hn').resolve_left hnk', hq⟩)
          · by_cases hnk' : n' = k
            · rw [hnk']
              intro l hl hq
              exact hdisj l hq
                (mem_listFootprint.mpr ⟨n, (List.mem_cons.mp hn).resolve_left hnk, hl⟩)
            · exact ih' n (List.mem_cons.mp hn |>.resolve_left hnk) n'
                (List.mem_cons.mp hn' |>.resolve_left hnk') hne

/-- A node's link window is disjoint from every node's payload window when the
chain's node footprints are pairwise disjoint. -/
private theorem payloadLink_disjoint {ns : List Loc}
    (h : ∀ n, n ∈ ns → ∀ n', n' ∈ ns → n ≠ n' →
      (nodeFootprint n).Disjoint (nodeFootprint n')) :
    ∀ m, m ∈ ns → ∀ n, n ∈ ns →
      (Footprint.range m.alloc (m.off + nextOffset) nextSize).Disjoint
        (Footprint.range n.alloc (n.off + payloadOffset) payloadSize) := by
  intro m hm n hn
  by_cases hmn : m = n
  · subst hmn
    exact (Footprint.disjoint_comm _ _).mpr (nodeFootprint_disjoint m)
  · intro l hl hq
    refine h m hm n hn hmn l ?_ ?_
    · rw [show nodeFootprint m =
        (Footprint.range m.alloc (m.off + payloadOffset) payloadSize).union
          (Footprint.range m.alloc (m.off + nextOffset) nextSize) from rfl,
        Footprint.mem_union]
      exact Or.inr hl
    · rw [show nodeFootprint n =
        (Footprint.range n.alloc (n.off + payloadOffset) payloadSize).union
          (Footprint.range n.alloc (n.off + nextOffset) nextSize) from rfl,
        Footprint.mem_union]
      exact Or.inl hq

/-- The loop from a header state: after `2 * todo.length + 1` steps the body
returns the reversed head, the reversed representation holds, the relinked heap
is placed, and allocation identities, payloads, and the caller frame survive. -/
theorem reverse_loop_run {codec : PointerCodec} {p : Placement} {h0 : Heap} {mem0 : Mem}
    {xs : List UInt32} {ns : List Loc} {donePayloads : List UInt32} {doneNodes : List Loc}
    {todoPayloads : List UInt32} {todoNodes : List Loc} {hcur : Heap} {s : State}
    (hinv : ReverseHead codec p h0 mem0 xs ns donePayloads doneNodes todoPayloads todoNodes
      hcur s) :
    ∃ m : Mem,
      runFuel noCalls (2 * todoNodes.length + 1) emittedReverse s =
        some (.ret (some (.ptr (targetAddress p (optHead ns.reverse)))) m) ∧
      (ListRep (optHead ns.reverse) xs.reverse ns.reverse).holds
        (sourceMemOfMem codec p m) ∧
      Placed (reverseHeap p h0 ns) p m ∧
      AllocPreserved h0 (reverseHeap p h0 ns) ∧
      PayloadPreserved h0 (reverseHeap p h0 ns) ns ∧
      OutsideLinksPreserved h0 (reverseHeap p h0 ns) ns ∧
      LinkFrame p ns mem0 m := by
  induction todoNodes generalizing donePayloads doneNodes todoPayloads hcur s with
  | nil =>
      cases todoPayloads with
      | nil =>
          obtain ⟨env, mem, next, pc, pre⟩ := s
          have hpc : pc = "bb3" := by
            have h := hinv.pc
            simpa using h
          have hpre : pre = some "bb1" := hinv.pre
          subst hpc
          subst hpre
          have hexit := reverse_exit_step (env := env) (mem := mem) (next := next)
            (prev := targetAddress p (optHead doneNodes)) hinv.prev_reg
          have hns : ns = doneNodes.reverse := by
            simpa using hinv.node_split.symm
          have hxp : xs.reverse = donePayloads := by
            have h : xs = donePayloads.reverse := by
              simpa using hinv.payload_split.symm
            rw [h, List.reverse_reverse]
          rw [show ns.reverse = doneNodes from by rw [hns, List.reverse_reverse], hxp]
          refine ⟨mem, ?_, hinv.done_holds, ?_, ?_, ?_, ?_, ?_⟩
          · show runFuel noCalls (2 * ([] : List Loc).length + 1) emittedReverse
                ⟨env, mem, next, "bb3", some "bb1"⟩ = _
            simp only [Nat.mul_zero, Nat.zero_add, runFuel, hexit]
          · show Placed (reverseHeap p h0 ns) p mem
            rw [reverseHeap, hns, ← hinv.heap_eq]
            exact hinv.placed
          · exact reverseHeapAux_allocPreserved p h0 none ns
          · have hpair : ∀ m, m ∈ ns → ∀ n, n ∈ ns → m ≠ n →
                (nodeFootprint m).Disjoint (nodeFootprint n) := by
              intro m hm n hn hmn
              rw [hns] at hm hn
              rw [List.mem_reverse] at hm hn
              exact ListRep_nodeFootprint_disjoint hinv.done_holds m hm n hn hmn
            exact reverseHeapAux_payloadPreserved p h0 none ns (payloadLink_disjoint hpair)
          · exact reverseHeapAux_outsideLinks p h0 none ns
          · exact hinv.frame
      | cons y ys =>
          exfalso
          have hrep : (ListRep (optHead []) (y :: ys) []).holds
              (sourceMemOfMem codec p s.mem) := ListEnc_listRep hinv.todo_enc
          simp [ListRep, listHolds, optHead] at hrep
  | cons n tl ih =>
      cases todoPayloads with
      | nil =>
          exfalso
          have hrep : (ListRep (optHead (n :: tl)) [] (n :: tl)).holds
              (sourceMemOfMem codec p s.mem) := ListEnc_listRep hinv.todo_enc
          simp [ListRep, listHolds, optHead] at hrep
      | cons x tp =>
          obtain ⟨mid, s', hstep1, hstep2, hinv'⟩ := reverse_step hinv
          have hfuel : 2 * (n :: tl).length + 1 = (2 * tl.length + 1) + 2 := by
            rw [List.length_cons]
            omega
          rw [hfuel, runFuel_jump hstep1 (2 * tl.length + 1 + 1),
            runFuel_jump hstep2 (2 * tl.length + 1)]
          exact ih hinv'

/-- The contract's run made explicit: from the entry state the body completes
at `2 * ns.length + 3` steps, returning the placed reversed head at the reversed
representation, the relinked heap, and the preserved allocation identities,
payloads, and caller frame. -/
theorem reverse_run (codec : PointerCodec) (p : Placement) (h : Heap) (head : Loc)
    (xs : List UInt32) (ns : List Loc) (args : List Value) (mem : Mem) (next : Nat)
    (hpre : ReversalPre codec p h head xs ns args mem next) :
    ∃ m : Mem,
      runFuel noCalls (2 * ns.length + 3) emittedReverse
          (EntryState emittedReverse args mem next) =
        some (.ret (some (.ptr (targetAddress p (optHead ns.reverse)))) m) ∧
      (ListRep (optHead ns.reverse) xs.reverse ns.reverse).holds
        (sourceMemOfMem codec p m) ∧
      Placed (reverseHeap p h ns) p m ∧
      AllocPreserved h (reverseHeap p h ns) ∧
      PayloadPreserved h (reverseHeap p h ns) ns ∧
      OutsideLinksPreserved h (reverseHeap p h ns) ns ∧ LinkFrame p ns mem m := by
  obtain ⟨hargs, hplaced, henc, hvalid, hnz, hcodec⟩ := hpre
  subst hargs
  have hstep1 : step noCalls emittedReverse
      (EntryState emittedReverse [.ptr (p.base head.alloc + head.off)] mem next) =
      .jump ⟨[(paramName 0, .ptr (p.base head.alloc + head.off))], mem, next,
        "bb1", some "bb0"⟩ := by
    show step noCalls emittedReverse
      ⟨[(paramName 0, .ptr (p.base head.alloc + head.off))], mem, next, "bb0", none⟩ = _
    exact reverse_entry_step
  obtain ⟨s2, hstep2, hinv⟩ :=
    reverse_first_header (codec := codec) (p := p) (h := h) (mem0 := mem) (head := head)
      (xs := xs) (ns := ns) (addr := p.base head.alloc + head.off) (nextAlloc := next)
      ⟨rfl, hplaced, henc, hvalid, hnz, hcodec⟩ rfl
  obtain ⟨m, hrun, hrep, hpl, halloc, hpay, hout, hframe⟩ :=
    reverse_loop_run hinv
  refine ⟨m, ?_, hrep, hpl, halloc, hpay, hout, hframe⟩
  have hfuel : 2 * ns.length + 3 = (2 * ns.length + 1) + 2 := by omega
  rw [hfuel, runFuel_jump hstep1 (2 * ns.length + 1 + 1),
    runFuel_jump hstep2 (2 * ns.length + 1)]
  exact hrun

/-- `Satisfies` of the emitted body at the reversal contract and its
`todo.length`-based budget. -/
theorem reverse_satisfies (codec : PointerCodec) (p : Placement) (h : Heap) (head : Loc)
    (xs : List UInt32) (ns : List Loc) :
    Satisfies noCalls emittedReverse (reversalContract codec p h head xs ns) := by
  intro args mem next hpre
  obtain ⟨m, hrun, hrep, hpl, halloc, hpay, hout, hframe⟩ :=
    reverse_run codec p h head xs ns args mem next hpre
  constructor
  · exact ⟨_, _, hrun⟩
  · intro o hbeh
    rcases hbeh with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hbad : (Outcome.ub : Outcome) =
          .ret (some (.ptr (targetAddress p (optHead ns.reverse)))) m :=
        runFuel_outcome_unique hk hrun
      cases hbad
    · have ho : o = .ret (some (.ptr (targetAddress p (optHead ns.reverse)))) m :=
        runFuel_outcome_unique hk hrun
      subst ho
      exact ⟨optHead ns.reverse, rfl, hrep, hpl, halloc, hpay, hout, hframe⟩

/-! ## Axiom report -/

#print axioms emittedReverse
#print axioms emittedReverse_find_bb0
#print axioms emittedReverse_find_bb1
#print axioms emittedReverse_find_bb2
#print axioms emittedReverse_find_bb3
#print axioms emittedReverse_instrs
#print axioms reverse_entry_step
#print axioms reverse_header_entry_step
#print axioms reverse_first_header
#print axioms reverse_body_step
#print axioms runFuel_jump
#print axioms runFuel_ret
#print axioms reverse_header_latch_step
#print axioms reverse_exit_step
#print axioms reverse_step
#print axioms reverse_loop_run
#print axioms reverse_run
#print axioms reverse_satisfies

end Zjson.Lowering.Reverse
