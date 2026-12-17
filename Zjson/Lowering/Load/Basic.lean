/-
The emitted next-field load: the entry relation for the counted segment
`getelementptr i8 %p0, nextOffset; load ptr`, its concrete placed witness over a
node allocation, the two-step run to the exit, the admitted-encoding contract
for the field bytes, the null and successor results, and the failing-read and
refused-decode regressions. `nextLoadFunction` is the transcribed segment the
front end admits, tied to `Surface.Fixtures.nodeNext` by the check file beside
this module.
-/

import Zjson.Lowering.Rel.Sim
import Zjson.Memory.Interpret
import Zjson.Surface.Record

namespace Zjson.Lowering.Load

open Zjson.Core (AllocId LocalId)
open Zjson.Semantics.Model
open Zjson.Lowering.Rel
open Zjson.Memory
open Zjson.Surface.Record
open Zjson.Lowering.Emit (paramName)
open LeanLLVM
open LeanLLVM.Refinement

/-! ## The entry relation and the admitted encoding -/

/-- The entry relation for the fixture: the pointer parameter is the placed
address of the node, over a placed heap and its memory. -/
structure NextEntry (p : Placement) (h : Heap) (mem : Mem) (n : Loc) (s : State) : Prop where
  placed : Placed h p mem
  pc : s.pc = "bb0"
  env : s.env = [(paramName 0, .ptr (p.base n.alloc + n.off))]
  mem : s.mem = mem

/-- The target address an admitted field denotes: the designated null address,
or the placement's address for a placed successor. -/
def targetAddress (p : Placement) : Option Loc → Nat
  | none => nullAddress
  | some l => p.base l.alloc + l.off

/-- The admitted encoding of the field bytes: the codec decodes them to the
semantic successor, and their numeric content is the successor's target address. -/
def AdmittedEncoding (codec : PointerCodec) (p : Placement) (bs : List UInt8)
    (next : Option Loc) : Prop :=
  codec.decode bs = some next ∧ bytesToNat bs = targetAddress p next

/-! ## The counted segment -/

/-- The emitted next-field load: a `getelementptr i8` advances the node pointer
by `nextOffset` bytes, the `ptr` at that field is loaded, and the loaded pointer
is returned. -/
def nextLoadFunction : Function where
  name := "nextOf"
  retTy := .ptr
  params := [(paramName 0, .ptr)]
  blocks :=
    [{ name := "bb0"
       instrs := [.gep "%r0" (.int 8) (.reg (paramName 0)) (.imm (.int 64 nextOffset)),
                  .load "%r0" .ptr (.reg "%r0")]
       term := .br "bb1" },
     { name := "bb1", instrs := [], term := .ret .ptr (some (.reg "%r0")) }]

theorem nextLoad_instrs :
    nextLoadFunction.blocks.flatMap (·.instrs) =
      [.gep "%r0" (.int 8) (.reg (paramName 0)) (.imm (.int 64 nextOffset)),
       .load "%r0" .ptr (.reg "%r0")] := rfl

/-! ## Concrete witness vocabulary -/

def nextLoadBase : Nat := 16

def nextLoadAlloc (field : List UInt8) : Alloc where
  extent := 80
  bytes := fun i =>
    if i < 4 then [7, 0, 0, 0].getD i 0
    else if i < 8 then 0
    else if i < 16 then field.getD (i - 8) 0
    else 0
  init := fun _ => true

def nextLoadHeap (field : List UInt8) : Heap :=
  Heap.setAlloc Heap.empty 0 (nextLoadAlloc field)

def nextLoadMem (field : List UInt8) : Mem :=
  (List.range 80).map (fun i => (nextLoadBase + i, (nextLoadAlloc field).bytes i))

def nextLoadPlacement : Placement := ⟨fun _ => nextLoadBase, [0]⟩

def nextLoadCodec : PointerCodec where
  width := nextSize
  decode := fun bs =>
    match bs with
    | [0, 0, 0, 0, 0, 0, 0, 0] => some none
    | [80, 0, 0, 0, 0, 0, 0, 0] => some (some ⟨0, 64⟩)
    | _ => none

def nullField : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0]
def linkField : List UInt8 := [80, 0, 0, 0, 0, 0, 0, 0]
def rejectField : List UInt8 := [7, 0, 0, 0, 0, 0, 0, 0]
def nullMem : Mem := nextLoadMem nullField
def linkMem : Mem := nextLoadMem linkField
def rejectMem : Mem := nextLoadMem rejectField
def shortMem : Mem :=
  [(nextLoadBase + nextOffset, 0), (nextLoadBase + nextOffset + 1, 0),
   (nextLoadBase + nextOffset + 2, 0), (nextLoadBase + nextOffset + 3, 0)]

/-! ## Restated fuel and block-lookup facts -/

theorem runFuel_jump {calls : Calls} {f : Function} {s s' : State}
    (h : step calls f s = .jump s') (n : Nat) :
    runFuel calls (n + 1) f s = runFuel calls n f s' := by
  simp only [runFuel, h]

theorem runFuel_ret {calls : Calls} {f : Function} {s s' : State} {v : Option Value}
    (h : step calls f s = .ret v s') (n : Nat) :
    runFuel calls (n + 1) f s = some (.ret v s'.mem) := by
  simp only [runFuel, h]

theorem nextLoad_find_bb0 :
    nextLoadFunction.findBlock "bb0" = some
      { name := "bb0"
        instrs := [.gep "%r0" (.int 8) (.reg (paramName 0)) (.imm (.int 64 nextOffset)),
                   .load "%r0" .ptr (.reg "%r0")]
        term := .br "bb1" } := rfl

theorem nextLoad_find_bb1 :
    nextLoadFunction.findBlock "bb1" = some
      { name := "bb1", instrs := [], term := .ret .ptr (some (.reg "%r0")) } := rfl

/-! ## Restated address and read helpers -/

theorem readBytes_succ (mem : Mem) (addr n : Nat) :
    readBytes mem addr (n + 1) =
      match readByte mem addr with
      | none => none
      | some b =>
          match readBytes mem (addr + 1) n with
          | none => none
          | some bs => some (b :: bs) := rfl

theorem readBytes_one_of_readByte {m : Mem} {addr : Nat} {b : UInt8}
    (h : readByte m addr = some b) : readBytes m addr 1 = some [b] := by
  simp [readBytes, h]

/-! ## Instruction evaluation -/

theorem loadValue_ptr {mem : Mem} {addr : Nat} {bs : List UInt8}
    (h : readBytes mem addr 8 = some bs) :
    loadValue mem .ptr addr = some (.ptr (bytesToNat bs)) := by
  simp [loadValue, h]

theorem nextLoad_load_eval (env : Env) (mem : Mem) (next addr : Nat) (r : String)
    (pre0 : Option String) (bs : List UInt8)
    (hread : readBytes mem addr 8 = some bs) :
    evalInstr noCalls ⟨(r, .ptr addr) :: env, mem, next, "bb0", pre0⟩
        (.load r .ptr (.reg r))
      = some ⟨(r, .ptr (bytesToNat bs)) :: (r, .ptr addr) :: env,
              mem, next, "bb0", pre0⟩ := by
  have hp : evalOperand ⟨(r, .ptr addr) :: env, mem, next, "bb0", pre0⟩
      (.reg r) = some (.ptr addr) := by
    simp only [evalOperand, lookupName_cons_self]
  simp only [evalInstr, hp, loadValue_ptr hread, State.bind]

/-! ## Counted-segment steps -/

theorem nextLoad_code (env : Env) (mem : Mem) (next addr : Nat) (r s : String)
    (pre0 : Option String) (bs : List UInt8)
    (hptr : lookupName env s = some (.ptr addr))
    (hi : nextOffset < 2 ^ 63)
    (hread : readBytes mem (addr + nextOffset) 8 = some bs) :
    denoteCode noCalls
      [.gep r (.int 8) (.reg s) (.imm (.int 64 nextOffset)),
       .load r .ptr (.reg r)]
      ⟨env, mem, next, "bb0", pre0⟩
      = some ⟨(r, .ptr (bytesToNat bs)) :: (r, .ptr (addr + nextOffset)) :: env,
              mem, next, "bb0", pre0⟩ := by
  have h1 := gep_eval env mem next addr nextOffset r s pre0 hptr hi
  have h2 := nextLoad_load_eval env mem next (addr + nextOffset) r pre0 bs hread
  simp only [denoteCode, denoteRun, State.bindAll, h1, State.bind, h2]

theorem nextLoad_step (env : Env) (mem : Mem) (next addr : Nat) (pre0 : Option String)
    (bs : List UInt8)
    (hptr : lookupName env (paramName 0) = some (.ptr addr))
    (hread : readBytes mem (addr + nextOffset) 8 = some bs) :
    step noCalls nextLoadFunction ⟨env, mem, next, "bb0", pre0⟩ =
      .jump ⟨("%r0", .ptr (bytesToNat bs)) :: ("%r0", .ptr (addr + nextOffset)) :: env,
             mem, next, "bb1", some "bb0"⟩ := by
  have hc := nextLoad_code env mem next addr "%r0" (paramName 0) pre0 bs hptr (by decide) hread
  simp only [step, nextLoad_find_bb0]
  rw [hc]
  simp [execTerm]

theorem nextLoad_exit_step (env : Env) (mem : Mem) (next addr : Nat) (bs : List UInt8) :
    step noCalls nextLoadFunction
      ⟨("%r0", .ptr (bytesToNat bs)) :: ("%r0", .ptr (addr + nextOffset)) :: env,
       mem, next, "bb1", some "bb0"⟩
      = .ret (some (.ptr (bytesToNat bs)))
          ⟨("%r0", .ptr (bytesToNat bs)) :: ("%r0", .ptr (addr + nextOffset)) :: env,
           mem, next, "bb1", some "bb0"⟩ := by
  simp only [step, nextLoad_find_bb1]
  simp [denoteCode, denoteRun, State.bindAll, execTerm, evalOperand, lookupName_cons_self]

/-! ## Witness placement, read, and access -/

theorem readByte_nextLoadMem (field : List UInt8) {i : Nat} (hi : i < 80) :
    readByte (nextLoadMem field) (nextLoadBase + i) =
      some ((nextLoadAlloc field).bytes i) := by
  exact readByte_map_range (List.range 80) nextLoadBase i (nextLoadAlloc field).bytes
    List.nodup_range (List.mem_range.mpr hi)

theorem nextLoadPlaced (field : List UInt8) :
    Placed (nextLoadHeap field) nextLoadPlacement (nextLoadMem field) := by
  have hlook0 : (nextLoadHeap field).lookup 0 = some (nextLoadAlloc field) := by
    simp [nextLoadHeap, Heap.setAlloc, Heap.lookup, Heap.empty]
  have hlookne : ∀ id, id ≠ 0 → (nextLoadHeap field).lookup id = none := by
    intro id hne
    simp [nextLoadHeap, Heap.setAlloc, Heap.lookup, Heap.empty, hne]
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hid
      have hid0 : id = 0 := by simpa [nextLoadPlacement] using hid
      subst hid0
      exact ⟨nextLoadAlloc field, hlook0⟩
    · rintro ⟨a, ha⟩
      by_cases hid : id = 0
      · subst hid
        simp [nextLoadPlacement]
      · rw [hlookne id hid] at ha
        cases ha
  · intro id id' a a' hid hid' hne _ _ i _ j _
    have h0 : id = 0 := by simpa [nextLoadPlacement] using hid
    have h0' : id' = 0 := by simpa [nextLoadPlacement] using hid'
    exact absurd (h0.trans h0'.symm) hne
  · intro id a hlive ha i hi
    have hid0 : id = 0 := by simpa [nextLoadPlacement] using hlive
    subst hid0
    rw [hlook0] at ha
    have ha' : a = nextLoadAlloc field := (Option.some.inj ha).symm
    subst ha'
    change readByte (nextLoadMem field) (nextLoadBase + i) =
      if (nextLoadAlloc field).init i = true then
        some ((nextLoadAlloc field).bytes i) else none
    have hi80 : i < 80 := by simpa [nextLoadAlloc] using hi
    rw [readByte_nextLoadMem field hi80]
    simp [nextLoadAlloc]

theorem nextLoad_justified (field : List UInt8) :
    Justified (nextLoadHeap field) nextLoadPlacement
      (nextLoadPlacement.base 0 + 0 + nextOffset) nextSize := by
  refine ⟨0, nextLoadAlloc field, nextOffset, ?_, ?_, ?_, ?_⟩
  · simp [nextLoadPlacement]
  · simp [nextLoadHeap, Heap.setAlloc, Heap.lookup, Heap.empty]
  · show nextOffset + nextSize ≤ 80
    decide
  · rfl

/-! ## The fixture entry state -/

theorem nextEntry_fixture (p : Placement) (h : Heap) (mem : Mem) (n : Loc)
    (nextAddr : Nat) (hp : Placed h p mem) :
    NextEntry p h mem n
      (EntryState nextLoadFunction [.ptr (p.base n.alloc + n.off)] mem nextAddr) := by
  refine ⟨hp, rfl, rfl, rfl⟩

/-! ## Positive controls for the codec and the read -/

theorem nextLoad_witness_reads :
    readBytes nullMem (nextLoadBase + nextOffset) nextSize = some nullField ∧
    readBytes linkMem (nextLoadBase + nextOffset) nextSize = some linkField ∧
    readBytes rejectMem (nextLoadBase + nextOffset) nextSize = some rejectField := by
  decide

theorem nextLoad_encoding_admits :
    AdmittedEncoding nextLoadCodec nextLoadPlacement nullField none ∧
    AdmittedEncoding nextLoadCodec nextLoadPlacement linkField (some ⟨0, 64⟩) ∧
    (pointerClaim nextLoadCodec (nextLoadBase + nextOffset) none).holds nullMem ∧
    (pointerClaim nextLoadCodec (nextLoadBase + nextOffset) (some ⟨0, 64⟩)).holds linkMem := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show nextLoadCodec.decode nullField = some none ∧
      bytesToNat nullField = targetAddress nextLoadPlacement none
    decide
  · show nextLoadCodec.decode linkField = some (some ⟨0, 64⟩) ∧
      bytesToNat linkField = targetAddress nextLoadPlacement (some ⟨0, 64⟩)
    decide
  · show (readBytes nullMem (nextLoadBase + nextOffset) nextLoadCodec.width).bind
      nextLoadCodec.decode = some none
    decide
  · show (readBytes linkMem (nextLoadBase + nextOffset) nextLoadCodec.width).bind
      nextLoadCodec.decode = some (some ⟨0, 64⟩)
    decide

/-! ## The emitted next load -/

theorem nextLoad_run
    {p : Placement} {h : Heap} {mem : Mem} {n : Loc} {codec : PointerCodec}
    {bs : List UInt8} {next : Option Loc} {s : State}
    (hE : NextEntry p h mem n s)
    (hwidth : nextSize = codec.width)
    (hjust : Justified h p (p.base n.alloc + n.off + nextOffset) nextSize)
    (hread : readBytes mem (p.base n.alloc + n.off + nextOffset) codec.width = some bs)
    (hcodec : AdmittedEncoding codec p bs next) :
    (∃ s1 : State,
      step noCalls nextLoadFunction s = .jump s1 ∧
      s1.pc = "bb1" ∧ s1.mem = mem ∧ s1.next = s.next ∧
      runFuel noCalls 2 nextLoadFunction s =
        some (.ret (some (.ptr (targetAddress p next))) mem)) ∧
    runFuel noCalls 2 nextLoadFunction s ≠ some .ub ∧
    (pointerClaim codec (p.base n.alloc + n.off + nextOffset) next).holds mem ∧
    Justified h p (p.base n.alloc + n.off + nextOffset) nextSize := by
  obtain ⟨env0, mem0, next0, pc0, pre0⟩ := s
  obtain ⟨_hplaced, hpc, henv, hmem⟩ := hE
  dsimp only at hpc henv hmem
  subst mem0
  subst pc0
  have hptr : lookupName env0 (paramName 0) = some (.ptr (p.base n.alloc + n.off)) := by
    rw [henv]
    simp
  have hread8 : readBytes mem (p.base n.alloc + n.off + nextOffset) 8 = some bs := by
    have h := hread
    rw [← hwidth] at h
    exact h
  have hstep := nextLoad_step env0 mem next0 (p.base n.alloc + n.off) pre0 bs hptr hread8
  have hexit := nextLoad_exit_step env0 mem next0 (p.base n.alloc + n.off) bs
  have hrun : runFuel noCalls 2 nextLoadFunction ⟨env0, mem, next0, "bb0", pre0⟩ =
      some (.ret (some (.ptr (targetAddress p next))) mem) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, runFuel_jump hstep 1]
    rw [show (1 : Nat) = 0 + 1 from rfl, runFuel_ret hexit 0]
    simp [hcodec.2]
  refine ⟨⟨⟨("%r0", .ptr (bytesToNat bs)) ::
      ("%r0", .ptr (p.base n.alloc + n.off + nextOffset)) :: env0,
      mem, next0, "bb1", some "bb0"⟩, hstep, rfl, rfl, rfl, hrun⟩, ?_, ?_, hjust⟩
  · rw [hrun]
    intro h
    cases h
  · change (readBytes mem (p.base n.alloc + n.off + nextOffset) codec.width).bind
      codec.decode = some next
    rw [hread]
    exact hcodec.1

theorem nextLoad_null
    {p : Placement} {h : Heap} {mem : Mem} {n : Loc} {codec : PointerCodec}
    {bs : List UInt8} {s : State}
    (hE : NextEntry p h mem n s)
    (hwidth : nextSize = codec.width)
    (hjust : Justified h p (p.base n.alloc + n.off + nextOffset) nextSize)
    (hread : readBytes mem (p.base n.alloc + n.off + nextOffset) codec.width = some bs)
    (hcodec : AdmittedEncoding codec p bs none) :
    runFuel noCalls 2 nextLoadFunction s =
      some (.ret (some (.ptr nullAddress)) mem) := by
  obtain ⟨s1, _, _, _, _, hrun⟩ := (nextLoad_run hE hwidth hjust hread hcodec).1
  simpa [targetAddress] using hrun

theorem nextLoad_succ
    {p : Placement} {h : Heap} {mem : Mem} {n : Loc} {codec : PointerCodec}
    {bs : List UInt8} {s : State} {l : Loc}
    (hE : NextEntry p h mem n s)
    (hwidth : nextSize = codec.width)
    (hjust : Justified h p (p.base n.alloc + n.off + nextOffset) nextSize)
    (hread : readBytes mem (p.base n.alloc + n.off + nextOffset) codec.width = some bs)
    (hcodec : AdmittedEncoding codec p bs (some l)) :
    runFuel noCalls 2 nextLoadFunction s =
      some (.ret (some (.ptr (p.base l.alloc + l.off))) mem) := by
  obtain ⟨s1, _, _, _, _, hrun⟩ := (nextLoad_run hE hwidth hjust hread hcodec).1
  simpa [targetAddress] using hrun

/-! ## The short-read regression -/

theorem nextLoad_short_read_none :
    readBytes shortMem (nextLoadBase + nextOffset) nextSize = none := by
  rfl

theorem nextLoad_short_load_none :
    loadValue shortMem .ptr (nextLoadBase + nextOffset) = none := by
  have hr : readBytes shortMem (nextLoadBase + nextOffset) 8 = none := nextLoad_short_read_none
  simp only [loadValue, hr]

theorem nextLoad_short_ub :
    runFuel noCalls 2 nextLoadFunction
      (EntryState nextLoadFunction [.ptr nextLoadBase] shortMem 0) = some .ub := by
  have hs : EntryState nextLoadFunction [.ptr nextLoadBase] shortMem 0 =
      ⟨[(paramName 0, .ptr nextLoadBase)], shortMem, 0, "bb0", none⟩ := rfl
  have hptr : lookupName ([(paramName 0, .ptr nextLoadBase)] : List (String × Value))
      (paramName 0) = some (.ptr nextLoadBase) := by simp
  have hgep :=
    gep_eval [(paramName 0, .ptr nextLoadBase)] shortMem 0 nextLoadBase
      nextOffset "%r0" (paramName 0) none hptr (by decide)
  have hload : evalInstr noCalls
      ⟨("%r0", .ptr (nextLoadBase + nextOffset)) ::
        [(paramName 0, .ptr nextLoadBase)], shortMem, 0, "bb0", none⟩
      (.load "%r0" .ptr (.reg "%r0")) = none := by
    have hp : evalOperand
        ⟨("%r0", .ptr (nextLoadBase + nextOffset)) ::
          [(paramName 0, .ptr nextLoadBase)], shortMem, 0, "bb0", none⟩
        (.reg "%r0") = some (.ptr (nextLoadBase + nextOffset)) := by
      simp only [evalOperand, lookupName_cons_self]
    simp only [evalInstr, hp, nextLoad_short_load_none]
  have hden : denoteCode noCalls
      [.gep "%r0" (.int 8) (.reg (paramName 0)) (.imm (.int 64 nextOffset)),
       .load "%r0" .ptr (.reg "%r0")]
      ⟨[(paramName 0, .ptr nextLoadBase)], shortMem, 0, "bb0", none⟩ = none := by
    simp only [denoteCode, denoteRun, State.bindAll, hgep, State.bind, hload]
  have hstep : step noCalls nextLoadFunction
      ⟨[(paramName 0, .ptr nextLoadBase)], shortMem, 0, "bb0", none⟩ = .ub := by
    simp only [step, nextLoad_find_bb0, hden]
  rw [hs]
  simp [runFuel, hstep]

theorem nextLoad_short_no_return :
    ¬ ∃ v m, runFuel noCalls 2 nextLoadFunction
      (EntryState nextLoadFunction [.ptr nextLoadBase] shortMem 0) = some (.ret v m) := by
  rintro ⟨v, m, h⟩
  rw [nextLoad_short_ub] at h
  cases h

theorem nextLoad_short_claim_fails :
    ∀ target, ¬ (pointerClaim nextLoadCodec (nextLoadBase + nextOffset) target).holds shortMem := by
  intro target h
  change (readBytes shortMem (nextLoadBase + nextOffset) nextLoadCodec.width).bind
    nextLoadCodec.decode = some target at h
  have hr : readBytes shortMem (nextLoadBase + nextOffset) nextLoadCodec.width = none :=
    nextLoad_short_read_none
  rw [hr] at h
  change (none : Option (Option Loc)) = some target at h
  cases h

theorem nextLoad_short_no_admitted :
    ¬ ∃ bs, readBytes shortMem (nextLoadBase + nextOffset) nextLoadCodec.width = some bs ∧
      AdmittedEncoding nextLoadCodec nextLoadPlacement bs none := by
  rintro ⟨bs, hr, -⟩
  have hr' : readBytes shortMem (nextLoadBase + nextOffset) nextLoadCodec.width = none :=
    nextLoad_short_read_none
  rw [hr'] at hr
  cases hr

/-! ## The rejected-encoding regression -/

theorem nextLoad_reject_read :
    readBytes rejectMem (nextLoadBase + nextOffset) nextSize = some rejectField := by
  decide

theorem nextLoad_reject_load :
    loadValue rejectMem .ptr (nextLoadBase + nextOffset) = some (.ptr 7) := by
  have hr : readBytes rejectMem (nextLoadBase + nextOffset) 8 = some rejectField :=
    nextLoad_reject_read
  simp only [loadValue, hr]
  rfl

theorem nextLoad_reject_decode : nextLoadCodec.decode rejectField = none := by
  rfl

theorem nextLoad_reject_claim_fails :
    ∀ target, ¬ (pointerClaim nextLoadCodec (nextLoadBase + nextOffset) target).holds rejectMem := by
  intro target h
  change (readBytes rejectMem (nextLoadBase + nextOffset) nextLoadCodec.width).bind
    nextLoadCodec.decode = some target at h
  have hr : readBytes rejectMem (nextLoadBase + nextOffset) nextLoadCodec.width = some rejectField :=
    nextLoad_reject_read
  rw [hr] at h
  change nextLoadCodec.decode rejectField = some target at h
  rw [nextLoad_reject_decode] at h
  cases h

theorem nextLoad_reject_no_admitted :
    ∀ next, ¬ AdmittedEncoding nextLoadCodec nextLoadPlacement rejectField next := by
  intro next h
  have hd := h.1
  rw [nextLoad_reject_decode] at hd
  cases hd

theorem nextLoad_reject_run :
    runFuel noCalls 2 nextLoadFunction
      (EntryState nextLoadFunction [.ptr nextLoadBase] rejectMem 0) =
      some (.ret (some (.ptr 7)) rejectMem) := by
  have hs : EntryState nextLoadFunction [.ptr nextLoadBase] rejectMem 0 =
      ⟨[(paramName 0, .ptr nextLoadBase)], rejectMem, 0, "bb0", none⟩ := rfl
  have hptr : lookupName ([(paramName 0, .ptr nextLoadBase)] : List (String × Value))
      (paramName 0) = some (.ptr nextLoadBase) := by simp
  have hread : readBytes rejectMem (nextLoadBase + nextOffset) 8 = some rejectField :=
    nextLoad_reject_read
  have hstep := nextLoad_step [(paramName 0, .ptr nextLoadBase)] rejectMem 0 nextLoadBase
    none rejectField hptr hread
  have hexit := nextLoad_exit_step [(paramName 0, .ptr nextLoadBase)] rejectMem 0
    nextLoadBase rejectField
  rw [hs]
  rw [show (2 : Nat) = 1 + 1 from rfl, runFuel_jump hstep 1]
  rw [show (1 : Nat) = 0 + 1 from rfl, runFuel_ret hexit 0]
  simp [show bytesToNat rejectField = 7 from by decide]

theorem nextLoad_reject_not_admitted :
    ∀ next, ¬ (AdmittedEncoding nextLoadCodec nextLoadPlacement rejectField next ∧
      runFuel noCalls 2 nextLoadFunction
        (EntryState nextLoadFunction [.ptr nextLoadBase] rejectMem 0) =
        some (.ret (some (.ptr (targetAddress nextLoadPlacement next))) rejectMem)) := by
  intro next h
  exact nextLoad_reject_no_admitted next h.1

#print axioms NextEntry
#print axioms targetAddress
#print axioms AdmittedEncoding
#print axioms nextLoadFunction
#print axioms nextLoad_instrs
#print axioms nextLoadBase
#print axioms nextLoadAlloc
#print axioms nextLoadHeap
#print axioms nextLoadMem
#print axioms nextLoadPlacement
#print axioms nextLoadCodec
#print axioms nullField
#print axioms linkField
#print axioms rejectField
#print axioms nullMem
#print axioms linkMem
#print axioms rejectMem
#print axioms shortMem
#print axioms runFuel_jump
#print axioms runFuel_ret
#print axioms nextLoad_find_bb0
#print axioms nextLoad_find_bb1
#print axioms readBytes_succ
#print axioms readBytes_one_of_readByte
#print axioms loadValue_ptr
#print axioms nextLoad_load_eval
#print axioms nextLoad_code
#print axioms nextLoad_step
#print axioms nextLoad_exit_step
#print axioms readByte_nextLoadMem
#print axioms nextLoadPlaced
#print axioms nextLoad_justified
#print axioms nextEntry_fixture
#print axioms nextLoad_witness_reads
#print axioms nextLoad_encoding_admits
#print axioms nextLoad_run
#print axioms nextLoad_null
#print axioms nextLoad_succ
#print axioms nextLoad_short_read_none
#print axioms nextLoad_short_load_none
#print axioms nextLoad_short_ub
#print axioms nextLoad_short_no_return
#print axioms nextLoad_short_claim_fails
#print axioms nextLoad_short_no_admitted
#print axioms nextLoad_reject_read
#print axioms nextLoad_reject_load
#print axioms nextLoad_reject_decode
#print axioms nextLoad_reject_claim_fails
#print axioms nextLoad_reject_no_admitted
#print axioms nextLoad_reject_run
#print axioms nextLoad_reject_not_admitted

end Zjson.Lowering.Load
