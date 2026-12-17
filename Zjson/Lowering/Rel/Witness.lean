/-
Non-triviality witnesses for the placement and segment simulation statements:
each item applied at the Z15 fixture, with a second live allocation for the
separation witness. Each witness instantiates the item's hypotheses and its
conclusion at fixed values, so it also shows the hypotheses are satisfiable.
-/

import Zjson.Lowering.Rel.Placement
import Zjson.Lowering.Rel.State
import Zjson.Lowering.Rel.Sim
import Zjson.Refinement.Z15.Model

namespace Zjson.Lowering.Rel

open Zjson.Core (AllocId LocalId)
open Zjson.Semantics.Model
open LeanLLVM
open Zjson.Refinement
open Zjson.Lowering.Emit (paramName)

/-- The two-allocation placement of the separation witness. -/
def sepPlacement : Placement := ⟨fun id => if id = 0 then 16 else 32, [0, 1]⟩

/-- The two-allocation heap of the separation witness. -/
def sepHeap : Heap := Heap.setAlloc (Heap.setAlloc Heap.empty 0 Z15.z15Buf) 1 Z15.z15Buf

/-- The entry state of the store witness. -/
def storeWitnessState : State :=
  { env := [(paramName 0, .ptr 17), (paramName 0 ++ "_len", .int 64 1)]
    mem := Z15.z15Mem
    next := 1
    pc := "bb0"
    pre := none }

/-- The entry state of the load witness. -/
def loadWitnessState : State :=
  { env := [(paramName 1, .ptr 17), (paramName 1 ++ "_len", .int 64 1)]
    mem := writeByte Z15.z15Mem 17 42
    next := 1
    pc := "bb0"
    pre := none }

/-- The entry state of the join witness. -/
def joinWitnessState : State :=
  { env := [(paramName 0, scalarTarget (.bool true)),
            (paramName 1, scalarTarget (.u8 42)),
            (paramName 2, scalarTarget (.u8 7))]
    mem := Z15.z15Mem
    next := 1
    pc := "bb0"
    pre := none }

/-! ### Fixture facts reused by the witnesses -/

private theorem z15_placed : Placed Z15.z15Heap z15Placement Z15.z15Mem :=
  z15_placed_of_related
    ⟨Z15.z15_initial_placed, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

private theorem z15_related : Z15.Related Z15.z15Heap Z15.z15Mem Z15.z15Base
    Z15.z15Rw Z15.z15Ro 17 1 17 1 :=
  ⟨Z15.z15_initial_placed, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

private theorem z15_lookup_zero : Z15.z15Heap.lookup 0 = some Z15.z15Buf := by
  simp [Z15.z15Heap, Heap.lookup, Heap.setAlloc]

/-- A parameter name and its length partner are distinct. -/
private theorem paramName_ne_len (x : LocalId) : paramName x ≠ paramName x ++ "_len" := by
  intro h
  have hlen := congrArg String.length h
  simp [String.length_append] at hlen

/-! ### The separation witness's two-allocation heap -/

private theorem sepHeap_lookup_mem {al : AllocId} {a : Alloc}
    (hl : sepHeap.lookup al = some a) : al = 0 ∨ al = 1 := by
  simp only [sepHeap, Heap.lookup, Heap.setAlloc, Heap.empty] at hl
  by_cases h1 : al = 1
  · exact Or.inr h1
  · by_cases h0 : al = 0
    · exact Or.inl h0
    · simp [h1, h0] at hl

private theorem sepHeap_lookup_buf {al : AllocId} {a : Alloc}
    (hl : sepHeap.lookup al = some a) : a = Z15.z15Buf := by
  simp only [sepHeap, Heap.lookup, Heap.setAlloc, Heap.empty] at hl
  by_cases h1 : al = 1
  · simp [h1] at hl
    exact hl.symm
  · by_cases h0 : al = 0
    · simp [h0] at hl
      exact hl.symm
    · simp [h1, h0] at hl

private theorem sep_placed : Placed sepHeap sepPlacement [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro id
    constructor
    · intro hmem
      simp only [sepPlacement, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨Z15.z15Buf, by simp [sepHeap, Heap.lookup, Heap.setAlloc]⟩
      · exact ⟨Z15.z15Buf, by simp [sepHeap, Heap.lookup, Heap.setAlloc]⟩
    · intro ⟨a, ha⟩
      rcases sepHeap_lookup_mem ha with rfl | rfl <;> simp [sepPlacement]
  · intro id id' a a' hid hid' hne ha ha' i hi j hj
    have hbuf := sepHeap_lookup_buf ha
    have hbuf' := sepHeap_lookup_buf ha'
    subst hbuf
    subst hbuf'
    simp only [Z15.z15Buf] at hi hj
    simp only [sepPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hid hid'
    rcases hid with rfl | rfl <;> rcases hid' with rfl | rfl
    · exact absurd rfl hne
    · simp [sepPlacement]
      omega
    · simp [sepPlacement]
      omega
    · exact absurd rfl hne
  · intro id a _hid ha i _hi
    have hbuf := sepHeap_lookup_buf ha
    subst hbuf
    simp [readByte, Z15.z15Buf]

/-! ### Related states of the segment witnesses -/

private theorem relatedState_ro :
    RelatedState z15Placement (Heap.setByte Z15.z15Heap 0 1 42) (writeByte Z15.z15Mem 17 42)
      [(1, .slice Z15.z15Ro)]
      [(paramName 1, .ptr 17), (paramName 1 ++ "_len", .int 64 1)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact Placed.write (p := z15Placement) (mem := Z15.z15Mem) (id := 0) (a := Z15.z15Buf)
      z15_placed z15_lookup_zero (by decide) 42
  · intro x v hx
    simp at hx
  · intro x d hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    constructor
    · exact lookupName_cons_self _ _ _
    · rw [lookupName_cons_ne _ _ (paramName_ne_len 1)]
      exact lookupName_cons_self _ _ _

private theorem relatedState_rw :
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem [(0, .slice Z15.z15Rw)]
      [(paramName 0, .ptr 17), (paramName 0 ++ "_len", .int 64 1)] := by
  refine ⟨z15_placed, ?_, ?_⟩
  · intro x v hx
    simp at hx
  · intro x d hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    constructor
    · exact lookupName_cons_self _ _ _
    · rw [lookupName_cons_ne _ _ (paramName_ne_len 0)]
      exact lookupName_cons_self _ _ _

private theorem relatedState_join :
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem
      [(0, .scalar (.bool true)), (1, .scalar (.u8 42)), (2, .scalar (.u8 7))]
      joinWitnessState.env := by
  have henv : joinWitnessState.env =
      [(paramName 0, scalarTarget (.bool true)),
       (paramName 1, scalarTarget (.u8 42)),
       (paramName 2, scalarTarget (.u8 7))] := rfl
  rw [henv]
  refine ⟨z15_placed, ?_, ?_⟩
  · intro x v hx
    rcases List.mem_cons.mp hx with h | hx
    · cases h
      exact lookupName_cons_self _ _ _
    · rcases List.mem_cons.mp hx with h | hx
      · cases h
        rw [lookupName_cons_ne _ _ (by decide)]
        exact lookupName_cons_self _ _ _
      · rcases List.mem_cons.mp hx with h | hx
        · cases h
          rw [lookupName_cons_ne _ _ (by decide), lookupName_cons_ne _ _ (by decide)]
          exact lookupName_cons_self _ _ _
        · cases hx
  · intro x d hx
    simp at hx

private theorem fresh_r0_rw : Fresh "%r0" [(0, .slice Z15.z15Rw)] := by
  constructor
  · intro x v hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    decide
  · intro x v hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    decide

private theorem fresh_r0_ro : Fresh "%r0" [(1, .slice Z15.z15Ro)] := by
  constructor
  · intro x v hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    decide
  · intro x v hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    decide

/-! ### The witnesses -/

theorem witness_overlap :
    Z15.z15Rw.overlaps Z15.z15Rw = true ∧
      ∃ i j, i < Z15.z15Rw.length ∧ j < Z15.z15Rw.length ∧
        z15Placement.addr Z15.z15Rw + i = z15Placement.addr Z15.z15Rw + j := by
  have ho : Z15.z15Rw.overlaps Z15.z15Rw = true := by decide
  exact ⟨ho, Placement.overlap_addr ho⟩

theorem witness_separated :
    Placed sepHeap sepPlacement [] ∧
      (0 : AllocId) ∈ sepPlacement.live ∧
      (1 : AllocId) ∈ sepPlacement.live ∧
      (0 : AllocId) ≠ 1 ∧
      sepHeap.lookup 0 = some Z15.z15Buf ∧
      sepHeap.lookup 1 = some Z15.z15Buf ∧
      0 < Z15.z15Buf.extent ∧
      0 < Z15.z15Buf.extent ∧
      sepPlacement.base 0 + 0 ≠ sepPlacement.base 1 + 0 := by
  have hsep : sepPlacement.base 0 + 0 ≠ sepPlacement.base 1 + 0 :=
    Placed.separated_addr (h := sepHeap) (p := sepPlacement) (mem := [])
      (id := 0) (id' := 1) (a := Z15.z15Buf) (a' := Z15.z15Buf) (i := 0) (j := 0)
      sep_placed (by simp [sepPlacement]) (by simp [sepPlacement]) (by decide)
      (by simp [sepHeap, Heap.lookup, Heap.setAlloc])
      (by simp [sepHeap, Heap.lookup, Heap.setAlloc]) (by decide) (by decide)
  exact ⟨sep_placed, by simp [sepPlacement], by simp [sepPlacement], by decide,
    by simp [sepHeap, Heap.lookup, Heap.setAlloc], by simp [sepHeap, Heap.lookup, Heap.setAlloc],
    by decide, by decide, hsep⟩

theorem witness_read :
    Placed (Heap.setByte Z15.z15Heap 0 1 42) z15Placement (writeByte Z15.z15Mem 17 42) ∧
      Heap.lookup (Heap.setByte Z15.z15Heap 0 1 42) 0 =
        some (Z15.z15Buf.setByte 1 42) ∧
      1 < (Z15.z15Buf.setByte 1 42).extent ∧
      (Z15.z15Buf.setByte 1 42).init 1 = true ∧
      readByte (writeByte Z15.z15Mem (Z15.z15Base + 1) 42)
        (z15Placement.base 0 + 1) = some 42 := by
  have hpw : Placed (Heap.setByte Z15.z15Heap 0 1 42) z15Placement
      (writeByte Z15.z15Mem 17 42) :=
    Placed.write (p := z15Placement) (mem := Z15.z15Mem) (id := 0) (a := Z15.z15Buf)
      z15_placed z15_lookup_zero (by decide) 42
  have ha : Heap.lookup (Heap.setByte Z15.z15Heap 0 1 42) 0 =
      some (Z15.z15Buf.setByte 1 42) :=
    Heap.lookup_setByte_self Z15.z15Heap 0 1 42 Z15.z15Buf z15_lookup_zero
  have hi : 1 < (Z15.z15Buf.setByte 1 42).extent := by decide
  have hinit : (Z15.z15Buf.setByte 1 42).init 1 = true := by decide
  refine ⟨hpw, ha, hi, hinit, ?_⟩
  exact Placed.read hpw ha hi hinit

theorem witness_write :
    Placed Z15.z15Heap z15Placement Z15.z15Mem ∧
      Z15.z15Heap.lookup 0 = some Z15.z15Buf ∧
      1 < Z15.z15Buf.extent ∧
      Placed (Heap.setByte Z15.z15Heap 0 1 42) z15Placement (writeByte Z15.z15Mem 17 42) := by
  refine ⟨z15_placed, z15_lookup_zero, by decide, ?_⟩
  exact Placed.write (p := z15Placement) (mem := Z15.z15Mem) (id := 0) (a := Z15.z15Buf)
    z15_placed z15_lookup_zero (by decide) 42

theorem witness_placed_of_related :
    Z15.Related Z15.z15Heap Z15.z15Mem Z15.z15Base Z15.z15Rw Z15.z15Ro 17 1 17 1 ∧
      Placed Z15.z15Heap z15Placement Z15.z15Mem := by
  exact ⟨z15_related, z15_placed⟩

theorem witness_related_of_placed :
    Placed Z15.z15Heap z15Placement Z15.z15Mem ∧
      Z15.Related Z15.z15Heap Z15.z15Mem Z15.z15Base Z15.z15Rw Z15.z15Ro 17 1 17 1 := by
  exact ⟨z15_placed, z15_related_of_placed z15_placed⟩

theorem witness_state_read :
    RelatedState z15Placement (Heap.setByte Z15.z15Heap 0 1 42) (writeByte Z15.z15Mem 17 42)
      [(1, .slice Z15.z15Ro)]
      [(paramName 1, .ptr 17), (paramName 1 ++ "_len", .int 64 1)] ∧
    ((1, RelVal.slice Z15.z15Ro) : LocalId × RelVal) ∈
      [(1, RelVal.slice Z15.z15Ro)] ∧
    Slice.read? Z15.z15Ro (Heap.setByte Z15.z15Heap 0 1 42) 0 = .ok 42 ∧
    readByte (writeByte Z15.z15Mem 17 42) (z15Placement.addr Z15.z15Ro + 0) = some 42 := by
  refine ⟨relatedState_ro, by simp, Z15.z15_model_read, ?_⟩
  exact relatedState_ro.read (x := 1) (by simp) Z15.z15_model_read

theorem witness_bind_fresh :
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem [(0, .slice Z15.z15Rw)]
      [(paramName 0, .ptr 17), (paramName 0 ++ "_len", .int 64 1)] ∧
    Fresh "%r0" [(0, .slice Z15.z15Rw)] ∧
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem [(0, .slice Z15.z15Rw)]
      (("%r0", .ptr 17) ::
        [(paramName 0, .ptr 17), (paramName 0 ++ "_len", .int 64 1)]) := by
  exact ⟨relatedState_rw, fresh_r0_rw, relatedState_rw.bind_fresh fresh_r0_rw⟩

theorem witness_store :
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem [(0, .slice Z15.z15Rw)]
      [(paramName 0, .ptr 17), (paramName 0 ++ "_len", .int 64 1)] ∧
    ((0, RelVal.slice Z15.z15Rw) : LocalId × RelVal) ∈
      [(0, RelVal.slice Z15.z15Rw)] ∧
    Fresh "%r0" [(0, .slice Z15.z15Rw)] ∧
    Slice.write? Z15.z15Rw Z15.z15Heap 0 42 = .ok (Heap.setByte Z15.z15Heap 0 1 42) ∧
    0 < 2 ^ 63 ∧
    storeWitnessState.pc = "bb0" ∧
    storeWitnessState.env =
      [(paramName 0, .ptr 17), (paramName 0 ++ "_len", .int 64 1)] ∧
    storeWitnessState.mem = Z15.z15Mem ∧
    ∃ s1 : State,
      step noCalls (storeFunction 0 "%r0" 0 42) storeWitnessState = .jump s1 ∧
        s1.pc = "bb1" ∧
        s1.mem = writeByte Z15.z15Mem (z15Placement.addr Z15.z15Rw + 0) 42 ∧
        s1.next = storeWitnessState.next ∧
        RelatedState z15Placement (Heap.setByte Z15.z15Heap 0 1 42) s1.mem
          [(0, .slice Z15.z15Rw)] s1.env ∧
        Justified Z15.z15Heap z15Placement (z15Placement.addr Z15.z15Rw + 0) 1 ∧
        runFuel noCalls 2 (storeFunction 0 "%r0" 0 42) storeWitnessState =
          some (.ret none (writeByte Z15.z15Mem (z15Placement.addr Z15.z15Rw + 0) 42)) := by
  refine ⟨relatedState_rw, by simp, fresh_r0_rw, Z15.z15_model_write, by decide,
    rfl, rfl, rfl, ?_⟩
  exact store_segment relatedState_rw (by simp) fresh_r0_rw Z15.z15_model_write
    (by decide) storeWitnessState rfl rfl rfl

theorem witness_load :
    RelatedState z15Placement (Heap.setByte Z15.z15Heap 0 1 42) (writeByte Z15.z15Mem 17 42)
      [(1, .slice Z15.z15Ro)]
      [(paramName 1, .ptr 17), (paramName 1 ++ "_len", .int 64 1)] ∧
    ((1, RelVal.slice Z15.z15Ro) : LocalId × RelVal) ∈
      [(1, RelVal.slice Z15.z15Ro)] ∧
    Fresh "%r0" [(1, .slice Z15.z15Ro)] ∧
    Slice.read? Z15.z15Ro (Heap.setByte Z15.z15Heap 0 1 42) 0 = .ok 42 ∧
    0 < 2 ^ 63 ∧
    loadWitnessState.pc = "bb0" ∧
    loadWitnessState.env =
      [(paramName 1, .ptr 17), (paramName 1 ++ "_len", .int 64 1)] ∧
    loadWitnessState.mem = writeByte Z15.z15Mem 17 42 ∧
    ∃ s1 : State,
      step noCalls (loadFunction 1 "%r0" 0) loadWitnessState = .jump s1 ∧
        s1.pc = "bb1" ∧
        s1.mem = writeByte Z15.z15Mem 17 42 ∧
        s1.next = loadWitnessState.next ∧
        RelatedState z15Placement (Heap.setByte Z15.z15Heap 0 1 42)
          (writeByte Z15.z15Mem 17 42) [(1, .slice Z15.z15Ro)] s1.env ∧
        Justified (Heap.setByte Z15.z15Heap 0 1 42) z15Placement
          (z15Placement.addr Z15.z15Ro + 0) 1 ∧
        runFuel noCalls 2 (loadFunction 1 "%r0" 0) loadWitnessState =
          some (.ret (some (scalarTarget (.u8 42))) (writeByte Z15.z15Mem 17 42)) := by
  refine ⟨relatedState_ro, by simp, fresh_r0_ro, Z15.z15_model_read, by decide,
    rfl, rfl, rfl, ?_⟩
  exact load_segment relatedState_ro (by simp) fresh_r0_ro Z15.z15_model_read
    (by decide) loadWitnessState rfl rfl rfl

theorem witness_join :
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem
      [(0, .scalar (.bool true)), (1, .scalar (.u8 42)), (2, .scalar (.u8 7))]
      joinWitnessState.env ∧
    ((0, RelVal.scalar (Zjson.Core.Value.bool true)) : LocalId × RelVal) ∈
      [(0, RelVal.scalar (Zjson.Core.Value.bool true)),
       (1, RelVal.scalar (Zjson.Core.Value.u8 42)),
       (2, RelVal.scalar (Zjson.Core.Value.u8 7))] ∧
    ((1, RelVal.scalar (Zjson.Core.Value.u8 42)) : LocalId × RelVal) ∈
      [(0, RelVal.scalar (Zjson.Core.Value.bool true)),
       (1, RelVal.scalar (Zjson.Core.Value.u8 42)),
       (2, RelVal.scalar (Zjson.Core.Value.u8 7))] ∧
    ((2, RelVal.scalar (Zjson.Core.Value.u8 7)) : LocalId × RelVal) ∈
      [(0, RelVal.scalar (Zjson.Core.Value.bool true)),
       (1, RelVal.scalar (Zjson.Core.Value.u8 42)),
       (2, RelVal.scalar (Zjson.Core.Value.u8 7))] ∧
    Fresh "%j0" [(0, .scalar (.bool true)), (1, .scalar (.u8 42)), (2, .scalar (.u8 7))] ∧
    joinWitnessState.pc = "bb0" ∧
    joinWitnessState.env = joinWitnessState.env ∧
    joinWitnessState.mem = Z15.z15Mem ∧
    ∃ s1 s2 : State,
      step noCalls (joinFunction 0 1 2 "%j0") joinWitnessState = .jump s1 ∧
        s1.pc = (if true then "then" else "else") ∧
        step noCalls (joinFunction 0 1 2 "%j0") s1 = .jump s2 ∧
        s2.pc = "join" ∧
        s2.mem = Z15.z15Mem ∧
        s2.next = joinWitnessState.next ∧
        RelatedState z15Placement Z15.z15Heap Z15.z15Mem
          [(0, .scalar (.bool true)), (1, .scalar (.u8 42)), (2, .scalar (.u8 7))] s2.env ∧
        runFuel noCalls 3 (joinFunction 0 1 2 "%j0") joinWitnessState =
          some (.ret (some (if true then scalarTarget (.u8 42) else scalarTarget (.u8 7)))
            Z15.z15Mem) := by
  have hfresh : Fresh "%j0" [(0, .scalar (.bool true)), (1, .scalar (.u8 42)),
      (2, .scalar (.u8 7))] := by
    constructor
    · intro x v hx
      rcases List.mem_cons.mp hx with h | hx
      · cases h
        decide
      · rcases List.mem_cons.mp hx with h | hx
        · cases h
          decide
        · rcases List.mem_cons.mp hx with h | hx
          · cases h
            decide
          · cases hx
    · intro x v hx
      rcases List.mem_cons.mp hx with h | hx
      · cases h
        decide
      · rcases List.mem_cons.mp hx with h | hx
        · cases h
          decide
        · rcases List.mem_cons.mp hx with h | hx
          · cases h
            decide
          · cases hx
  refine ⟨relatedState_join, by simp, by simp, by simp, hfresh, rfl, rfl, rfl, ?_⟩
  exact join_segment relatedState_join (by simp) (by simp) (by simp) hfresh
    joinWitnessState rfl rfl rfl

theorem witness_entry_scalar :
    Placed Z15.z15Heap z15Placement Z15.z15Mem ∧
    (([(paramName 0, Ty.int 8)] : List (String × Ty)).map Prod.fst =
      ([(0, Zjson.Core.Value.u8 42)] :
        List (LocalId × Zjson.Core.Value)).map (fun kv => paramName kv.1)) ∧
    (([LeanLLVM.Value.int 8 42] : List LeanLLVM.Value) =
      ([(0, Zjson.Core.Value.u8 42)] :
        List (LocalId × Zjson.Core.Value)).map (fun kv => scalarTarget kv.2)) ∧
    (([(paramName 0, Ty.int 8)] : List (String × Ty)).map Prod.fst).Nodup ∧
    RelatedState z15Placement Z15.z15Heap Z15.z15Mem
      [(0, .scalar (.u8 42))]
      (LeanLLVM.Refinement.EntryState ⟨"", .void, [(paramName 0, .int 8)], []⟩
        [.int 8 42] Z15.z15Mem 1).env := by
  exact ⟨z15_placed, rfl, rfl, by simp,
    entry_scalar z15_placed [(0, .u8 42)] [(paramName 0, .int 8)] [.int 8 42]
      rfl rfl (by simp)⟩

#print axioms sepPlacement
#print axioms sepHeap
#print axioms storeWitnessState
#print axioms loadWitnessState
#print axioms joinWitnessState
#print axioms z15_placed
#print axioms z15_related
#print axioms z15_lookup_zero
#print axioms paramName_ne_len
#print axioms sepHeap_lookup_mem
#print axioms sepHeap_lookup_buf
#print axioms sep_placed
#print axioms relatedState_ro
#print axioms relatedState_rw
#print axioms relatedState_join
#print axioms fresh_r0_rw
#print axioms fresh_r0_ro
#print axioms witness_overlap
#print axioms witness_separated
#print axioms witness_read
#print axioms witness_write
#print axioms witness_placed_of_related
#print axioms witness_related_of_placed
#print axioms witness_state_read
#print axioms witness_bind_fresh
#print axioms witness_store
#print axioms witness_load
#print axioms witness_join
#print axioms witness_entry_scalar

end Zjson.Lowering.Rel
