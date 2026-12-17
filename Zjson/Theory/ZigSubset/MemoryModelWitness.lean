/-
Non-vacuity witnesses for the M1 memory model: concrete model computations for
the lifetime and access faults, the Z0 and CPython instances, and an inhabited
FFI boundary, followed by the dependency census.

The concrete memories are built from `Mem.empty.alloc`, so their well-formedness
comes from `Mem.empty_WF` and `Mem.alloc_wf` rather than a decision procedure.
-/

import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.Theory.ZigSubset.MemoryModel

open Zjson.Core (PtrDesc)

/-! ## Concrete model computations -/

theorem witness_memfault_roundtrip (f : Zjson.Semantics.Model.MemFault) :
    (Fault.ofMemFault f).toMemFault? = some f :=
  Fault.toMemFault?_ofMemFault f

theorem witness_empty_wf : Mem.empty.WF :=
  Mem.empty_WF

def basePtr : Ptr := (Mem.empty.alloc 4 .zig).1

def baseMem : Mem := (Mem.empty.alloc 4 .zig).2

theorem witness_alloc_offset : basePtr.offset = 0 :=
  Mem.alloc_ptr_offset Mem.empty 4 .zig

theorem witness_alloc_width : basePtr.width = 1 :=
  Mem.alloc_ptr_width Mem.empty 4 .zig

theorem witness_alloc_not_borrowed : basePtr.borrowed = false :=
  Mem.alloc_ptr_not_borrowed Mem.empty 4 .zig

theorem witness_alloc_not_const : basePtr.isConst = false :=
  Mem.alloc_ptr_not_const Mem.empty 4 .zig

theorem witness_alloc_gen : basePtr.prov.gen = 0 :=
  rfl

theorem witness_alloc_id : basePtr.prov.id = 0 :=
  rfl

theorem witness_alloc_live : basePtr.Live baseMem :=
  Mem.alloc_live Mem.empty 4 .zig

theorem witness_alloc_wf : baseMem.WF :=
  Mem.alloc_wf Mem.empty_WF 4 .zig

theorem witness_alloc_cell :
    baseMem.cells basePtr.prov.id = some (Cell.fresh 0 4 .zig) :=
  Mem.alloc_fresh_cell (m := Mem.empty) rfl 4 .zig

theorem witness_free_ok : (baseMem.free? basePtr).isOk = true := by
  decide

theorem witness_free_doubleFree :
    ∀ m' : Mem, baseMem.free? basePtr = .ok m' →
      m'.free? basePtr = .error .doubleFree := by
  intro m' h
  exact Mem.free_free_doubleFree (Mem.alloc_wf Mem.empty_WF 4 .zig) h

theorem witness_load_after_free :
    ∀ m' : Mem, baseMem.free? basePtr = .ok m' →
      basePtr.load? m' 0 = .error .deadAllocation := by
  intro m' h
  exact Ptr.load_after_free h

theorem witness_load_uninit :
    basePtr.load? baseMem 0 = .error .uninitializedRead := by
  refine Ptr.load_uninit (c := Cell.fresh 0 4 .zig) witness_alloc_cell rfl ?_ ?_
  · decide
  · decide

theorem witness_load_oob :
    basePtr.load? baseMem 4 = .error .outOfBounds := by
  refine Ptr.load_oob (c := Cell.fresh 0 4 .zig) witness_alloc_cell rfl ?_
  decide

theorem witness_store_ok : (basePtr.store? baseMem 0 9).isOk = true := by
  decide

theorem witness_store_read :
    ∀ m' : Mem, basePtr.store? baseMem 0 9 = .ok m' →
      basePtr.load? m' 0 = .ok 9 := by
  intro m' h
  have h9 := Ptr.load_store_byte h rfl
  rw [h9]

theorem witness_store_oob :
    basePtr.store? baseMem 4 1 = .error .outOfBounds := by
  refine Ptr.store_oob (c := Cell.fresh 0 4 .zig) witness_alloc_cell rfl rfl ?_
  decide

theorem witness_store_const :
    ({ basePtr with isConst := true } : Ptr).store? baseMem 0 1 = .error .readOnlyWrite :=
  Ptr.store_const rfl 0 1

theorem witness_retain_ok : (baseMem.retain? basePtr).isOk = true := by
  decide

theorem witness_retain_refs :
    ∀ m' : Mem, baseMem.retain? basePtr = .ok m' →
      ∃ c, m'.cells basePtr.prov.id = some c ∧ c.refs = 1 := by
  intro m' h
  obtain ⟨c, hc, _, _, hm'⟩ := Mem.retain?_ok_shape h
  have hfresh := witness_alloc_cell
  rw [hfresh] at hc
  have hc' : Cell.fresh 0 4 .zig = c := Option.some.inj hc
  refine ⟨{ c with refs := c.refs + 1 }, ?_, ?_⟩
  · rw [hm']
    simp [Mem.setCell]
  · rw [← hc']
    rfl

theorem witness_release_overRelease :
    baseMem.release? basePtr = .error .overRelease :=
  Mem.release?_overRelease (c := Cell.fresh 0 4 .zig) witness_alloc_cell rfl rfl
    (by decide) rfl

theorem witness_borrow_blocks_free :
    ∀ m₁ : Mem, baseMem.borrow? basePtr = .ok m₁ →
      m₁.free? basePtr = .error .stillBorrowed := by
  intro m₁ h
  exact Mem.borrow_then_free_stillBorrowed h witness_alloc_cell rfl rfl rfl rfl rfl

theorem witness_foreign_free :
    (Mem.empty.alloc 4 .cpython).2.free? (Mem.empty.alloc 4 .cpython).1 =
      .error .foreignFree :=
  Mem.free?_foreign (c := Cell.fresh 0 4 .cpython)
    (Mem.alloc_fresh_cell (m := Mem.empty) rfl 4 .cpython) rfl (by decide) rfl rfl

def borrowedPtr : Ptr := (Mem.empty.alloc 4 .borrowed).1

def borrowedMem : Mem := (Mem.empty.alloc 4 .borrowed).2

theorem witness_borrowed_retain :
    borrowedMem.retain? borrowedPtr = .error .foreignFree :=
  Mem.retain?_borrowed (c := Cell.fresh 0 4 .borrowed)
    (Mem.alloc_fresh_cell (m := Mem.empty) rfl 4 .borrowed) rfl rfl (by decide)

theorem witness_borrowed_view_retain :
    baseMem.retain? { basePtr with borrowed := true } = .error .foreignFree :=
  Mem.retain?_borrowedPtr rfl

def otherPtr : Ptr := (baseMem.alloc 4 .zig).1

def otherMem : Mem := (baseMem.alloc 4 .zig).2

theorem witness_other_id : otherPtr.prov.id = 1 :=
  rfl

theorem witness_ids_ne : basePtr.prov.id ≠ otherPtr.prov.id := by
  decide

theorem witness_other_live : otherPtr.Live otherMem :=
  Mem.alloc_live baseMem 4 .zig

theorem witness_other_wf : otherMem.WF :=
  Mem.alloc_wf (Mem.alloc_wf Mem.empty_WF 4 .zig) 4 .zig

theorem witness_store_comm_ok :
    (basePtr.store? otherMem 0 7).isOk = true := by
  decide

theorem witness_store_comm :
    ∀ m₁ m₂ m₁' : Mem,
      basePtr.store? otherMem 0 7 = .ok m₁ →
      otherPtr.store? otherMem 0 8 = .ok m₂ →
      otherPtr.store? m₁ 0 8 = .ok m₁' →
      ∃ m₂', basePtr.store? m₂ 0 7 = .ok m₂' ∧ m₂' = m₁' := by
  intro m₁ m₂ m₁' h₁ h₂ h₃
  exact Ptr.store_store_comm witness_ids_ne h₁ h₂ h₃

/-! ## The Z0 and CPython instances -/

def baseDesc : PtrDesc := ⟨0, 0, .u8, false, true⟩

theorem witness_toPtrDesc : basePtr.toPtrDesc? .u8 = some baseDesc :=
  rfl

theorem witness_read_sound :
    ∀ m' : Mem, basePtr.store? baseMem 0 9 = .ok m' →
      ∃ n, Zjson.Semantics.Model.Ptr.read? baseDesc m'.toHeap 0 = .ok n := by
  intro m' h
  exact z0_read_sound witness_toPtrDesc (Ptr.store_readable h rfl)

theorem witness_read_byte :
    ∀ m' : Mem, basePtr.store? baseMem 0 9 = .ok m' →
      Zjson.Semantics.Model.Ptr.read? baseDesc m'.toHeap 0 = .ok 9 := by
  intro m' h
  have h9 := z0_read_eq witness_toPtrDesc (Ptr.load_store_byte h rfl)
  rw [h9]

theorem witness_write_sound :
    ∀ m' : Mem, basePtr.store? baseMem 0 9 = .ok m' →
      Zjson.Semantics.Model.Ptr.write? baseDesc baseMem.toHeap 0 9 = .ok m'.toHeap := by
  intro m' h
  exact z0_write_sound witness_toPtrDesc h

theorem witness_checked_ptr_read :
    ∀ m' : Mem, basePtr.store? baseMem 0 9 = .ok m' →
      Zjson.Semantics.Exec.CheckedPtrRead baseDesc m'.toHeap 0 := by
  intro m' h
  exact z0_checked_ptr_read witness_toPtrDesc (Ptr.store_readable h rfl)

def sampleSingletons : Zjson.CPython.Singletons := ⟨0, 1, 2⟩

def sampleHeap : Zjson.CPython.Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .str { kind := .ascii, codePoints := [0x61] },
          refcnt := 1, immortal := false }) ]

def sampleInvocation : Zjson.CPython.Invocation :=
  { heap := sampleHeap, owned := [3], borrowed := [], err := none }

theorem witness_invocation_safe :
    Zjson.CPython.Invocation.Safe sampleSingletons sampleInvocation := by
  decide

theorem witness_ofInvocation_wf : (Mem.ofInvocation sampleInvocation).WF :=
  Mem.ofInvocation_WF sampleInvocation

theorem witness_cell_refs :
    ∀ c, (Mem.ofInvocation sampleInvocation).cells 3 = some c → c.refs = 1 := by
  intro c h
  rw [Mem.ofInvocation_cells_some h]
  decide

theorem witness_owned_live :
    ∀ o, o ∈ sampleInvocation.owned →
      (Mem.ofInvocation sampleInvocation).cells o ≠ none :=
  Mem.ofInvocation_owned_live
    (ownershipInvariant_of_wellFormed
      (Zjson.CPython.Invocation.Safe.wellFormed witness_invocation_safe))

theorem witness_machine_safe :
    (Machine.mk (Mem.ofInvocation sampleInvocation) [] 0).Safe := by
  refine ⟨Mem.ofInvocation_WF sampleInvocation, ?_⟩
  intro r h hmem
  simp at hmem

/-! ## The FFI boundary instance -/

/-- The model realized as a boundary: CPython allocation is the Zig allocator at
the `cpython` owner, incRef/decRef are `retain?`/`release?`, exposure borrows the
input cell and returns a read-only byte view of the same provenance, and
releasing a buffer is `unborrow?`. -/
def sampleBoundary : FFIBoundary :=
  { cpyAlloc := fun m ext =>
      let q := m.alloc ext .cpython
      some (q.1, q.2)
    cpyIncRef := fun m p =>
      match m.retain? p with
      | .ok m' => some m'
      | .error _ => none
    cpyDecRef := fun m p =>
      match m.release? p with
      | .ok m' => some m'
      | .error _ => none
    exposeBuffer := fun m p _ =>
      match m.borrow? p with
      | .ok m' => some ({ p with width := 1, isConst := true, borrowed := true }, m')
      | .error _ => none
    releaseBuffer := fun m p =>
      match m.unborrow? p with
      | .ok m' => some m'
      | .error _ => none }

theorem witness_sample_admissible : sampleBoundary.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, FFIBoundary.admissible_foreign sampleBoundary |>.1,
    FFIBoundary.admissible_foreign sampleBoundary |>.2⟩
  · intro m ext p m' hwf h
    have h' : ((m.alloc ext .cpython).1, (m.alloc ext .cpython).2) = (p, m') :=
      Option.some.inj h
    have hp : p = (m.alloc ext .cpython).1 := (congrArg Prod.fst h').symm
    have hm' : m' = (m.alloc ext .cpython).2 := (congrArg Prod.snd h').symm
    refine ⟨?_, ?_⟩
    · rw [hm']
      exact Mem.alloc_wf hwf ext .cpython
    · rw [hm', hp]
      obtain ⟨c, hc, hgen, hext, howner⟩ := Mem.alloc_cell_owner m ext .cpython
      exact ⟨c, hc, hgen, howner, hext⟩
  · intro m p m' hwf h
    cases hrt : m.retain? p with
    | error f =>
        simp only [sampleBoundary, hrt] at h
        cases h
    | ok m₁ =>
        have hm : m₁ = m' := by
          simpa only [sampleBoundary, hrt, Option.some.injEq] using h
        rw [← hm]
        obtain ⟨c, hc, hgen, _, hm₁⟩ := Mem.retain?_ok_shape hrt
        exact ⟨c, hc, hgen, hm₁⟩
  · intro m p m' hwf h
    cases hrl : m.release? p with
    | error f =>
        simp only [sampleBoundary, hrl] at h
        cases h
    | ok m₁ =>
        have hm : m₁ = m' := by
          simpa only [sampleBoundary, hrl, Option.some.injEq] using h
        rw [← hm]
        obtain ⟨c, hc, hgen, _, hrefs, hm₁⟩ := Mem.release?_ok_shape hrl
        exact Or.inl ⟨c, hc, hgen, hrefs, hm₁⟩
  · intro m p len q m' hwf h
    cases hbr : m.borrow? p with
    | error f =>
        simp only [sampleBoundary, hbr] at h
        cases h
    | ok m₁ =>
        simp only [sampleBoundary, hbr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hq, hm⟩ := h
        obtain ⟨c, hc, hgen, hm₁⟩ := Mem.borrow?_ok_shape hbr
        refine ⟨⟨c, hc, hgen, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hm, hm₁]
        · simp [← hq]
        · simp [← hq]
        · simp [← hq]
        · simp [← hq]
        · simp [← hq]
  · intro m p m' hwf hbor h
    cases hun : m.unborrow? p with
    | error f =>
        simp only [sampleBoundary, hun] at h
        cases h
    | ok m₁ =>
        have hm : m₁ = m' := by
          simpa only [sampleBoundary, hun, Option.some.injEq] using h
        rw [← hm]
        exact Mem.unborrow?_ok_shape hun

theorem witness_boundary_alloc_preserves :
    ∀ (m : Mem) (ext : Nat) (p : Ptr) (m' : Mem), m.WF →
      sampleBoundary.cpyAlloc m ext = some (p, m') → m'.WF ∧ p.Live m' :=
  (FFIBoundary.preserves witness_sample_admissible).1

theorem witness_incRef_effect :
    ∀ m' : Mem, sampleBoundary.cpyIncRef baseMem basePtr = some m' →
      ∃ c, m'.cells basePtr.prov.id = some c ∧ c.refs = 1 := by
  intro m' h
  cases hrt : baseMem.retain? basePtr with
  | error f =>
      simp only [sampleBoundary, hrt] at h
      cases h
  | ok m₁ =>
      have hm : m₁ = m' := by
        simpa only [sampleBoundary, hrt, Option.some.injEq] using h
      rw [hm] at hrt
      obtain ⟨c, hc, _, _, hm'⟩ := Mem.retain?_ok_shape hrt
      rw [witness_alloc_cell] at hc
      have hc' : Cell.fresh 0 4 .zig = c := Option.some.inj hc
      refine ⟨{ c with refs := c.refs + 1 }, ?_, ?_⟩
      · rw [hm']
        simp [Mem.setCell]
      · rw [← hc']
        rfl

theorem witness_expose_effect :
    ∀ (q : Ptr) (m' : Mem),
      sampleBoundary.exposeBuffer baseMem basePtr 4 = some (q, m') →
        q.prov = basePtr.prov ∧ q.offset = basePtr.offset ∧ q.width = 1 ∧
          q.isConst = true ∧ q.borrowed = true ∧
          ∃ c, m'.cells basePtr.prov.id = some c ∧ c.borrows = 1 := by
  intro q m' h
  cases hbr : baseMem.borrow? basePtr with
  | error f =>
      simp only [sampleBoundary, hbr] at h
      cases h
  | ok m₁ =>
      simp only [sampleBoundary, hbr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hq, hm⟩ := h
      rw [hm] at hbr
      obtain ⟨c, hc, _, hm₁⟩ := Mem.borrow?_ok_shape hbr
      rw [witness_alloc_cell] at hc
      have hc' : Cell.fresh 0 4 .zig = c := Option.some.inj hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [← hq]
      · simp [← hq]
      · simp [← hq]
      · simp [← hq]
      · simp [← hq]
      · refine ⟨{ c with borrows := c.borrows + 1 }, ?_, ?_⟩
        · rw [hm₁]
          simp [Mem.setCell]
        · rw [← hc']
          rfl

end Zjson.Theory.ZigSubset.MemoryModel

/-! ## Axiom census -/

#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_memfault_roundtrip
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_empty_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.basePtr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.baseMem
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_offset
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_width
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_not_borrowed
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_not_const
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_gen
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_id
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_live
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_alloc_cell
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_free_ok
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_free_doubleFree
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_load_after_free
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_load_uninit
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_load_oob
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_store_ok
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_store_read
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_store_oob
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_store_const
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_retain_ok
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_retain_refs
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_release_overRelease
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_borrow_blocks_free
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_foreign_free
#print axioms Zjson.Theory.ZigSubset.MemoryModel.borrowedPtr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.borrowedMem
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_borrowed_retain
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_borrowed_view_retain
#print axioms Zjson.Theory.ZigSubset.MemoryModel.otherPtr
#print axioms Zjson.Theory.ZigSubset.MemoryModel.otherMem
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_other_id
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_ids_ne
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_other_live
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_other_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_store_comm_ok
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_store_comm
#print axioms Zjson.Theory.ZigSubset.MemoryModel.baseDesc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_toPtrDesc
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_read_sound
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_read_byte
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_write_sound
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_checked_ptr_read
#print axioms Zjson.Theory.ZigSubset.MemoryModel.sampleSingletons
#print axioms Zjson.Theory.ZigSubset.MemoryModel.sampleHeap
#print axioms Zjson.Theory.ZigSubset.MemoryModel.sampleInvocation
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_invocation_safe
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_ofInvocation_wf
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_cell_refs
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_owned_live
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_machine_safe
#print axioms Zjson.Theory.ZigSubset.MemoryModel.sampleBoundary
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_sample_admissible
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_boundary_alloc_preserves
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_incRef_effect
#print axioms Zjson.Theory.ZigSubset.MemoryModel.witness_expose_effect
