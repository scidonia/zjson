/-
Shipped-path memory-safety consequences over the M1 model and C3 bridge.

This module assembles the concrete shipped-path consequences used by the
closure wave:

* `InputLive` input cell (the existing caller-input contract) and the static
  `empty_document` cell: a non-Zig input cell is not freeable, and the static
  empty cell is unconditionally non-Zig and not freeable, so the loads boundary
  cannot take an invalid or foreign free of an existing input or static cell.
* `docView_success_span_readable`: every byte the parser is asked to read is
  readable in the post-`docView` memory.
* `docView_release_once`: a buffer-protocol view acquires one borrow on the
  input cell and the deferred `PyBuffer_Release` discharges that exact borrow,
  restoring the original borrow count; a second release is refused when that
  count was zero (no double release).
* `fusedBoundary_fault_free`: the full `fusedLoads` boundary preserves the
  input and static cells, keeps well-formedness, leaves the static cell
  non-freeable and any non-Zig input cell non-freeable, and only hands the
  parser a readable span.
* `releaseOneAll_no_double_release`: discharging a multiplicities-safe owned
  list releases exactly the listed occurrences and leaves no released id
  owned, so a second release of the same occurrence is unavailable.
* `imageOps_c3_bridge`: the concrete payload image's input operations satisfy
  both `InputOps.Admissible` and the seven C3 call-level clauses.

The M7 parser frame certificates are exposed in `Integration/Memory`
(witness-qualified fresh-internal-outcome-cell frame and the P6 generic
`id ≠ outDesc.alloc` frame); `ParserFrameWall` keeps the structural
non-entailment counterexamples and the `ParserAdmissible` premise stays
explicit on every boundary theorem.
-/
import Zjson.MemoryBridge.InputBuffer
import Zjson.MemoryBridge.BuilderMultiplicity
import Zjson.MemoryBridge.BytesSink
import Zjson.MemoryBridge.C3Model
import Zjson.MemoryBridge.ParserFrame
import Zjson.MemoryBridge.ParserFrameWall

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

private theorem inputLive_cell_gen {m : Mem} {o : Ptr} {c : Cell}
    (h : InputLive m o) (hc : m.cells o.prov.id = some c) :
    c.gen = o.prov.gen := by
  obtain ⟨_, _, _, _, c0, hc0, hgen0⟩ := h
  rw [hc] at hc0
  injection hc0 with hh
  rw [hh]
  exact hgen0

/-- A live input cell whose cell is CPython-owned (not Zig) is not freeable in
M1: `free?` refuses it with `foreignFree`.  This is the source-level no-invalid-
free fact for the caller's Python argument object. -/
theorem inputCell_not_freeable {m : Mem} {o : Ptr}
    (h : InputLive m o) {c : Cell} (hc : m.cells o.prov.id = some c)
    (hown : c.owner ≠ .zig) :
    ∃ f : Fault, m.free? o = .error f := by
  have hgen : c.gen = o.prov.gen := inputLive_cell_gen h hc
  obtain ⟨hoff, _, _, hbor, _, _, _⟩ := h
  exact ⟨.foreignFree, Mem.free?_foreign hc hgen hown hoff hbor⟩

/-- The static `empty_document` cell is not freeable in M1. -/
theorem staticEmpty_not_freeable {m : Mem} {empty : Ptr}
    (h : StaticEmpty m empty) :
    ∃ f : Fault, m.free? empty = .error f := by
  obtain ⟨hoff, _, _, hbor, c, hc, hgen, _, hown, _⟩ := h
  exact ⟨.foreignFree, Mem.free?_foreign hc hgen hown hoff hbor⟩

private theorem ptr_readable_of_cells_preserved {m m' : Mem} {p : Ptr} {i : Nat}
    (hpres : ∀ (id : AllocId) (c : Cell),
      m.cells id = some c → m'.cells id = some c)
    (hread : p.Readable m i) : p.Readable m' i := by
  obtain ⟨c, hc, hgen, hbnd, hinit⟩ := hread
  exact ⟨c, hpres p.prov.id c hc, hgen, hbnd, hinit⟩

/-- Every byte of a successful `docView` span is readable in the post-view
memory, so the parser's span precondition holds for the actual view. -/
theorem docView_success_span_readable {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m : Mem} {view : DocView} {m' : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .ok view m') :
    ∀ i, i < view.span.len → view.span.ptr.Readable m' i := by
  have hok := docView_success_view hops hwf hempty hinput hdist hres
  obtain ⟨-, -, -, hvgood, -, -⟩ := hok
  intro i hi
  rcases hvgood with hzero | hpos
  · rw [hzero.1] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact hpos.2.2.2.2.1 i hi

/-- A buffer-protocol `docView` acquires one borrow on the input cell; the
deferred release discharges that borrow and restores the cell's original
borrow count.  If the pre-existing borrow count is zero, a second release
attempt is refused because the restored cell carries no borrow. -/
theorem docView_release_once {ops : InputOps} (hops : ops.Admissible)
    {empty o : Ptr} {m : Mem} {view : DocView} {m1 : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView ops empty m o = .ok view m1)
    (htok : ∃ tok, view.buffer = some tok) :
    ∃ (tok : Ptr) (m2 : Mem) (c0 : Cell),
      view.buffer = some tok ∧ tok = o ∧
        docViewDeinit ops view m1 = some m2 ∧ m2.WF ∧
        m1.cells o.prov.id = some (addBorrow c0) ∧
        m2.cells o.prov.id = some c0 ∧
        (c0.borrows = 0 → docViewDeinit ops view m2 = none) := by
  have hok := docView_success_view hops hwf hempty hinput hdist hres
  obtain ⟨hwf1, _, _, _, _, hbufsome⟩ := hok
  obtain ⟨tok, hbuf⟩ := htok
  obtain ⟨c0, hc0, hgen0, hm1set, htokEq⟩ := hbufsome tok hbuf
  let c1 : Cell := addBorrow c0
  have hcell1 : m1.cells o.prov.id = some c1 := by
    rw [hm1set]
    show (m.setCell o.prov.id (addBorrow c0)).cells o.prov.id = some c1
    simp [Mem.setCell, c1]
  have hgen1 : c1.gen = o.prov.gen := by simp [c1, addBorrow, hgen0]
  have hbor1 : c1.borrows ≠ 0 := by simp [c1, addBorrow]
  have hrel : ops.releaseBuffer m1 o = some
      (m1.setCell o.prov.id (subBorrow c1)) := by
    obtain ⟨m2, hrel0⟩ := hops.2.2.2.2.2.2 m1 o c1 hcell1 hgen1 hbor1
    obtain ⟨cr, hcr, _, _, hm⟩ := hops.2.2.2.2.2.1 m1 o m2 hrel0
    rw [hcell1] at hcr
    have hcr_eq : cr = c1 := by
      injection hcr with h
      exact h.symm
    subst hcr_eq
    rw [hm] at hrel0
    exact hrel0
  have hde1 : docViewDeinit ops view m1 =
      some (m1.setCell o.prov.id (subBorrow c1)) := by
    simp [docViewDeinit, hbuf, htokEq, hrel]
  have hc0_cell : (m1.setCell o.prov.id (subBorrow c1)).cells o.prov.id =
      some c0 := by
    show (if o.prov.id = o.prov.id then some (subBorrow c1) else _) = some c0
    simp [c1, subBorrow_addBorrow]
  have hwf2 : (m1.setCell o.prov.id (subBorrow c1)).WF := by
    rw [show subBorrow c1 = c0 from subBorrow_addBorrow c0]
    exact Mem.setCell_wf hwf1 hcell1 rfl
  have hsecond : c0.borrows = 0 → docViewDeinit ops view
      (m1.setCell o.prov.id (subBorrow c1)) = none := by
    intro hb0
    simp only [docViewDeinit, hbuf, htokEq]
    cases hr : ops.releaseBuffer (m1.setCell o.prov.id (subBorrow c1)) o with
    | none => rfl
    | some m3 =>
        obtain ⟨cr2, hcr2, _, hbr2, _⟩ :=
          hops.2.2.2.2.2.1 (m1.setCell o.prov.id (subBorrow c1)) o m3 hr
        rw [hc0_cell] at hcr2
        have hcr2_eq : cr2 = c0 := by
          injection hcr2 with h
          exact h.symm
        subst hcr2_eq
        exact absurd hbr2 (by simp [hb0])
  refine ⟨tok, m1.setCell o.prov.id (subBorrow c1), c0, hbuf, htokEq, ?_,
    ?_, hcell1, hc0_cell, ?_⟩
  · exact hde1
  · rw [show m1.setCell o.prov.id (subBorrow c1) =
      m1.setCell o.prov.id (subBorrow (addBorrow c0)) from rfl,
      subBorrow_addBorrow]
    exact Mem.setCell_wf hwf1 hcell1 rfl
  · exact hsecond

private theorem docViewDeinit_readable_preserved {ops : InputOps}
    (hops : ops.Admissible) {m m' : Mem} {view : DocView}
    (hde : docViewDeinit ops view m = some m')
    (hread : ∀ i, i < view.span.len → view.span.ptr.Readable m i) :
    ∀ i, i < view.span.len → view.span.ptr.Readable m' i := by
  cases hb : view.buffer with
  | none =>
      have hm' : m' = m := by
        simp only [docViewDeinit, hb] at hde
        injection hde with h
        exact h.symm
      subst hm'
      exact hread
  | some tok =>
      have hrel : ops.releaseBuffer m tok = some m' := by
        simpa [docViewDeinit, hb] using hde
      obtain ⟨c, hc, _, _, hm'⟩ := hops.2.2.2.2.2.1 m tok m' hrel
      rw [hm']
      intro i hi
      exact M1Aux.readable_setCell_borrows hc rfl rfl
        (fun _ _ => rfl) (hread i hi)

/-- The full `fusedLoads` boundary keeps the well-formed memory, preserves the
input and static cells, leaves both non-freeable, and passes only a readable
span to the parser. -/
theorem fusedBoundary_span_readable {ops : InputOps} (hops : ops.Admissible)
    {run : Mem → Span → ParseResult × Mem} (hrun : ParserAdmissible run)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∀ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) →
        match view with
        | none => True
        | some v => ∀ i, i < v.span.len → v.span.ptr.Readable m' i := by
  intro res m' view hout
  cases hdoc : docView ops empty m o with
  | fail why m1 =>
      have hout' : fusedBoundary ops run empty m o =
          some (.refused, m1, none) := by
        simp [fusedBoundary, hdoc]
      rw [hout'] at hout
      cases hout
      simp
  | ok view0 m1 =>
      have hok := docView_success_view hops hwf hempty hinput hdist hdoc
      obtain ⟨hwf1, _, _, _, _, _⟩ := hok
      have hspan := docView_success_span_readable hops hwf hempty hinput hdist hdoc
      cases hrunres : run m1 view0.span with
      | mk pres mRun =>
          have hparse := hrun m1 view0.span pres mRun hwf1 hspan hrunres
          obtain ⟨hwf2, hpres2⟩ := hparse
          have hspanRun : ∀ i, i < view0.span.len →
              view0.span.ptr.Readable mRun i :=
            fun i hi => ptr_readable_of_cells_preserved
              (fun id c hc => hpres2 id c hc) (hspan i hi)
          cases hde : docViewDeinit ops view0 mRun with
          | none =>
              have hout' : fusedBoundary ops run empty m o = none := by
                simp [fusedBoundary, hdoc, hrunres, hde]
              rw [hout'] at hout
              cases hout
          | some mEnd =>
              have hout' : fusedBoundary ops run empty m o =
                  some (pres, mEnd, some view0) := by
                simp [fusedBoundary, hdoc, hrunres, hde]
              rw [hout'] at hout
              cases hout
              intro i hi
              exact docViewDeinit_readable_preserved hops hde hspanRun i hi

/-- The full shipped loads boundary, conditional on its input boundary contract
and parser frame: well-formed output, preserved input and static cells, both
non-freeable, and only readable parser spans. -/
theorem fusedBoundary_fault_free {ops : InputOps} (hops : ops.Admissible)
    {run : Mem → Span → ParseResult × Mem} (hrun : ParserAdmissible run)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary ops run empty m o = some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c → m'.cells empty.prov.id = some c) ∧
      (∀ c : Cell, m.cells o.prov.id = some c → c.owner ≠ .zig →
        ∃ f : Fault, m'.free? o = .error f) ∧
      (∃ f : Fault, m'.free? empty = .error f) ∧
      (view = none ∨ ∃ v : DocView, view = some v ∧
        ∀ i, i < v.span.len → v.span.ptr.Readable m' i) := by
  have hpres := fusedBoundary_preserves hops hrun hwf hempty hinput hdist
  obtain ⟨res, m', view, hrunOut, hwf', hpresO, hpresE, _⟩ := hpres
  have hspan := fusedBoundary_span_readable hops hrun hwf hempty hinput hdist
    res m' view hrunOut
  have hfreeO : ∀ c : Cell, m.cells o.prov.id = some c → c.owner ≠ .zig →
      ∃ f : Fault, m'.free? o = .error f := by
    intro c hc hown
    have hgen : c.gen = o.prov.gen := inputLive_cell_gen hinput hc
    obtain ⟨hoff, _, _, hbor, _, _, _⟩ := hinput
    have hc' : m'.cells o.prov.id = some c := hpresO c hc
    exact ⟨.foreignFree, Mem.free?_foreign hc' hgen hown hoff hbor⟩
  have hfreeE : ∃ f : Fault, m'.free? empty = .error f := by
    obtain ⟨hoff, _, _, hbor, c, hc, hgen, _, hown, _⟩ := hempty
    have hc' : m'.cells empty.prov.id = some c := hpresE c hc
    exact ⟨.foreignFree, Mem.free?_foreign hc' hgen hown hoff hbor⟩
  refine ⟨res, m', view, hrunOut, hwf', hpresO, hpresE, hfreeO, hfreeE, ?_⟩
  cases view with
  | none => exact Or.inl rfl
  | some v => exact Or.inr ⟨v, rfl, hspan⟩

/-- The concrete payload-image input boundary satisfies both the shipped
`InputOps.Admissible` contract and the seven C3 call-level clauses. -/
theorem imageOps_c3_bridge (kindOf : ObjId → InputKind) :
    (imageOps kindOf).Admissible ∧ C3StrengthenedPostClauses (imageOps kindOf) := by
  have ha : (imageOps kindOf).Admissible := imageOps_admissible kindOf
  exact ⟨ha, c3_clauses_of_inputOps_admissible ha⟩

/-- The descriptor-aware payload-image input boundary satisfies both the
shipped `InputOps.Admissible` contract and the seven C3 call-level clauses. -/
theorem imageOpsWith_c3_bridge (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor) :
    (imageOpsWith kindOf descOf).Admissible ∧
      C3StrengthenedPostClauses (imageOpsWith kindOf descOf) := by
  have ha := imageOpsWith_admissible kindOf descOf
  exact ⟨ha, c3_clauses_of_inputOps_admissible ha⟩

/-- The concrete materialize boundary realized by `imageOps` preserves its
memory and non-freeability obligations under any parser frame. -/
theorem imageOps_fusedBoundary_fault_free (kindOf : ObjId → InputKind)
    {run : Mem → Span → ParseResult × Mem} (hrun : ParserAdmissible run)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary (imageOps kindOf) run empty m o = some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c → m'.cells empty.prov.id = some c) ∧
      (∀ c : Cell, m.cells o.prov.id = some c → c.owner ≠ .zig →
        ∃ f : Fault, m'.free? o = .error f) ∧
      (∃ f : Fault, m'.free? empty = .error f) := by
  obtain ⟨res, m', view, hrunOut, hwf', hpresO, hpresE, hfreeO, hfreeE, _⟩ :=
    fusedBoundary_fault_free (imageOps_admissible kindOf) hrun hwf hempty hinput hdist
  exact ⟨res, m', view, hrunOut, hwf', hpresO, hpresE, hfreeO, hfreeE⟩

/-- The descriptor-aware payload-image input boundary preserves the input and
static cells on every `docView` failure path. -/
theorem imageOpsWith_docView_fail_preserves (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor)
    {empty o : Ptr} {m m' : Mem} {why : DocFail}
    (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView (imageOpsWith kindOf descOf) empty m o = .fail why m') :
    m' = m ∧ InputLive m' o ∧ StaticEmpty m' empty :=
  docView_fail_preserves_input (imageOpsWith_admissible kindOf descOf)
    hempty hinput hdist hres

/-- The descriptor-aware payload-image input boundary releases each acquired
buffer borrow exactly once and refuses a second release at zero borrows. -/
theorem imageOpsWith_docView_release_once (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor)
    {empty o : Ptr} {m : Mem} {view : DocView} {m1 : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView (imageOpsWith kindOf descOf) empty m o = .ok view m1)
    (htok : ∃ tok, view.buffer = some tok) :
    ∃ (tok : Ptr) (m2 : Mem) (c0 : Cell),
      view.buffer = some tok ∧ tok = o ∧
        docViewDeinit (imageOpsWith kindOf descOf) view m1 = some m2 ∧ m2.WF ∧
        m1.cells o.prov.id = some (addBorrow c0) ∧
        m2.cells o.prov.id = some c0 ∧
        (c0.borrows = 0 →
          docViewDeinit (imageOpsWith kindOf descOf) view m2 = none) :=
  docView_release_once (imageOpsWith_admissible kindOf descOf)
    hwf hempty hinput hdist hres htok

/-- Every byte of a successful descriptor-aware `docView` span is readable. -/
theorem imageOpsWith_docView_success_span_readable (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor)
    {empty o : Ptr} {m : Mem} {view : DocView} {m' : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id)
    (hres : docView (imageOpsWith kindOf descOf) empty m o = .ok view m') :
    ∀ i, i < view.span.len → view.span.ptr.Readable m' i :=
  docView_success_span_readable (imageOpsWith_admissible kindOf descOf)
    hwf hempty hinput hdist hres

/-- The full loads boundary over the descriptor-aware payload-image input
carrier preserves cells and non-freeability under any admissible parser frame. -/
theorem imageOpsWith_fusedBoundary_fault_free (kindOf : ObjId → InputKind)
    (descOf : ObjId → Option BufferDescriptor)
    {run : Mem → Span → ParseResult × Mem} (hrun : ParserAdmissible run)
    {empty o : Ptr} {m : Mem}
    (hwf : m.WF) (hempty : StaticEmpty m empty) (hinput : InputLive m o)
    (hdist : o.prov.id ≠ empty.prov.id) :
    ∃ res m' view,
      fusedBoundary (imageOpsWith kindOf descOf) run empty m o =
        some (res, m', view) ∧
      m'.WF ∧
      (∀ c : Cell, m.cells o.prov.id = some c → m'.cells o.prov.id = some c) ∧
      (∀ c : Cell, m.cells empty.prov.id = some c →
        m'.cells empty.prov.id = some c) ∧
      (∀ c : Cell, m.cells o.prov.id = some c → c.owner ≠ .zig →
        ∃ f : Fault, m'.free? o = .error f) ∧
      (∃ f : Fault, m'.free? empty = .error f) := by
  obtain ⟨res, m', view, hrunOut, hwf', hpresO, hpresE, hfreeO, hfreeE, _⟩ :=
    fusedBoundary_fault_free (imageOpsWith_admissible kindOf descOf) hrun
      hwf hempty hinput hdist
  exact ⟨res, m', view, hrunOut, hwf', hpresO, hpresE, hfreeO, hfreeE⟩

/-- Discharging a list of owned occurrences under multiplicity safety removes
exactly those occurrences and leaves no over-released id owned; a second
release of an exhausted id is therefore unavailable. -/
theorem releaseOneAll_no_double_release {S : Singletons} {s : Invocation}
    {ids : List ObjId}
    (hs : Invocation.MultiSafe S s)
    (hcount : ∀ o, ids.occurs o ≤ s.owned.occurs o)
    (herr : ∀ o ∈ ids, o ∉ s.errRefs) :
    Invocation.MultiSafe S (releaseOneAll s ids) ∧
      (∀ o, (releaseOneAll s ids).owned.occurs o =
        s.owned.occurs o - ids.occurs o) ∧
      (∀ o, ids.occurs o = s.owned.occurs o →
        o ∉ (releaseOneAll s ids).owned) := by
  have h := releaseOneAll_multiSafe (S := S) (s := s) (ids := ids) hs hcount herr
  refine ⟨h.1, h.2.1, ?_⟩
  intro o hEq hmem
  have hpos := List.occurs_pos_of_mem hmem
  have hocc := h.2.1 o
  rw [hEq, Nat.sub_self] at hocc
  omega

/-- The dumps private-buffer cleanup discharges a live slot's owned occurrence
exactly once and leaves it unavailable to a second release; an already-cleared
slot is the identity, so cleanup is idempotent. -/
theorem bytesSink_cleanup_release_once {S : Singletons} {s : Invocation}
    {sink : BytesSink} (hs : Invocation.Safe S s) (hrel : sink.Releaseable s) :
    Invocation.Safe S (sinkRelease s sink).1 ∧
      (sinkRelease s sink).2.obj = none ∧
      sinkRelease (sinkRelease s sink).1 (sinkRelease s sink).2 =
        sinkRelease s sink ∧
      (∀ o : ObjId, sink.obj = some o →
        o ∈ s.owned ∧ o ∉ s.errRefs ∧
          (sinkRelease s sink).1.owned.occurs o = s.owned.occurs o - 1 ∧
          o ∉ (sinkRelease s sink).1.owned) := by
  obtain ⟨hsafe', hnone, hidem⟩ := sinkRelease_safe hs hrel
  refine ⟨hsafe', hnone, hidem, ?_⟩
  intro o hobj
  have hrel' := hrel
  unfold BytesSink.Releaseable at hrel'
  rw [hobj] at hrel'
  obtain ⟨hown, herr⟩ := hrel'
  have hrelEq : (sinkRelease s sink).1 = s.release o := by
    simp [sinkRelease, hobj]
  have hrel1 : s.release o = s.releaseOne o :=
    (Invocation.releaseOne_eq_release_of_nodup hs.1.owned_nodup).symm
  have hm := Invocation.multiplicity_releaseOne (s := s) (o := o) hown
  have hoccEq : (s.releaseOne o).owned.occurs o = s.owned.occurs o - 1 := by
    have h1 := Invocation.multiplicity_eq_occurs (s.releaseOne o) o
    have h2 := Invocation.multiplicity_eq_occurs s o
    rw [← h1, ← h2]
    exact hm
  have hnot : o ∉ (s.releaseOne o).owned := by
    intro hmem
    have hocc1 : s.owned.occurs o = 1 :=
      List.occurs_eq_one_of_nodup_mem hs.1.owned_nodup hown
    have hocc0 : (s.releaseOne o).owned.occurs o = 0 := by
      change (List.removeFirstOwned s.owned o).occurs o = 0
      rw [List.occurs_removeFirstOwned hown, hocc1]
    have hpos := List.occurs_pos_of_mem hmem
    omega
  refine ⟨hown, herr, ?_, ?_⟩
  · rw [hrelEq, hrel1]
    exact hoccEq
  · rw [hrelEq, hrel1]
    exact hnot

/-- The concrete witness input cell is CPython-owned and non-freeable. -/
theorem witness_inputCell_not_freeable :
    ∃ f : Fault, witnessMem.free? witnessInputPtr = .error f := by
  refine inputCell_not_freeable (c := witnessInputCell) witnessInputLive ?_ ?_
  · show witnessMem.cells 0 = some witnessInputCell
    rfl
  · decide

/-- A concrete boundary whose input contract fails on a bad span pointer. -/
def badUnicodeOps : InputOps :=
  { sampleOps .unicode with
      unicodeUtf8 := fun _ _ =>
        some (⟨⟨0, 0⟩, 1, 1, true, false⟩, 1) }

theorem badUnicodeOps_not_admissible : ¬ badUnicodeOps.Admissible := by
  intro h
  have hgood := h.1 witnessMem witnessInputPtr
    ⟨⟨0, 0⟩, 1, 1, true, false⟩ 1 rfl rfl (by decide)
  exact absurd hgood.2.1 (by decide)

/-- The two boundary premises are independent: `ParserAdmissible` does not
entail `InputOps.Admissible`, and `InputOps.Admissible` does not entail
`ParserAdmissible`.  Both are required by `fusedBoundary_preserves` and
`fusedBoundary_fault_free`. -/
theorem fusedBoundary_premises_independent :
    (∃ (ops : InputOps) (run : Mem → Span → ParseResult × Mem),
      ops.Admissible ∧ ¬ ParserAdmissible run) ∧
    (∃ (ops : InputOps) (run : Mem → Span → ParseResult × Mem),
      ¬ ops.Admissible ∧ ParserAdmissible run) := by
  constructor
  · exact inputOps_admissible_not_entail_parserAdmissible
  · exact ⟨badUnicodeOps, allocParser, badUnicodeOps_not_admissible,
      allocParser_admissible⟩

/-! ## Axiom census -/

#print axioms Zjson.MemoryBridge.inputCell_not_freeable
#print axioms Zjson.MemoryBridge.staticEmpty_not_freeable
#print axioms Zjson.MemoryBridge.docView_success_span_readable
#print axioms Zjson.MemoryBridge.docView_release_once
#print axioms Zjson.MemoryBridge.fusedBoundary_span_readable
#print axioms Zjson.MemoryBridge.fusedBoundary_fault_free
#print axioms Zjson.MemoryBridge.imageOps_c3_bridge
#print axioms Zjson.MemoryBridge.imageOpsWith_c3_bridge
#print axioms Zjson.MemoryBridge.imageOps_fusedBoundary_fault_free
#print axioms Zjson.MemoryBridge.imageOpsWith_docView_fail_preserves
#print axioms Zjson.MemoryBridge.imageOpsWith_docView_release_once
#print axioms Zjson.MemoryBridge.imageOpsWith_docView_success_span_readable
#print axioms Zjson.MemoryBridge.imageOpsWith_fusedBoundary_fault_free
#print axioms Zjson.MemoryBridge.releaseOneAll_no_double_release
#print axioms Zjson.MemoryBridge.badUnicodeOps_not_admissible
#print axioms Zjson.MemoryBridge.fusedBoundary_premises_independent
#print axioms Zjson.MemoryBridge.bytesSink_cleanup_release_once
#print axioms Zjson.MemoryBridge.witness_inputCell_not_freeable

end Zjson.MemoryBridge
