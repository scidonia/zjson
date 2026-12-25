/-
Outer parser source coverage and the all-cell materialize frame.

`MaterializeInnerSource.lean` closes the value-branch denotation of
`materializeInner` and preserves the single protected outcome cell, but its
result type carries no final memory on the `Fail` exits and the denotation
does not state all-cell preservation for arbitrary pre-existing cells.  This
module adds the missing parser-lane source coverage:

* `TinyCallCellFrame`: the all-cell frame interface for a tiny-builder call,
  proved for the complete source tiny builder `tinyMaterializeFullOps`
  (`tinyMaterializeFullOps_cellFrame`);
* `materializeInnerSourceFinalMem` and `materializeInnerSourcePost`: the final
  memory of every `materializeInner` branch, including the deferred-deinit
  memory of the `Fail` exits (non-refused parser errors, the `finishValue`
  errors and the `validUtf8` `noMemory` exit);
* `materializeInnerSourcePost_frame`: for the full source parser operations and
  any all-cell-framing tiny builder, the strong all-cell frame theorem retains
  every pre-existing cell other than the outcome cell, unconditionally (no BOM
  or strict-UTF-8 premise);
* `materializeInnerParserExit_nonRefused_error`: every non-refused source
  parser error propagates as its exact `Fail` member with the deferred-deinit
  post-memory;
* `witnessMaterializeRun` and `witnessMaterializeRun_materializeTransition`:
  the witness-qualified parser step, parameterized over any `u : Utf8CheckOp`,
  over a fresh internal call-local outcome cell satisfies
  `MaterializeTransitionAdmissible` and hence `ParserAdmissible`.  This is a
  witness instantiation, not the ABI caller-supplied outcome-cell transition;
  the generic `materializeInnerSourcePost_frame` theorem covers any `u` and
  any explicit outcome cell with the exact `id ≠ outDesc.alloc` exclusion.

Writing an outcome cell that already existed necessarily changes that cell, so
exact all-cell preservation over arbitrary pre-existing cells is only possible
when the outcome cell is a fresh call-local cell; the general theorem states
the exact `id ≠ outDesc.alloc` form and the witness run allocates its outcome
cell internally and fresh.  The accepted-path C17 agreement no longer carries a
strict-UTF-8 premise (and non-UTF-8 refusals resolve to `badUtf8`), so the C19
value denotation carries no strict-UTF-8 premise (its ordinary mem/tiny/oracle
hypotheses remain).  The universal agreement of the source tiny
builder's constructed value with `ModelFused.tinyAccept` remains a separate
obligation (see the module report).
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.MaterializeInnerSource
import Zjson.ParserProof.FusedRefinement.SourceWalls.MaterializeFrameLemmas
import Zjson.MemoryBridge.ParserFrameWall
import Zjson.MemoryBridge.BuilderSourceWalls.TinyRunClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId PtrDesc Ty)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## All-cell frame interface for the tiny builder -/

/-- All-cell frame for a tiny-builder call: on well-formed memory with a
readable document at or below the 64-byte bound, the post-call memory stays
well-formed and retains every pre-existing cell exactly. -/
def TinyCallCellFrame (op : TinyMaterializeOps) : Prop :=
  ∀ (m : Mem) (doc : Ptr) (n : Nat), m.WF →
    (∀ i, i < n → doc.Readable m i) → n ≤ 64 →
      (op.call m doc n).2.WF ∧
        ∀ (id : AllocId) (c : Cell), m.cells id = some c →
          (op.call m doc n).2.cells id = some c

theorem mem_setCell_cells_other (m : Mem) (id : AllocId) (c : Cell)
    {j : AllocId} (hj : j ≠ id) :
    (m.setCell id c).cells j = m.cells j := by
  simp [Mem.setCell, hj]

/-- A single `Mem.alloc` preserves every pre-existing live cell. -/
theorem mem_alloc_cells_preserved {m : Mem} (hwf : m.WF)
    (extent : Nat) (owner : Owner) :
    (m.alloc extent owner).2.WF ∧
      ∀ (id : AllocId) (c : Cell), m.cells id = some c →
        (m.alloc extent owner).2.cells id = some c := by
  refine ⟨Mem.alloc_wf hwf extent owner, ?_⟩
  intro id c hc
  cases hfl : m.freeList with
  | nil =>
      have hne : id ≠ m.nextId := by
        intro heq
        rw [heq] at hc
        have hnone := hwf.nextId_free
        rw [hnone] at hc
        cases hc
      simp [Mem.alloc, hfl, hne, hc]
  | cons fid rest =>
      have hdead : m.cells fid = none := by
        apply hwf.freeList_dead
        simp [hfl]
      have hne : id ≠ fid := by
        intro heq
        rw [heq, hdead] at hc
        cases hc
      simp [Mem.alloc, hfl, hne, hc]

/-- The handle allocation of the tiny-builder wrapper preserves every
pre-existing cell and keeps memory well-formed. -/
theorem tinyAllocHandle_cells_preserved {m : Mem} (hwf : m.WF)
    (valueId : Nat) :
    (tinyAllocHandle m valueId).2.WF ∧
      ∀ (id : AllocId) (c : Cell), m.cells id = some c →
        (tinyAllocHandle m valueId).2.cells id = some c := by
  refine ⟨tinyAllocHandle_wf hwf valueId, ?_⟩
  intro id c hc
  let a := m.alloc 1 .cpython
  have hpres := (mem_alloc_cells_preserved hwf 1 .cpython).2 id c hc
  have hfresh : m.cells a.1.prov.id = none := by
    cases hfl : m.freeList with
    | nil =>
        have : a.1.prov.id = m.nextId := by simp [a, Mem.alloc, hfl]
        rw [this]
        exact hwf.nextId_free
    | cons fid rest =>
        have : a.1.prov.id = fid := by simp [a, Mem.alloc, hfl]
        rw [this]
        exact hwf.freeList_dead fid (by simp [hfl])
  have hne : id ≠ a.1.prov.id := by
    intro heq
    rw [heq, hfresh] at hc
    cases hc
  unfold tinyAllocHandle
  dsimp only
  rw [mem_setCell_cells_other _ _ _ hne]
  simpa only [a] using hpres

/-- The complete source tiny builder (`tinyMaterializeFullOps`, over an
admissible constructor portfolio) satisfies the all-cell frame. -/
theorem tinyMaterializeFullOps_cellFrame {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {inv0 : Invocation} (hms : Invocation.MultiSafe S inv0)
    (herr : inv0.err = none) :
    TinyCallCellFrame (tinyMaterializeFullOps S E ops inv0) := by
  intro m doc n hwf hread hnle
  have hle : ¬ tinyBoundBytes < n := by
    rw [tinyBoundBytes_eq]
    omega
  unfold tinyMaterializeFullOps tinyMaterializeOpsOfKeyRun
  dsimp only
  rw [if_neg hle]
  obtain ⟨hkey, -, hmemStart, hitems, herrStart, -⟩ :=
    tinyFullStart_invariant (S := S) (inv0 := inv0) hms herr hwf hread
      (by simpa [tinyBoundBytes_eq] using hnle)
  have hcur : (tinyFullStart S inv0 m doc n).st.cur.n ≤ tinyBoundBytes := by
    have hn64 : n ≤ tinyBoundBytes := by simpa [tinyBoundBytes_eq] using hnle
    simpa [tinyFullStart, tinyKeyBeginState, tinyKeyInitialState,
      tinyCoreStart, tinyCursorOfMem] using hn64
  have hrun := tinyFullRunStep_contract (S := S) (E := E)
    (ops := ops) hspec hkey herrStart hitems hcur
  rcases hout : tinyFullRunStep S E ops (tinyFullStart S inv0 m doc n) with
    ⟨res, ks'⟩
  have hrc : TinyFullRunContract S m
      (tinyFullStart S inv0 m doc n) ks' res := by
    have h := hrun.1
    rw [hout] at h
    exact h
  have hmem : ks'.st.mem = m := by
    rw [hrc.frameMem, hmemStart]
  dsimp only
  cases res with
  | error e =>
      dsimp only
      rw [show (tinyKeyClearErrorState ks').st.mem = ks'.st.mem from rfl, hmem]
      exact ⟨hwf, fun id c hc => hc⟩
  | ok o =>
      dsimp only
      rw [hmem]
      exact tinyAllocHandle_cells_preserved hwf o

/-! ## Final memory model, including the deferred-deinit `Fail` exits -/

/-- Final memory of an exact-form DOM constructor call (the constructor's
post-state memory, before any fused setup). -/
noncomputable def materializeInnerExactFormExitMem {S : Singletons} {A : AllocOp}
    {E : Env} (env : MaterializeInnerEnv S A E) (mInit : Mem) (doc : Ptr)
    (n : Nat) (form : MaterializeInnerExactForm) : Mem :=
  let s0 := materializeInnerBaseState env mInit doc n
  let front := (materializeInnerTrimBounds
    (materializeInnerDocumentBytes doc mInit) n).1
  match form with
  | .emptyList => (env.dom.newEmptyList s0).1.mem
  | .emptyDict => (env.dom.newEmptyDict s0).1.mem
  | .emptyString =>
      let src := materializeInnerDocPtrAt doc (front + 1)
      (env.dom.newAsciiString s0 src 0).1.mem
  | .trueLit => (env.dom.newTrue s0).1.mem
  | .falseLit => (env.dom.newFalse s0).1.mem
  | .nullLit => (env.dom.newNone s0).1.mem

/-- Final memory of the refusal mapping exit: write the refusal outcome fields
and run the deferred `snk.deinit()`. -/
noncomputable def materializeInnerRefusalMappingMem (st : FusedDomState)
    (m : Mem) (outDesc : PtrDesc) (refusal : ParserRefusal) : Mem :=
  if refusal.depth then
    let m1 := materializeInnerOutcomeFieldWrite m outDesc 0
      materializeInnerStatusDepthExceeded
    let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 16 refusal.offset
    (FusedDeinitDenotes m2 st).2
  else
    let mOut := materializeInnerWriteOutcome m outDesc
      materializeInnerStatusInvalid (rejectOfModel refusal.reason) refusal.offset
    (FusedDeinitDenotes mOut st).2

/-- Final memory of the bad-UTF-8 override refusal exit: write invalid status,
`reason_bad_utf8` and offset `n`, then run the deferred `snk.deinit()`. -/
noncomputable def materializeInnerExitBadUtf8Mem (st : FusedDomState)
    (m : Mem) (outDesc : PtrDesc) (n : Nat) : Mem :=
  let mOut := materializeInnerWriteOutcome m outDesc
    materializeInnerStatusInvalid materializeInnerReasonBadUtf8 n
  (FusedDeinitDenotes mOut st).2

/-- Final memory of the parser catch switch on every path, including the
deferred `snk.deinit()` on the non-refused `Fail` propagation exits and the
`finishValue` error exits. -/
noncomputable def materializeInnerParserExitMem {S : Singletons} {A : AllocOp}
    {E : Env} (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr)
    (n : Nat) (outDesc : PtrDesc) : Mem :=
  let pbytes := materializeInnerDocumentBytes doc m
  let s0 := materializeInnerBaseState env m doc n
  match parserRunSourceInv env.ops s0 with
  | .outOfFuel t => (FusedDeinitDenotes t.mem t.snk).2
  | .error t err =>
      match err with
      | .refused =>
          if t.sawHigh = true ∨ env.policy.isAscii pbytes n = false then
            match validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
            | .ok true mU _ =>
                materializeInnerRefusalMappingMem t.snk mU outDesc t.refusal
            | .ok false mU _ =>
                materializeInnerExitBadUtf8Mem t.snk mU outDesc n
            | .noMemory mU => (FusedDeinitDenotes mU t.snk).2
            | .overflow mU => mU
          else
            materializeInnerRefusalMappingMem t.snk t.mem outDesc t.refusal
      | .pyError => (FusedDeinitDenotes t.mem t.snk).2
      | .noMemory => (FusedDeinitDenotes t.mem t.snk).2
      | .badTape => (FusedDeinitDenotes t.mem t.snk).2
      | .other e => (FusedDeinitDenotes t.mem t.snk).2
  | .ok t =>
      let fin := materializeInnerFinishValue t.snk t.mem
      (FusedDeinitDenotes fin.2.2 fin.1).2

/-- Final memory of the complete `materializeInner` source model, with the
deferred-deinit post-memory on the `Fail` exits included.  On the value exits
this is the memory carried by the `MaterializeInnerResult.value`. -/
noncomputable def materializeInnerSourceFinalMem (S : Singletons) (A : AllocOp)
    (E : Env) (ops : ParserInvOps S) (tiny : TinyMaterializeOps)
    (u : Utf8CheckOp) (m : Mem) (doc : Ptr) (n : Nat)
    (outDesc : PtrDesc) : Mem :=
  let env := materializeInnerEnvOf S A E ops tiny u
  let m0 := materializeInnerWriteOutcome m outDesc 0 0 0
  let pbytes := materializeInnerDocumentBytes doc m
  if n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧ pbytes 2 = 0xBF then
    let m1 := materializeInnerOutcomeFieldWrite m0 outDesc 0
      materializeInnerStatusInvalid
    let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 8
      materializeInnerRejectByteOrderMark
    m2
  else
    match materializeInnerExactForm? pbytes n with
    | some form =>
        materializeInnerExactFormExitMem env m0 doc n form
    | none =>
        let tinyRes := MaterializeInnerTinyCall env.tiny m0 doc n
        match tinyRes.1 with
        | some _ => tinyRes.2
        | none => materializeInnerParserExitMem env tinyRes.2 doc n outDesc

/-- The `materializeInner` source model paired with its final memory on every
branch.  Its first projection is `materializeInnerSource`. -/
noncomputable def materializeInnerSourcePost (S : Singletons) (A : AllocOp)
    (E : Env) (ops : ParserInvOps S) (tiny : TinyMaterializeOps)
    (u : Utf8CheckOp) (m : Mem) (doc : Ptr) (n : Nat)
    (outDesc : PtrDesc) : MaterializeInnerResult × Mem :=
  (materializeInnerSource S A E ops tiny u m doc n outDesc,
   materializeInnerSourceFinalMem S A E ops tiny u m doc n outDesc)

theorem materializeInnerSourcePost_fst {S : Singletons} {A : AllocOp} {E : Env}
    (ops : ParserInvOps S) (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc) :
    (materializeInnerSourcePost S A E ops tiny u m doc n outDesc).1 =
      materializeInnerSource S A E ops tiny u m doc n outDesc := by
  rfl

private theorem validUtf8Source_wf_all {A : AllocOp} (hA : A.Admissible)
    {E : Utf8CheckOp} {pbytes : Nat → UInt8} {n : Nat} {m : Mem}
    (hwf : m.WF) :
    (match validUtf8Source A E pbytes n m with
     | .ok _ m' _ => m'.WF
     | .noMemory m' => m'.WF
     | .overflow m' => m'.WF) := by
  unfold validUtf8Source
  by_cases h1 : n ≤ 64
  · rw [if_pos h1]
    exact hwf
  · rw [if_neg h1]
    by_cases hov : 2 ^ 64 ≤ validUtf8Total n
    · rw [if_pos hov]
      exact hwf
    · rw [if_neg hov]
      by_cases h2 : validUtf8Total n ≤ 512
      · rw [if_pos h2]
        exact hwf
      · rw [if_neg h2]
        cases ha : A.alloc m (validUtf8Total n) with
        | none =>
            simp [ha]
            exact hwf
        | some pm =>
            rcases pm with ⟨p, m1⟩
            dsimp only
            have hgt : 64 < n := by omega
            have hnoov : validUtf8Total n < 2 ^ 64 := Nat.lt_of_not_le hov
            have hlarge : 512 < validUtf8Total n := by omega
            have hspec := validUtf8_heap_success (A := A) (E := E)
              (pbytes := pbytes) (n := n) (m := m) (p := p) (m1 := m1)
              hA hwf hgt hnoov hlarge ha
            exact hspec.2.2.2.1

/-- Any protected cell survives a deferred deinit and keeps the post-memory
well-formed. -/
private theorem fusedDeinit_preserves_cell {st : FusedDomState} {m : Mem}
    {id : AllocId} {c : Cell} (hwf : m.WF)
    (hprot : M1ProtectedCell id m st) (hcell : m.cells id = some c) :
    (FusedDeinitDenotes m st).2.WF ∧
      (FusedDeinitDenotes m st).2.cells id = some c :=
  ⟨FusedDeinitDenotes_wf hwf,
   FusedDeinitDenotes_preserves_cell_value hcell hprot⟩

/-- The deferred deinit preserves every cell outside the receiver's managed
pointers; in particular it keeps a protected pre-existing cell. -/
private theorem fusedDeinit_preserves_cell' {st : FusedDomState} {m : Mem}
    {id : AllocId} {c : Cell} (hwf : m.WF)
    (hprot : M1ProtectedCell id m st) (hcell : m.cells id = some c) :
    (FusedDeinitDenotes m st).2.WF ∧
      (FusedDeinitDenotes m st).2.cells id = some c :=
  fusedDeinit_preserves_cell hwf hprot hcell

/-- `finishValue` leaves the receiver's managed pointers, scratch state and
memory unchanged; only its root/pending bookkeeping may change. -/
private theorem materializeInnerFinishValue_frame {st : FusedDomState}
    {m : Mem} {stF : FusedDomState} {res : Except Fail (Option ObjId)}
    {mF : Mem}
    (h : materializeInnerFinishValue st m = (stF, res, mF)) :
    stF.stackPtr = st.stackPtr ∧
      stF.cachePtr = st.cachePtr ∧
      stF.base.scratch = st.base.scratch ∧ mF = m := by
  unfold materializeInnerFinishValue at h
  by_cases hf : st.base.frames.length ≠ 0
  · rw [if_pos hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg hf] at h
    cases hp : st.base.pending with
    | some e =>
        rw [hp] at h
        dsimp only at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
        rw [hp] at h
        cases hr : st.base.refs.root with
        | none =>
            rw [hr] at h
            dsimp only at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            exact ⟨rfl, rfl, rfl, rfl⟩
        | some r =>
            rw [hr] at h
            dsimp only at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            exact ⟨rfl, rfl, rfl, rfl⟩

private theorem materializeInnerRefusalMappingMem_frame
    {st : FusedDomState} {m : Mem} {outDesc : PtrDesc}
    {refusal : ParserRefusal} {id : AllocId} {c : Cell}
    (hmwf : m.WF) (hprot : M1ProtectedCell id m st)
    (hcell : m.cells id = some c) (hid : id ≠ outDesc.alloc) :
    (materializeInnerRefusalMappingMem st m outDesc refusal).WF ∧
      (materializeInnerRefusalMappingMem st m outDesc refusal).cells id =
        some c := by
  unfold materializeInnerRefusalMappingMem
  by_cases hd : refusal.depth = true
  · rw [if_pos hd]
    let m1 := materializeInnerOutcomeFieldWrite m outDesc 0
      materializeInnerStatusDepthExceeded
    let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 16 refusal.offset
    have hm1wf := materializeInnerOutcomeFieldWrite_wf hmwf outDesc 0
      materializeInnerStatusDepthExceeded
    have hm2wf := materializeInnerOutcomeFieldWrite_wf hm1wf outDesc 16
      refusal.offset
    have hm1cell : m1.cells id = some c := by
      rw [show m1.cells id = m.cells id from
        materializeInnerOutcomeFieldWrite_cells_other m outDesc 0 _ hid]
      exact hcell
    have hm2cell : m2.cells id = some c := by
      rw [show m2.cells id = m1.cells id from
        materializeInnerOutcomeFieldWrite_cells_other m1 outDesc 16 _ hid]
      exact hm1cell
    have hprot2 : M1ProtectedCell id m2 st :=
      M1ProtectedCell.of_cell hprot (by rw [hm2cell, hcell])
    exact fusedDeinit_preserves_cell hm2wf hprot2 hm2cell
  · have hdf : refusal.depth = false := by
      cases h : refusal.depth <;> simp_all
    rw [if_neg hd]
    let mOut := materializeInnerWriteOutcome m outDesc
      materializeInnerStatusInvalid (rejectOfModel refusal.reason)
      refusal.offset
    have houtwf := materializeInnerWriteOutcome_wf hmwf outDesc
      materializeInnerStatusInvalid (rejectOfModel refusal.reason)
      refusal.offset
    have houtcell : mOut.cells id = some c := by
      rw [show mOut.cells id = m.cells id from
        materializeInnerWriteOutcome_cells_other m outDesc _ _ _ hid]
      exact hcell
    have hprotO : M1ProtectedCell id mOut st :=
      M1ProtectedCell.of_cell hprot (by rw [houtcell, hcell])
    exact fusedDeinit_preserves_cell houtwf hprotO houtcell

private theorem materializeInnerExitBadUtf8Mem_frame
    {st : FusedDomState} {m : Mem} {outDesc : PtrDesc} {n : Nat}
    {id : AllocId} {c : Cell}
    (hmwf : m.WF) (hprot : M1ProtectedCell id m st)
    (hcell : m.cells id = some c) (hid : id ≠ outDesc.alloc) :
    (materializeInnerExitBadUtf8Mem st m outDesc n).WF ∧
      (materializeInnerExitBadUtf8Mem st m outDesc n).cells id = some c := by
  unfold materializeInnerExitBadUtf8Mem
  let mOut := materializeInnerWriteOutcome m outDesc
    materializeInnerStatusInvalid materializeInnerReasonBadUtf8 n
  have houtwf := materializeInnerWriteOutcome_wf hmwf outDesc
    materializeInnerStatusInvalid materializeInnerReasonBadUtf8 n
  have houtcell : mOut.cells id = some c := by
    rw [show mOut.cells id = m.cells id from
      materializeInnerWriteOutcome_cells_other m outDesc _ _ _ hid]
    exact hcell
  have hprotO : M1ProtectedCell id mOut st :=
    M1ProtectedCell.of_cell hprot (by rw [houtcell, hcell])
  exact fusedDeinit_preserves_cell houtwf hprotO houtcell

private theorem materializeInnerRefusalMappingMem_wf
    {st : FusedDomState} {m : Mem} {outDesc : PtrDesc}
    {refusal : ParserRefusal} (hmwf : m.WF) :
    (materializeInnerRefusalMappingMem st m outDesc refusal).WF := by
  unfold materializeInnerRefusalMappingMem
  by_cases hd : refusal.depth = true
  · rw [if_pos hd]
    exact FusedDeinitDenotes_wf
      (materializeInnerOutcomeFieldWrite_wf
        (materializeInnerOutcomeFieldWrite_wf hmwf outDesc 0
          materializeInnerStatusDepthExceeded)
        outDesc 16 refusal.offset)
  · rw [if_neg hd]
    exact FusedDeinitDenotes_wf
      (materializeInnerWriteOutcome_wf hmwf outDesc
        materializeInnerStatusInvalid (rejectOfModel refusal.reason)
        refusal.offset)

private theorem materializeInnerExitBadUtf8Mem_wf
    {st : FusedDomState} {m : Mem} {outDesc : PtrDesc} {n : Nat}
    (hmwf : m.WF) :
    (materializeInnerExitBadUtf8Mem st m outDesc n).WF := by
  unfold materializeInnerExitBadUtf8Mem
  exact FusedDeinitDenotes_wf
    (materializeInnerWriteOutcome_wf hmwf outDesc
      materializeInnerStatusInvalid materializeInnerReasonBadUtf8 n)

private theorem materializeInnerExactFormExitMem_frame
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    {mInit : Mem} {doc : Ptr} {n : Nat} {form : MaterializeInnerExactForm}
    (hmwf : mInit.WF) :
    (materializeInnerExactFormExitMem
        (materializeInnerEnvOf S A E
          (sourceFullInvOps S A E hA hL hU) tiny u) mInit doc n form).WF ∧
      ∀ (id : AllocId) (c : Cell), mInit.cells id = some c →
        (materializeInnerExactFormExitMem
          (materializeInnerEnvOf S A E
            (sourceFullInvOps S A E hA hL hU) tiny u)
          mInit doc n form).cells id = some c := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let s0 := materializeInnerBaseState env mInit doc n
  have hdomSpec := materializeInnerDefaultDomOps_spec (S := S) (A := A)
    (E := E) hA hL hU
  have hDomE : env.dom = materializeInnerDefaultDomOps S E H := rfl
  have hinv0 : ParserInv S s0 := by
    have h := materializeInnerBaseState_parserInv (S := S) (A := A) (E := E)
      H tiny u hInit hmwf doc n
    simpa only [s0, env] using h
  let mem :=
    match form with
    | .emptyList => (env.dom.newEmptyList s0).1.mem
    | .emptyDict => (env.dom.newEmptyDict s0).1.mem
    | .emptyString =>
        (env.dom.newAsciiString s0
          (materializeInnerDocPtrAt doc
            ((materializeInnerTrimBounds
              (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0).1.mem
    | .trueLit => (env.dom.newTrue s0).1.mem
    | .falseLit => (env.dom.newFalse s0).1.mem
    | .nullLit => (env.dom.newNone s0).1.mem
  change mem.WF ∧ ∀ (id : AllocId) (c : Cell), mInit.cells id = some c →
    mem.cells id = some c
  cases form with
  | emptyList =>
      dsimp only [mem]
      rcases hcall : env.dom.newEmptyList s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E H).newEmptyList s0 =
          (s1, built) := by simpa only [hDomE] using hcall
      have hrel : NewEmptyListCall E s0 s1 built := by
        have hs := hdomSpec.1 s0 hinv0
        rw [hcallD] at hs
        simpa using hs
      have hmem : s1.mem = mInit := by
        have h := hrel.1.mem_eq
        simpa [s0, materializeInnerBaseState] using h
      simp only [hcall]
      rw [hmem]
      exact ⟨hmwf, fun id c hc => hc⟩
  | emptyDict =>
      dsimp only [mem]
      rcases hcall : env.dom.newEmptyDict s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E H).newEmptyDict s0 =
          (s1, built) := by simpa only [hDomE] using hcall
      have hrel : NewEmptyDictCall E s0 s1 built := by
        have hs := hdomSpec.2.1 s0 hinv0
        rw [hcallD] at hs
        simpa using hs
      have hmem : s1.mem = mInit := by
        have h := hrel.1.mem_eq
        simpa [s0, materializeInnerBaseState] using h
      simp only [hcall]
      rw [hmem]
      exact ⟨hmwf, fun id c hc => hc⟩
  | trueLit =>
      dsimp only [mem]
      rcases hcall : env.dom.newTrue s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E H).newTrue s0 =
          (s1, built) := by simpa only [hDomE] using hcall
      have hrel : MaterializeInnerNewTrueCall S s0 s1 built := by
        have hs := hdomSpec.2.2.2.1 s0 hinv0
        rw [hcallD] at hs
        simpa using hs
      have hmem : s1.mem = mInit := by
        have h := hrel.1.mem_eq
        simpa [s0, materializeInnerBaseState] using h
      simp only [hcall]
      rw [hmem]
      exact ⟨hmwf, fun id c hc => hc⟩
  | falseLit =>
      dsimp only [mem]
      rcases hcall : env.dom.newFalse s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E H).newFalse s0 =
          (s1, built) := by simpa only [hDomE] using hcall
      have hrel : MaterializeInnerNewFalseCall S s0 s1 built := by
        have hs := hdomSpec.2.2.2.2.1 s0 hinv0
        rw [hcallD] at hs
        simpa using hs
      have hmem : s1.mem = mInit := by
        have h := hrel.1.mem_eq
        simpa [s0, materializeInnerBaseState] using h
      simp only [hcall]
      rw [hmem]
      exact ⟨hmwf, fun id c hc => hc⟩
  | nullLit =>
      dsimp only [mem]
      rcases hcall : env.dom.newNone s0 with ⟨s1, built⟩
      have hcallD : (materializeInnerDefaultDomOps S E H).newNone s0 =
          (s1, built) := by simpa only [hDomE] using hcall
      have hrel : MaterializeInnerNewNoneCall S s0 s1 built := by
        have hs := hdomSpec.2.2.2.2.2 s0 hinv0
        rw [hcallD] at hs
        simpa using hs
      have hmem : s1.mem = mInit := by
        have h := hrel.1.mem_eq
        simpa [s0, materializeInnerBaseState] using h
      simp only [hcall]
      rw [hmem]
      exact ⟨hmwf, fun id c hc => hc⟩
  | emptyString =>
      dsimp only [mem]
      have hchoose : env.dom.newAsciiString s0
          (materializeInnerDocPtrAt doc
            ((materializeInnerTrimBounds
              (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0 =
          materializeInnerChooseNewAscii S E s0
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds
                (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0 := by
        simp only [env, materializeInnerEnvOf, materializeInnerDefaultDomOps]
      by_cases hok : ∃ p : ParserState × ObjId,
          MaterializeInnerNewAsciiCall S E s0 p.1
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds
                (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0
            (.ok p.2)
      · obtain ⟨q, hqeq, hqcall⟩ :=
          materializeInnerChooseNewAscii_ok_of_exists hok
        have hchooseEq : env.dom.newAsciiString s0
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds
                (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0 =
            (q.1, .ok q.2) := by
          rw [hchoose]
          exact hqeq
        simp only [hchooseEq]
        obtain ⟨-, hliftOrFail⟩ := hqcall
        rcases hliftOrFail with hlift | hfail
        · rcases hlift with ⟨o, hbuilt, hnew⟩
          injection hbuilt with ho
          subst o
          obtain ⟨rArg, outArg, st, hsucc, hrarg, hkind, hlen, hcps,
            hbound, hcellStr, hms, hwriteImg, hinvS1, hi1, href1, hsaw1,
            hkey1, hco1, hframes1, hrecv⟩ := hnew
          rcases hwriteImg with ⟨cellW, hfreshCell, hmemEq, hmemWF,
            hotherMem, hdocW, hnW, hstorageW, hcontentW⟩
          refine ⟨hmemWF, ?_⟩
          intro id c hc
          have hc0 : s0.mem.cells id = some c := by
            simpa only [s0, materializeInnerBaseState] using hc
          by_cases hid : id = q.2
          · subst hid
            rw [hfreshCell] at hc0
            cases hc0
          · have h1 := hotherMem id hid
            rw [h1]
            simpa only [s0, materializeInnerBaseState] using hc
        · obtain ⟨hbuilt, -⟩ := hfail
          cases hbuilt
      · have hfailEq : materializeInnerChooseNewAscii S E s0
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds
                (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0 =
            (materializeInnerNewAsciiFailureState s0, .error .pyError) := by
          unfold materializeInnerChooseNewAscii
          rw [dif_neg hok]
        have hchooseEq : env.dom.newAsciiString s0
            (materializeInnerDocPtrAt doc
              ((materializeInnerTrimBounds
                (materializeInnerDocumentBytes doc mInit) n).1 + 1)) 0 =
            (materializeInnerNewAsciiFailureState s0, .error .pyError) := by
          rw [hchoose]; exact hfailEq
        have hmem : (materializeInnerNewAsciiFailureState s0).mem = mInit := by
          simp [materializeInnerNewAsciiFailureState, s0, materializeInnerBaseState]
        simp only [hchooseEq]
        rw [hmem]
        exact ⟨hmwf, fun id c hc => hc⟩

private theorem materializeInnerBaseState_protected {S : Singletons} {A : AllocOp}
    {E : Env} (env : MaterializeInnerEnv S A E) (m : Mem) (doc : Ptr)
    (n : Nat) {id : AllocId} {c : Cell} (hcell : m.cells id = some c) :
    M1ProtectedCell id (materializeInnerBaseState env m doc n).mem
      (materializeInnerBaseState env m doc n).snk := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change m.cells id ≠ none
    rw [hcell]
    exact Option.some_ne_none c
  · intro p hp
    have hp' : (materializeInnerSnkStart env.inv0 n).stackPtr = some p := by
      simpa only [materializeInnerBaseState] using hp
    rw [show (materializeInnerSnkStart env.inv0 n).stackPtr = none
      from rfl] at hp'
    cases hp'
  · intro p hp
    have hp' : (materializeInnerSnkStart env.inv0 n).cachePtr = some p := by
      simpa only [materializeInnerBaseState] using hp
    rw [show (materializeInnerSnkStart env.inv0 n).cachePtr = none
      from rfl] at hp'
    cases hp'
  · intro p hp
    have hp' : (materializeInnerSnkStart env.inv0 n).base.scratch.ptr =
        some p := by
      simpa only [materializeInnerBaseState] using hp
    change ScratchState.empty.ptr = some p at hp'
    cases hp'

private theorem parserRunState_frame_facts {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) {s : ParserState}
    (hinv : ParserInv S s) {id : AllocId} {c : Cell}
    (hprot : M1ProtectedCell id s.mem s.snk)
    (hcell : s.mem.cells id = some c) {r : ScanOutcome ParserState}
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s = r) :
    M1ProtectedCell id r.state.mem r.state.snk ∧
      r.state.mem.cells id = some c := by
  have hp := parserRunSourceInv_preserves_cell (S := S) (A := A) (E := E)
    hA hL hU (s := s) hinv hprot
  have hc := parserRunSourceInv_cell_content_eq (S := S) (A := A) (E := E)
    hA hL hU (s := s) hinv hcell hprot h
  refine ⟨?_, ?_⟩
  · change M1ProtectedCell id
      (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s).state.mem
      (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s).state.snk at hp
    rw [h] at hp
    simpa only [ScanOutcome.state] using hp
  · exact hc

private theorem materializeInnerParserExitMem_frame
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    {m : Mem} {doc : Ptr} {n : Nat} {outDesc : PtrDesc} {m' : Mem}
    (hmwf : m.WF)
    (h : materializeInnerParserExitMem
        (materializeInnerEnvOf S A E
          (sourceFullInvOps S A E hA hL hU) tiny u)
        m doc n outDesc = m') :
    m'.WF ∧
      ∀ (id : AllocId) (c : Cell), m.cells id = some c →
        id ≠ outDesc.alloc → m'.cells id = some c := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let s0 := materializeInnerBaseState env m doc n
  let pbytes := materializeInnerDocumentBytes doc m
  have hEnvOps : env.ops = H := rfl
  have hEnvA : env.ops.A = A := rfl
  have hinv0 : ParserInv S s0 := by
    have hh := materializeInnerBaseState_parserInv (S := S) (A := A) (E := E)
      H tiny u hInit hmwf doc n
    simpa only [s0, env] using hh
  have hcont := parserRunSourceInv_contract (S := S) H hA hinv0
  have hnotfuel : ∀ t, parserRunSourceInv H s0 ≠ .outOfFuel t := by
    intro t ht
    have hno := hcont.2.2.2
    unfold ParserOutcomeNotOutOfFuel at hno
    rw [ht] at hno
    exact hno
  change (match parserRunSourceInv env.ops s0 with
    | .outOfFuel t => (FusedDeinitDenotes t.mem t.snk).2
    | .error t err =>
        match err with
        | .refused =>
            if t.sawHigh = true ∨ env.policy.isAscii pbytes n = false then
              match validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
              | .ok true mU _ =>
                  materializeInnerRefusalMappingMem t.snk mU outDesc t.refusal
              | .ok false mU _ =>
                  materializeInnerExitBadUtf8Mem t.snk mU outDesc n
              | .noMemory mU => (FusedDeinitDenotes mU t.snk).2
              | .overflow mU => mU
            else
              materializeInnerRefusalMappingMem t.snk t.mem outDesc t.refusal
        | .pyError => (FusedDeinitDenotes t.mem t.snk).2
        | .noMemory => (FusedDeinitDenotes t.mem t.snk).2
        | .badTape => (FusedDeinitDenotes t.mem t.snk).2
        | .other e => (FusedDeinitDenotes t.mem t.snk).2
    | .ok t =>
        let fin := materializeInnerFinishValue t.snk t.mem
        (FusedDeinitDenotes fin.2.2 fin.1).2) = m' at h
  cases hrun : parserRunSourceInv env.ops s0 with
  | outOfFuel t =>
      rw [hrun] at h
      have hrH : parserRunSourceInv H s0 = .outOfFuel t := by
        simpa only [hEnvOps] using hrun
      exact False.elim (hnotfuel t hrH)
  | error t err =>
      rw [hrun] at h
      have hrunH : parserRunSourceInv H s0 = .error t err := by
        simpa only [hEnvOps] using hrun
      have hinvT : ParserInv S t := by
        have hh := hcont.1.inv
        rw [hrunH] at hh
        simpa only [ScanOutcome.state] using hh
      have htWF : t.mem.WF := hinvT.dom.wf
      have stateFacts : ∀ {id : AllocId} {c : Cell},
          m.cells id = some c →
          M1ProtectedCell id t.mem t.snk ∧ t.mem.cells id = some c := by
        intro id c hcell
        have hcell0 : s0.mem.cells id = some c := by
          simpa only [s0, materializeInnerBaseState] using hcell
        have hprot0 : M1ProtectedCell id s0.mem s0.snk := by
          simpa only [s0] using
            materializeInnerBaseState_protected env m doc n hcell
        exact parserRunState_frame_facts (S := S) (A := A) (E := E)
          hA hL hU hinv0 hprot0 hcell0 hrunH
      have hAenv : env.ops.A.Admissible := hA
      cases err with
      | refused =>
          try dsimp only at h
          by_cases hcond : t.sawHigh = true ∨
              env.policy.isAscii pbytes n = false
          · rw [if_pos hcond] at h
            cases hv : validUtf8Source env.ops.A env.utf8 pbytes n t.mem with
            | ok b mU free =>
                rw [hv] at h
                try dsimp only at h
                have hwfU : mU.WF := by
                  have hh := validUtf8Source_wf_all (A := env.ops.A)
                    (E := env.utf8) (pbytes := pbytes) (n := n)
                    (m := t.mem) hAenv htWF
                  rw [hv] at hh
                  dsimp only at hh
                  exact hh
                cases b with
                | true =>
                    rw [← h]
                    refine ⟨materializeInnerRefusalMappingMem_wf hwfU, ?_⟩
                    intro id c hcell hid
                    obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
                    have hprotU : M1ProtectedCell id mU t.snk := by
                      have hh := M1ProtectedCell.validUtf8Source_preserves
                        (A := env.ops.A) (E := env.utf8)
                        (pbytes := pbytes) (n := n) (m := t.mem)
                        (st := t.snk) (id := id) hAenv htWF hprotT
                      rw [hv] at hh
                      dsimp only at hh
                      exact hh
                    have hcellU : mU.cells id = some c := by
                      have hh := validUtf8Source_preserves_cell
                        (A := env.ops.A) (E := env.utf8)
                        (pbytes := pbytes) (n := n) (m := t.mem)
                        (id := id) hAenv htWF
                        (M1ProtectedCell.cells hprotT)
                      rw [hv] at hh
                      dsimp only at hh
                      rw [hh, hcellT]
                    exact (materializeInnerRefusalMappingMem_frame
                      (st := t.snk) (m := mU) (outDesc := outDesc)
                      (refusal := t.refusal) (id := id) (c := c)
                      hwfU hprotU hcellU hid).2
                | false =>
                    rw [← h]
                    refine ⟨materializeInnerExitBadUtf8Mem_wf hwfU, ?_⟩
                    intro id c hcell hid
                    obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
                    have hprotU : M1ProtectedCell id mU t.snk := by
                      have hh := M1ProtectedCell.validUtf8Source_preserves
                        (A := env.ops.A) (E := env.utf8)
                        (pbytes := pbytes) (n := n) (m := t.mem)
                        (st := t.snk) (id := id) hAenv htWF hprotT
                      rw [hv] at hh
                      dsimp only at hh
                      exact hh
                    have hcellU : mU.cells id = some c := by
                      have hh := validUtf8Source_preserves_cell
                        (A := env.ops.A) (E := env.utf8)
                        (pbytes := pbytes) (n := n) (m := t.mem)
                        (id := id) hAenv htWF
                        (M1ProtectedCell.cells hprotT)
                      rw [hv] at hh
                      dsimp only at hh
                      rw [hh, hcellT]
                    exact (materializeInnerExitBadUtf8Mem_frame
                      (st := t.snk) (m := mU) (outDesc := outDesc)
                      (n := n) (id := id) (c := c)
                      hwfU hprotU hcellU hid).2
            | noMemory mU =>
                rw [hv] at h
                try dsimp only at h
                have hwfU : mU.WF := by
                  have hh := validUtf8Source_wf_all (A := env.ops.A)
                    (E := env.utf8) (pbytes := pbytes) (n := n)
                    (m := t.mem) hAenv htWF
                  rw [hv] at hh
                  dsimp only at hh
                  exact hh
                rw [← h]
                refine ⟨FusedDeinitDenotes_wf hwfU, ?_⟩
                intro id c hcell hid
                obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
                have hprotU : M1ProtectedCell id mU t.snk := by
                  have hh := M1ProtectedCell.validUtf8Source_preserves
                    (A := env.ops.A) (E := env.utf8)
                    (pbytes := pbytes) (n := n) (m := t.mem)
                    (st := t.snk) (id := id) hAenv htWF hprotT
                  rw [hv] at hh
                  dsimp only at hh
                  exact hh
                have hcellU : mU.cells id = some c := by
                  have hh := validUtf8Source_preserves_cell
                    (A := env.ops.A) (E := env.utf8)
                    (pbytes := pbytes) (n := n) (m := t.mem)
                    (id := id) hAenv htWF
                    (M1ProtectedCell.cells hprotT)
                  rw [hv] at hh
                  dsimp only at hh
                  rw [hh, hcellT]
                exact (fusedDeinit_preserves_cell hwfU hprotU hcellU).2
            | overflow mU =>
                rw [hv] at h
                try dsimp only at h
                have hwfU : mU.WF := by
                  have hh := validUtf8Source_wf_all (A := env.ops.A)
                    (E := env.utf8) (pbytes := pbytes) (n := n)
                    (m := t.mem) hAenv htWF
                  rw [hv] at hh
                  dsimp only at hh
                  exact hh
                rw [← h]
                refine ⟨hwfU, ?_⟩
                intro id c hcell hid
                obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
                have hcellU : mU.cells id = some c := by
                  have hh := validUtf8Source_preserves_cell
                    (A := env.ops.A) (E := env.utf8)
                    (pbytes := pbytes) (n := n) (m := t.mem)
                    (id := id) hAenv htWF
                    (M1ProtectedCell.cells hprotT)
                  rw [hv] at hh
                  dsimp only at hh
                  rw [hh, hcellT]
                exact hcellU
          · rw [if_neg hcond] at h
            rw [← h]
            refine ⟨materializeInnerRefusalMappingMem_wf htWF, ?_⟩
            intro id c hcell hid
            obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
            exact (materializeInnerRefusalMappingMem_frame
              (st := t.snk) (m := t.mem) (outDesc := outDesc)
              (refusal := t.refusal) (id := id) (c := c)
              htWF hprotT hcellT hid).2
      | pyError =>
          try dsimp only at h
          rw [← h]
          refine ⟨FusedDeinitDenotes_wf htWF, ?_⟩
          intro id c hcell hid
          obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
          exact (fusedDeinit_preserves_cell htWF hprotT hcellT).2
      | noMemory =>
          try dsimp only at h
          rw [← h]
          refine ⟨FusedDeinitDenotes_wf htWF, ?_⟩
          intro id c hcell hid
          obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
          exact (fusedDeinit_preserves_cell htWF hprotT hcellT).2
      | badTape =>
          try dsimp only at h
          rw [← h]
          refine ⟨FusedDeinitDenotes_wf htWF, ?_⟩
          intro id c hcell hid
          obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
          exact (fusedDeinit_preserves_cell htWF hprotT hcellT).2
      | other e =>
          try dsimp only at h
          rw [← h]
          refine ⟨FusedDeinitDenotes_wf htWF, ?_⟩
          intro id c hcell hid
          obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
          exact (fusedDeinit_preserves_cell htWF hprotT hcellT).2
  | ok t =>
      rw [hrun] at h
      have hrunH : parserRunSourceInv H s0 = .ok t := by
        simpa only [hEnvOps] using hrun
      have hinvT : ParserInv S t := by
        have hh := hcont.1.inv
        rw [hrunH] at hh
        simpa only [ScanOutcome.state] using hh
      have htWF : t.mem.WF := hinvT.dom.wf
      have stateFacts : ∀ {id : AllocId} {c : Cell},
          m.cells id = some c →
          M1ProtectedCell id t.mem t.snk ∧ t.mem.cells id = some c := by
        intro id c hcell
        have hcell0 : s0.mem.cells id = some c := by
          simpa only [s0, materializeInnerBaseState] using hcell
        have hprot0 : M1ProtectedCell id s0.mem s0.snk := by
          simpa only [s0] using
            materializeInnerBaseState_protected env m doc n hcell
        exact parserRunState_frame_facts (S := S) (A := A) (E := E)
          hA hL hU hinv0 hprot0 hcell0 hrunH
      rcases hfin : materializeInnerFinishValue t.snk t.mem with
        ⟨stF, resFin, mF⟩
      simp only [hfin] at h
      try dsimp only at h
      obtain ⟨hsp, hcp, hscr, hmF⟩ :=
        materializeInnerFinishValue_frame hfin
      have hwfF : mF.WF := by
        rw [hmF]
        exact htWF
      refine ⟨?_, ?_⟩
      · rw [← h]
        exact FusedDeinitDenotes_wf hwfF
      · intro id c hcell hid
        obtain ⟨hprotT, hcellT⟩ := stateFacts hcell
        have hprotF : M1ProtectedCell id mF stF := by
          refine M1ProtectedCell.of_cell_ptrs hprotT ?_ hsp hcp hscr
          rw [hmF]
        have hcellF : mF.cells id = some c := by
          rw [hmF]
          exact hcellT
        rw [← h]
        exact (fusedDeinit_preserves_cell hwfF hprotF hcellF).2

private theorem materializeInnerTinyCall_frame {m0 : Mem} {doc : Ptr} {n : Nat}
    {tiny : TinyMaterializeOps} (htiny : TinyCallCellFrame tiny)
    (hm0wf : m0.WF)
    (hdoc0 : ∀ i, i < n → doc.Readable m0 i) :
    (MaterializeInnerTinyCall tiny m0 doc n).2.WF ∧
      ∀ (id : AllocId) (c : Cell), m0.cells id = some c →
        (MaterializeInnerTinyCall tiny m0 doc n).2.cells id = some c := by
  unfold MaterializeInnerTinyCall materializeInnerTinyCall
  by_cases hg : n > 0 ∧ n ≤ tinyDocumentBytes
  · rw [if_pos hg]
    have hn64 : n ≤ 64 := by simpa [tinyDocumentBytes] using hg.2
    exact htiny m0 doc n hm0wf hdoc0 hn64
  · rw [if_neg hg]
    exact ⟨hm0wf, fun id c hc => hc⟩

/-- The all-cell materialize frame for the full source parser operations:
every branch keeps well-formed memory and retains every pre-existing cell
other than the outcome cell, with no BOM or strict-UTF-8 premise.  The
`Fail` exits use the deferred-deinit post-memory of
`materializeInnerSourceFinalMem`. -/
theorem materializeInnerSourcePost_frame {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (htiny : TinyCallCellFrame tiny)
    (u : Utf8CheckOp) (m : Mem) (doc : Ptr) (n : Nat) (outDesc : PtrDesc)
    (r : MaterializeInnerResult) (m' : Mem)
    (h : materializeInnerSourcePost S A E
      (sourceFullInvOps S A E hA hL hU) tiny u m doc n outDesc = (r, m'))
    (hwf : m.WF)
    (hdoc0 : ∀ i, i < n → doc.Readable
      (materializeInnerWriteOutcome m outDesc 0 0 0) i) :
    m'.WF ∧
      ∀ (id : AllocId) (c : Cell), m.cells id = some c →
        id ≠ outDesc.alloc → m'.cells id = some c := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let m0 := materializeInnerWriteOutcome m outDesc 0 0 0
  let pbytes := materializeInnerDocumentBytes doc m
  have hm0wf : m0.WF := materializeInnerWriteOutcome_wf hwf outDesc 0 0 0
  have hm0cell : ∀ (id : AllocId) (c : Cell), m.cells id = some c →
      id ≠ outDesc.alloc → m0.cells id = some c := by
    intro id c hc hid
    rw [show m0.cells id = m.cells id from
      materializeInnerWriteOutcome_cells_other m outDesc 0 0 0 hid]
    exact hc
  have hmem : materializeInnerSourceFinalMem S A E H tiny u m doc n outDesc =
      m' := by
    have hh := congrArg Prod.snd h
    simpa only [materializeInnerSourcePost] using hh
  unfold materializeInnerSourceFinalMem at hmem
  dsimp only at hmem
  by_cases hbom : n ≥ 3 ∧ pbytes 0 = 0xEF ∧ pbytes 1 = 0xBB ∧
      pbytes 2 = 0xBF
  · rw [if_pos hbom] at hmem
    let m1 := materializeInnerOutcomeFieldWrite m0 outDesc 0
      materializeInnerStatusInvalid
    let m2 := materializeInnerOutcomeFieldWrite m1 outDesc 8
      materializeInnerRejectByteOrderMark
    have hmem' : m2 = m' := by
      simpa only [m2, m1, m0, pbytes] using hmem
    have hm1wf := materializeInnerOutcomeFieldWrite_wf hm0wf outDesc 0
      materializeInnerStatusInvalid
    have hm2wf := materializeInnerOutcomeFieldWrite_wf hm1wf outDesc 8
      materializeInnerRejectByteOrderMark
    rw [← hmem']
    refine ⟨hm2wf, ?_⟩
    intro id c hc hid
    have hc0 : m0.cells id = some c := hm0cell id c hc hid
    rw [show m2.cells id = m1.cells id from
      materializeInnerOutcomeFieldWrite_cells_other m1 outDesc 8 _ hid]
    rw [show m1.cells id = m0.cells id from
      materializeInnerOutcomeFieldWrite_cells_other m0 outDesc 0 _ hid]
    exact hc0
  · rw [if_neg hbom] at hmem
    cases hform : materializeInnerExactForm? pbytes n with
    | some form =>
        rw [hform] at hmem
        let mExact := materializeInnerExactFormExitMem env m0 doc n form
        have hmem' : mExact = m' := by
          simpa only [mExact, m0, pbytes, env, H] using hmem
        have hframe := materializeInnerExactFormExitMem_frame
          (S := S) (A := A) (E := E) hA hL hU hInit tiny u
          (mInit := m0) (doc := doc) (n := n) (form := form) hm0wf
        rw [← hmem']
        refine ⟨hframe.1, ?_⟩
        intro id c hc hid
        exact hframe.2 id c (hm0cell id c hc hid)
    | none =>
        rw [hform] at hmem
        dsimp only at hmem
        let tinyRes := MaterializeInnerTinyCall tiny m0 doc n
        have htinyFrame := materializeInnerTinyCall_frame (m0 := m0)
          (doc := doc) (n := n) (tiny := tiny) htiny hm0wf hdoc0
        have htinyResE : MaterializeInnerTinyCall env.tiny m0 doc n = tinyRes := rfl
        cases hres : tinyRes.1 with
        | some v =>
            rw [htinyResE, hres] at hmem
            try dsimp only at hmem
            have hmem' : tinyRes.2 = m' := by
              simpa only [tinyRes] using hmem
            rw [← hmem']
            refine ⟨htinyFrame.1, ?_⟩
            intro id c hc hid
            have h0 := hm0cell id c hc hid
            exact htinyFrame.2 id c h0
        | none =>
            rw [htinyResE, hres] at hmem
            try dsimp only at hmem
            have hmem' : materializeInnerParserExitMem env tinyRes.2 doc n
                outDesc = m' := by
              simpa only [tinyRes] using hmem
            have hparser := materializeInnerParserExitMem_frame
              (S := S) (A := A) (E := E) hA hL hU hInit tiny u
              (m := tinyRes.2) (doc := doc) (n := n) (outDesc := outDesc)
              (m' := m') htinyFrame.1 hmem'
            refine ⟨hparser.1, ?_⟩
            intro id c hc hid
            have h0 := hm0cell id c hc hid
            exact hparser.2 id c (htinyFrame.2 id c h0) hid

/-- The original-memory cell at the newly allocated identity is absent. -/
theorem mem_alloc_original_cells_none {m : Mem} (hwf : m.WF)
    (extent : Nat) (owner : Owner) :
    m.cells (m.alloc extent owner).1.prov.id = none := by
  cases hfl : m.freeList with
  | nil =>
      have h : (m.alloc extent owner).1.prov.id = m.nextId := by
        simp [Mem.alloc, hfl]
      rw [h]
      exact hwf.nextId_free
  | cons fid rest =>
      have h : (m.alloc extent owner).1.prov.id = fid := by
        simp [Mem.alloc, hfl]
      rw [h]
      exact hwf.freeList_dead fid (by simp [hfl])

/-- Non-refused `ScanError` to `Fail` mapping for the source error-union
coercion. -/
def scanErrorToFail? : ScanError → Option Fail
  | .pyError => some .pyError
  | .noMemory => some .noMemory
  | .badTape => some .badTape
  | .other e => some (.other e)
  | .refused => none

private theorem scanError_toFail?_of_ne_refused {e : ScanError}
    (hne : e ≠ .refused) :
    ∃ f : Fail, scanErrorToFail? e = some f ∧ ScanError.ofFail f = e := by
  cases e with
  | pyError => exact ⟨.pyError, rfl, rfl⟩
  | noMemory => exact ⟨.noMemory, rfl, rfl⟩
  | badTape => exact ⟨.badTape, rfl, rfl⟩
  | refused => exact absurd rfl hne
  | other err => exact ⟨.other err, rfl, rfl⟩

/-- Universal non-refused source-error coverage of the parser catch switch:
a non-refused `Parser.run` error propagates as its exact `Fail` member and its
final memory is the deferred-deinit memory of the exiting receiver state. -/
theorem materializeInnerParserExit_nonRefused_error
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    {m : Mem} {doc : Ptr} {n : Nat} {outDesc : PtrDesc}
    {t : ParserState} {e : ScanError}
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU)
      (materializeInnerBaseState
        (materializeInnerEnvOf S A E
          (sourceFullInvOps S A E hA hL hU) tiny u) m doc n) =
      .error t e)
    (hne : e ≠ .refused) :
    ∃ f : Fail, ScanError.ofFail f = e ∧
      materializeInnerParserExit
          (materializeInnerEnvOf S A E
            (sourceFullInvOps S A E hA hL hU) tiny u)
          m doc n outDesc = .fail f ∧
      materializeInnerParserExitMem
          (materializeInnerEnvOf S A E
            (sourceFullInvOps S A E hA hL hU) tiny u)
          m doc n outDesc = (FusedDeinitDenotes t.mem t.snk).2 := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  have hrunBase : parserRunSourceInv
      (materializeInnerEnvOf S A E H tiny u).ops
      (materializeInnerBaseState
        (materializeInnerEnvOf S A E H tiny u) m doc n) = .error t e := by
    change parserRunSourceInv H
      (materializeInnerBaseState
        (materializeInnerEnvOf S A E H tiny u) m doc n) = .error t e
    exact h
  obtain ⟨f, hf, hfe⟩ := scanError_toFail?_of_ne_refused hne
  refine ⟨f, hfe, ?_, ?_⟩
  · unfold materializeInnerParserExit
    dsimp only
    rw [hrunBase]
    cases e with
    | pyError =>
        dsimp only [scanErrorToFail?] at hf
        injection hf with hf'
        subst f
        dsimp only
    | noMemory =>
        dsimp only [scanErrorToFail?] at hf
        injection hf with hf'
        subst f
        dsimp only
    | badTape =>
        dsimp only [scanErrorToFail?] at hf
        injection hf with hf'
        subst f
        dsimp only
    | other err =>
        dsimp only [scanErrorToFail?] at hf
        injection hf with hf'
        subst f
        dsimp only
    | refused => exact absurd rfl hne
  · unfold materializeInnerParserExitMem
    dsimp only
    rw [hrunBase]
    cases e with
    | pyError => dsimp only
    | noMemory => dsimp only
    | badTape => dsimp only
    | other err => dsimp only
    | refused => exact absurd rfl hne

/-- Outer-source non-refused error coverage: on the BOM-free exact-form-none
tiny-fallback branch whose parser run ends in a non-refused error, the complete
`materializeInner` source model propagates that error as its exact `Fail`
member and its final memory is the parser state's deferred-deinit memory. -/
theorem materializeInnerSource_nonRefused_error
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    (hInit : Invocation.MultiSafe S (materializeInnerInitialInvocation S))
    (tiny : TinyMaterializeOps) (u : Utf8CheckOp)
    {m : Mem} {doc : Ptr} {n : Nat} {outDesc : PtrDesc}
    {t : ParserState} {e : ScanError}
    (hbom : ¬ (n ≥ 3 ∧
      materializeInnerDocumentBytes doc m 0 = 0xEF ∧
      materializeInnerDocumentBytes doc m 1 = 0xBB ∧
      materializeInnerDocumentBytes doc m 2 = 0xBF))
    (hform : materializeInnerExactForm?
      (materializeInnerDocumentBytes doc m) n = none)
    (htinyNone : (MaterializeInnerTinyCall tiny
      (materializeInnerWriteOutcome m outDesc 0 0 0) doc n).1 = none)
    (hrun : parserRunSourceInv (sourceFullInvOps S A E hA hL hU)
      (materializeInnerBaseState
        (materializeInnerEnvOf S A E
          (sourceFullInvOps S A E hA hL hU) tiny u)
        (MaterializeInnerTinyCall tiny
          (materializeInnerWriteOutcome m outDesc 0 0 0) doc n).2
        doc n) = .error t e)
    (hne : e ≠ .refused) :
    ∃ f : Fail, ScanError.ofFail f = e ∧
      materializeInnerSource S A E
          (sourceFullInvOps S A E hA hL hU) tiny u m doc n outDesc = .fail f ∧
      materializeInnerSourceFinalMem S A E
          (sourceFullInvOps S A E hA hL hU) tiny u m doc n outDesc =
        (FusedDeinitDenotes t.mem t.snk).2 := by
  let H := sourceFullInvOps S A E hA hL hU
  let env := materializeInnerEnvOf S A E H tiny u
  let m0 := materializeInnerWriteOutcome m outDesc 0 0 0
  let tinyRes := MaterializeInnerTinyCall tiny m0 doc n
  obtain ⟨f, hfe, hfailExit, hmemExit⟩ :=
    materializeInnerParserExit_nonRefused_error
      (S := S) (A := A) (E := E) hA hL hU hInit tiny u
      (m := tinyRes.2) (doc := doc) (n := n) (outDesc := outDesc)
      (t := t) (e := e) hrun hne
  have htinyNone' : (MaterializeInnerTinyCall env.tiny m0 doc n).1 = none := by
    simpa only [env, m0, materializeInnerEnvOf] using htinyNone
  have hbomS : ¬ (n ≥ 3 ∧
      materializeInnerDocumentBytes doc m 0 = 0xEF ∧
      materializeInnerDocumentBytes doc m 1 = 0xBB ∧
      materializeInnerDocumentBytes doc m 2 = 0xBF) := hbom
  refine ⟨f, hfe, ?_, ?_⟩
  · unfold materializeInnerSource materializeInnerSourceEnv
    dsimp only
    rw [if_neg hbomS]
    rw [show materializeInnerExactForm?
        (materializeInnerDocumentBytes doc m) n = none from hform]
    dsimp only
    simp only [env, m0, materializeInnerEnvOf,
      materializeInnerDefaultOutcomeOps, materializeInnerStatusOk,
      materializeInnerRejectNone]
    rw [show (MaterializeInnerTinyCall tiny
        (materializeInnerWriteOutcome m outDesc 0 0 0) doc n).1 = none from
      htinyNone]
    dsimp only
    exact hfailExit
  · unfold materializeInnerSourceFinalMem
    dsimp only
    rw [if_neg hbomS]
    rw [show materializeInnerExactForm?
        (materializeInnerDocumentBytes doc m) n = none from hform]
    dsimp only
    simp only [env, m0, materializeInnerEnvOf,
      materializeInnerDefaultOutcomeOps, materializeInnerStatusOk,
      materializeInnerRejectNone]
    rw [show (MaterializeInnerTinyCall tiny
        (materializeInnerWriteOutcome m outDesc 0 0 0) doc n).1 = none from
      htinyNone]
    dsimp only
    exact hmemExit

/-- The shipped tiny builder over the full source constructor portfolio. -/
noncomputable def shippedTinyOps : TinyMaterializeOps :=
  tinyMaterializeFullOps sampleSingletons dictEnv
    (shippedTinyConstructorOps sampleSingletons dictEnv)
    (materializeInnerInitialInvocation sampleSingletons)

theorem shippedTinyOps_cellFrame : TinyCallCellFrame shippedTinyOps := by
  have hl : dictEnv.layout.Assumptions := by
    simpa [dictEnv] using witness_pinnedLayout
  rcases hl with ⟨_, _, hfloat, hlong, huni, hseq, hdict, _, _, _⟩
  have henv : tinyConstructorEnv dictEnv :=
    ⟨hseq, hdict, huni, hlong, hfloat⟩
  have hspec := shippedTinyConstructorOps_spec
    (S := sampleSingletons) (E := dictEnv) henv
  have hms : Invocation.MultiSafe sampleSingletons
      (materializeInnerInitialInvocation sampleSingletons) :=
    Invocation.Safe.toMultiSafe
      (by decide : Invocation.Safe sampleSingletons
        (materializeInnerInitialInvocation sampleSingletons))
  exact tinyMaterializeFullOps_cellFrame (S := sampleSingletons) (E := dictEnv)
    (ops := shippedTinyConstructorOps sampleSingletons dictEnv) hspec hms rfl

/-- Witness-qualified materialize post memory over a fresh internal call-local
24-byte `Outcome` cell and an arbitrary UTF-8 checker `u`.  This is not the
ABI caller-supplied outcome-cell transition; for an arbitrary explicit outcome
cell use `materializeInnerSourcePost_frame` directly, whose frame excludes
exactly `outDesc.alloc`. -/
noncomputable def witnessMaterializePost (u : Utf8CheckOp) (m : Mem)
    (span : Zjson.MemoryBridge.Span) : MaterializeInnerResult × Mem :=
  let a := m.alloc 24 .cpython
  let outDesc : PtrDesc :=
    { alloc := a.1.prov.id, offset := 0, elem := .u8, isConst := false,
      many := false }
  materializeInnerSourcePost sampleSingletons m1Alloc dictEnv
    (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions))
    shippedTinyOps u a.2 span.ptr span.len outDesc

/-- Witness-qualified parser transition `Mem → Span → ParseResult × Mem` over
a fresh internal outcome cell and arbitrary checker `u`: returns a non-null
result only for an accepted value with status `ok`, and every other exit is
refused. -/
noncomputable def witnessMaterializeRun (u : Utf8CheckOp) (m : Mem)
    (span : Zjson.MemoryBridge.Span) :
    Zjson.MemoryBridge.ParseResult × Mem :=
  let post := witnessMaterializePost u m span
  let res : Zjson.MemoryBridge.ParseResult :=
    match post.1 with
    | .value (some _) _ _ _ status _ _ =>
        if status = materializeInnerStatusOk then .accepted else .refused
    | _ => .refused
  (res, post.2)

/-- The all-cell `MaterializeTransitionAdmissible` frame theorem for the
witness-qualified parser step over an arbitrary checker `u` and a fresh
internal outcome cell. -/
theorem witnessMaterializeRun_materializeTransition (u : Utf8CheckOp) :
    MaterializeTransitionAdmissible
      (fun m span res m' => witnessMaterializeRun u m span = (res, m')) := by
  intro m span res m' hstep hwf hread
  unfold witnessMaterializeRun at hstep
  dsimp only at hstep
  have hpost : (witnessMaterializePost u m span).2 = m' := by
    have hh := congrArg Prod.snd hstep
    simpa only [witnessMaterializePost] using hh
  let a := m.alloc 24 .cpython
  let outDesc : PtrDesc :=
    { alloc := a.1.prov.id, offset := 0, elem := .u8, isConst := false,
      many := false }
  have halloc := mem_alloc_cells_preserved hwf 24 .cpython
  have hawf : a.2.WF := halloc.1
  have haorig : m.cells a.1.prov.id = none :=
    mem_alloc_original_cells_none hwf 24 .cpython
  have hdoc0 : ∀ i, i < span.len → span.ptr.Readable
      (materializeInnerWriteOutcome a.2 outDesc 0 0 0) i := by
    intro i hi
    obtain ⟨c, hc, hg, hb, hin⟩ := hread i hi
    have hcA : a.2.cells span.ptr.prov.id = some c := halloc.2 _ _ hc
    have hne : span.ptr.prov.id ≠ outDesc.alloc := by
      intro heq
      rw [heq] at hc
      rw [haorig] at hc
      cases hc
    have hcM : (materializeInnerWriteOutcome a.2 outDesc 0 0 0).cells
        span.ptr.prov.id = some c := by
      rw [materializeInnerWriteOutcome_cells_other a.2 outDesc 0 0 0 hne]
      exact hcA
    exact ⟨c, hcM, hg, hb, hin⟩
  have hpostEq : materializeInnerSourcePost sampleSingletons m1Alloc dictEnv
      (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
        (by decide : dictEnv.layout.sequence.Assumptions)
        (by decide : dictEnv.layout.unicode.Assumptions))
      shippedTinyOps u
      a.2 span.ptr span.len outDesc =
        ((witnessMaterializePost u m span).1, m') := by
    unfold witnessMaterializePost
    dsimp only
    have hh : (materializeInnerSourcePost sampleSingletons m1Alloc dictEnv
        (sourceFullInvOps sampleSingletons m1Alloc dictEnv m1Alloc_admissible
          (by decide : dictEnv.layout.sequence.Assumptions)
          (by decide : dictEnv.layout.unicode.Assumptions))
        shippedTinyOps u
        a.2 span.ptr span.len outDesc).2 = m' := by
      simpa only [witnessMaterializePost] using hpost
    rw [← hh]
  have hHInit : Invocation.MultiSafe sampleSingletons
      (materializeInnerInitialInvocation sampleSingletons) :=
    Invocation.Safe.toMultiSafe
      (by decide : Invocation.Safe sampleSingletons
        (materializeInnerInitialInvocation sampleSingletons))
  have hframe := materializeInnerSourcePost_frame
    (S := sampleSingletons) (A := m1Alloc) (E := dictEnv)
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
    hHInit shippedTinyOps shippedTinyOps_cellFrame
    u a.2 span.ptr span.len outDesc
    ((witnessMaterializePost u m span).1) m' hpostEq hawf hdoc0
  refine ⟨hframe.1, ?_⟩
  intro id c hc
  have hcA : a.2.cells id = some c := halloc.2 _ _ hc
  have hid : id ≠ outDesc.alloc := by
    intro heq
    rw [heq] at hc
    rw [haorig] at hc
    cases hc
  exact hframe.2 id c hcA hid

theorem witnessMaterializeRun_parserAdmissible (u : Utf8CheckOp) :
    ParserAdmissible (witnessMaterializeRun u) :=
  parserAdmissible_of_materializeTransition
    (witnessMaterializeRun_materializeTransition u)

#print axioms tinyAllocHandle_cells_preserved
#print axioms tinyMaterializeFullOps_cellFrame
#print axioms materializeInnerSourcePost_fst
#print axioms materializeInnerSourcePost_frame
#print axioms mem_alloc_original_cells_none
#print axioms materializeInnerParserExit_nonRefused_error
#print axioms materializeInnerSource_nonRefused_error
#print axioms shippedTinyOps_cellFrame
#print axioms witnessMaterializeRun_materializeTransition
#print axioms witnessMaterializeRun_parserAdmissible

end Zjson.ParserProof.FusedRefinement
