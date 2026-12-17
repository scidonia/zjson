import Zjson.ParserProof.FusedRefinement.Refinement
import Zjson.ParserProof.FusedRefinement.MemorySafety
import Zjson.ParserProof.FusedRefinement.Assumptions
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import LeanLLVM.JSON.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON hiding Span
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

theorem entry_call_not_complete
    (p : Program) (o : ExternOracle) (m : Mem) :
    ∃ (args : List Val), ∀ (fuel : Nat),
      call p o fuel p.entry args (Z0InitialState m) = .exhausted ∨
        ∃ f : SemFault,
          call p o fuel p.entry args (Z0InitialState m) = .fault f := by
  cases hf : p.func? p.entry with
  | none =>
      refine ⟨[], ?_⟩
      intro fuel
      cases fuel with
      | zero =>
          left
          unfold call runTask
          rfl
      | succ fuel =>
          right
          refine ⟨.missingFunction p.entry, ?_⟩
          unfold call
          rw [runTask.eq_def]
          simp [hf, TaskRes.asRun]
  | some f =>
      refine ⟨List.replicate (f.params.length + 1) (Val.scalar SVal.unit), ?_⟩
      intro fuel
      cases fuel with
      | zero =>
          left
          unfold call runTask
          rfl
      | succ fuel =>
          right
          refine ⟨.arityMismatch, ?_⟩
          unfold call
          rw [runTask.eq_def]
          simp [hf, TaskRes.asRun]

theorem w_fuelAdequate_wall
    (p : Program) (o : ExternOracle) (model : FusedSourceModel)
    (h : ∃ (d : DocPtr) (m : Mem) (bs : Bytes),
      ∀ args : List Val, model.admits d m bs args) :
    ¬ FuelAdequate p o model := by
  intro hfa
  obtain ⟨d, m, bs, hadm⟩ := h
  obtain ⟨args, hargs⟩ := entry_call_not_complete p o m
  obtain ⟨fuel, r, obs, hdone⟩ := hfa d m bs args (hadm args)
  obtain ⟨hcall, hcomp, _hobs⟩ := Z0RunFrom_done hdone
  rcases hargs fuel with hex | ⟨f, hfeq⟩
  · have hr : r = .exhausted := hcall.symm.trans hex
    rw [hr] at hcomp
    exact hcomp
  · have hr : r = .fault f := hcall.symm.trans hfeq
    rw [hr] at hcomp
    exact hcomp

theorem w_refinesSource_wall
    (p : Program) (o : ExternOracle) (model : FusedSourceModel)
    (h : ∃ (d : DocPtr) (m : Mem) (bs : Bytes),
      ∀ args : List Val, model.admits d m bs args) :
    ¬ RefinesSource p o model := by
  intro href
  exact w_fuelAdequate_wall p o model h href.2

theorem runTask_expr_orelse_some
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (s : Span) (ty : Ty) (e d : Expr) (x : Val) (st' : State)
    (ha : runTask p o fuel (.expr st e) =
      .ev (.ok (.opt ty (some x)) st')) :
    runTask p o (fuel + 1) (.expr st (.orelseE s ty e d)) =
      .ev (.ok x st') := by
  rw [runTask.eq_def]
  simp [evalThen, TaskRes.asEval, ha]

theorem runTask_expr_call
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (s : Span) (fid : Nat) (ty : Ty) (args : List Expr)
    (vs : List Val) (st' : State) (v : Val) (st'' : State)
    (hargs : runTask p o fuel (.args st args) = .evArgs (.ok vs st'))
    (hcall : runTask p o fuel (.call fid vs st') = .run (.ok v st'')) :
    runTask p o (fuel + 1) (.expr st (.call s fid ty args)) =
      .ev (.ok v st'') := by
  rw [runTask.eq_def]
  simp [argsThen, TaskRes.asArgs, TaskRes.asRun, hargs, hcall]

def completionAddOneFunc : Func :=
  { span := ⟨0, 20⟩
    id := 1
    params := [⟨⟨0, 6⟩, 0, Ty.u32⟩]
    ret := Ty.u32
    body :=
      .ret ⟨8, 18⟩
        (.binop ⟨10, 17⟩ Ty.u32 .add
          (.local ⟨10, 11⟩ 0 Ty.u32)
          (.intLit ⟨14, 15⟩ Ty.u32 1)) }

def completionEntryFunc : Func :=
  { span := ⟨0, 40⟩
    id := 0
    params := [⟨⟨0, 10⟩, 0, .optional Ty.u32⟩]
    ret := Ty.u32
    body :=
      .ret ⟨20, 38⟩
        (.call ⟨28, 37⟩ 1 Ty.u32
          [.orelseE ⟨29, 36⟩ Ty.u32
            (.local ⟨29, 30⟩ 0 (.optional Ty.u32))
            (.intLit ⟨35, 36⟩ Ty.u32 0)]) }

def completionProgram : Program :=
  { funcs := [completionEntryFunc, completionAddOneFunc]
    externs := []
    asserts := []
    entry := 0
    layout := []
    globals := [] }

def completionV1 : Val := .scalar (.int false 32 1)
def completionV7 : Val := .scalar (.int false 32 7)
def completionV8 : Val := .scalar (.int false 32 8)
def completionVSome7 : Val := .opt Ty.u32 (some completionV7)

private theorem ofIntAt_u32_one :
    Val.ofIntAt? Ty.u32 1 = some completionV1 := by
  have hlt : (1 : Nat) < 2 ^ 32 := by decide
  simp [Val.ofIntAt?, SVal.ofIntAt?, completionV1, hlt]

private theorem evalBin_add_completion :
    evalBin .add completionV7 completionV1 = .ok completionV8 := by
  have hlt : (7 : Nat) + 1 < 2 ^ 32 := by decide
  have hv : Val.ofIntAt? (.int false 32) (7 + 1) = some completionV8 := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, completionV8, hlt]
  simp [evalBin, Val.ty?, Val.asNat?, completionV7, completionV1, hlt, hv]

def completionBytes : List UInt8 := [0x37]
def completionBS : Bytes := ByteString.literal completionBytes
def completionDoc : DocPtr := docOfBytes completionBytes
def completionMem : Mem := memOfBytes completionBytes

def CompletionAccept (r : RunRes) : Prop :=
  match r with
  | .ok v _ => v = completionV8
  | _ => False

def completionObservation : SourceObservation :=
  { verdict := .accepted .null
    finalMem := completionMem
    events := []
    initialError := false
    finalError := false }

def completionModel : FusedSourceModel :=
  { admits := fun d m bs _args =>
      d = completionDoc ∧ m = completionMem ∧ bs = completionBS
    observes := fun _ _ _ r obs =>
      CompletionAccept r ∧ obs = completionObservation
    valueOf := fun _ => none
    refusalOf := fun _ => none
    depthOf := fun _ => none
    internalOf := fun _ => none
    boundary := emptyBoundaryAssumptions }

theorem completionProgram_run :
    call completionProgram ExternOracle.never 16 completionProgram.entry
        [completionVSome7] (Z0InitialState completionMem) =
      .ok completionV8 (Z0InitialState completionMem) := by
  let p : Program := completionProgram
  let o : ExternOracle := ExternOracle.never
  let st0 : State := Z0InitialState completionMem
  let entryEnv : Env :=
    Env.ofParams completionEntryFunc.params [completionVSome7]
  let stEntry : State := { st0 with env := entryEnv, defers := [] }
  let addEnv : Env := Env.ofParams completionAddOneFunc.params [completionV7]
  let stAdd : State := { stEntry with env := addEnv, defers := [] }
  let stInner : State :=
    { stAdd with env := stEntry.env, defers := stEntry.defers }
  let stEntryReturn : State :=
    { stInner with defers := stEntry.defers }
  have hlookupEntry : Env.lookup stEntry.env 0 =
      some ⟨0, completionVSome7, .const⟩ := by
    simp [stEntry, entryEnv, completionEntryFunc, Env.ofParams, Env.lookup]
  have hlookupAdd : Env.lookup stAdd.env 0 =
      some ⟨0, completionV7, .const⟩ := by
    simp [stAdd, addEnv, completionAddOneFunc, Env.ofParams, Env.lookup]
  let addLocal : Expr := .local ⟨10, 11⟩ 0 Ty.u32
  let addOneLit : Expr := .intLit ⟨14, 15⟩ Ty.u32 1
  let addBinop : Expr :=
    .binop ⟨10, 17⟩ Ty.u32 .add addLocal addOneLit
  have hLocalAdd8 : runTask p o 8 (.expr stAdd addLocal) =
      .ev (.ok completionV7 stAdd) :=
    runTask_expr_local p o 7 stAdd ⟨10, 11⟩ 0 Ty.u32
      ⟨0, completionV7, .const⟩ hlookupAdd
  have hVal1 : Val.ofIntAt? Ty.u32 1 = some completionV1 :=
    ofIntAt_u32_one
  have hIntAdd8 : runTask p o 8 (.expr stAdd addOneLit) =
      .ev (.ok completionV1 stAdd) :=
    runTask_expr_intLit p o 7 stAdd ⟨14, 15⟩ Ty.u32 1 completionV1 hVal1
  have hBinopAdd9 : runTask p o 9 (.expr stAdd addBinop) =
      .ev (.ok completionV8 stAdd) :=
    runTask_expr_binop p o 8 stAdd ⟨10, 17⟩ Ty.u32 .add
      addLocal addOneLit completionV7 completionV1 completionV8
      hLocalAdd8 hIntAdd8 evalBin_add_completion
  have hRetAdd10 : runTask p o 10
      (.stmt stAdd completionAddOneFunc.body) =
      .ex (.returned completionV8 stAdd) := by
    have hbody : completionAddOneFunc.body =
        .ret ⟨8, 18⟩ addBinop := rfl
    rw [hbody]
    exact runTask_stmt_ret p o 9 stAdd ⟨8, 18⟩ addBinop
      completionV8 stAdd hBinopAdd9
  have hBlockAdd11 : runTask p o 11
      (.stmt stAdd
        (Stmt.block completionAddOneFunc.span completionAddOneFunc.body)) =
      .ex (.returned completionV8 stAdd) := by
    have hdef : stAdd.defers = [] := rfl
    have hbody10 : runTask p o 10
        (.stmt { stAdd with defers := [] } completionAddOneFunc.body) =
        .ex (.returned completionV8 stAdd) := by
      simpa [stAdd] using hRetAdd10
    have hres := runTask_stmt_block_returned p o 9 stAdd
      completionAddOneFunc.span completionAddOneFunc.body
      completionV8 stAdd hbody10 hdef
    simpa [stAdd] using hres
  have hCallAdd12 : runTask p o 12 (.call 1 [completionV7] stEntry) =
      .run (.ok completionV8 stInner) := by
    have hfunc1 : p.func? 1 = some completionAddOneFunc := by
      simp [p, completionProgram, completionEntryFunc, completionAddOneFunc,
        Program.func?]
    have hlen1 : [completionV7].length =
        completionAddOneFunc.params.length := by
      simp [completionAddOneFunc]
    have hty1 : completionV8.hasTy completionAddOneFunc.ret = true := by
      simp [completionV8, Val.hasTy, Val.ty?, completionAddOneFunc,
        Ty.u32, ty_beq_self]
    have hbody11 : runTask p o 11
        (.stmt { stEntry with
            env := Env.ofParams completionAddOneFunc.params [completionV7],
            defers := [] }
          (Stmt.block completionAddOneFunc.span completionAddOneFunc.body)) =
        .ex (.returned completionV8 stAdd) := by
      simpa [stAdd, addEnv] using hBlockAdd11
    exact runTask_call_returned p o 11 1 [completionV7] stEntry
      completionAddOneFunc completionV8 stAdd hfunc1 hlen1 hbody11 hty1
  have hLocalEntry10 : runTask p o 10
      (.expr stEntry (.local ⟨29, 30⟩ 0 (.optional Ty.u32))) =
      .ev (.ok (.opt Ty.u32 (some completionV7)) stEntry) := by
    have h := runTask_expr_local p o 9 stEntry ⟨29, 30⟩ 0
      (.optional Ty.u32) ⟨0, completionVSome7, .const⟩ hlookupEntry
    simpa [completionVSome7] using h
  let orelseExpr : Expr :=
    .orelseE ⟨29, 36⟩ Ty.u32
      (.local ⟨29, 30⟩ 0 (.optional Ty.u32))
      (.intLit ⟨35, 36⟩ Ty.u32 0)
  have hOrelse11 : runTask p o 11 (.expr stEntry orelseExpr) =
      .ev (.ok completionV7 stEntry) :=
    runTask_expr_orelse_some p o 10 stEntry ⟨29, 36⟩ Ty.u32
      (.local ⟨29, 30⟩ 0 (.optional Ty.u32))
      (.intLit ⟨35, 36⟩ Ty.u32 0)
      completionV7 stEntry hLocalEntry10
  have hArgsNil11 : runTask p o 11 (.args stEntry []) =
      .evArgs (.ok [] stEntry) :=
    runTask_args_nil p o 10 stEntry
  have hArgsCons12 : runTask p o 12 (.args stEntry [orelseExpr]) =
      .evArgs (.ok [completionV7] stEntry) :=
    runTask_args_cons p o 11 stEntry orelseExpr [] completionV7
      stEntry [] stEntry hOrelse11 hArgsNil11
  have hExprCall13 : runTask p o 13
      (.expr stEntry (.call ⟨28, 37⟩ 1 Ty.u32 [orelseExpr])) =
      .ev (.ok completionV8 stInner) :=
    runTask_expr_call p o 12 stEntry ⟨28, 37⟩ 1 Ty.u32 [orelseExpr]
      [completionV7] stEntry completionV8 stInner hArgsCons12 hCallAdd12
  have hRetEntry14 : runTask p o 14
      (.stmt stEntry completionEntryFunc.body) =
      .ex (.returned completionV8 stInner) := by
    have hbody : completionEntryFunc.body =
        .ret ⟨20, 38⟩ (.call ⟨28, 37⟩ 1 Ty.u32 [orelseExpr]) := rfl
    rw [hbody]
    exact runTask_stmt_ret p o 13 stEntry ⟨20, 38⟩
      (.call ⟨28, 37⟩ 1 Ty.u32 [orelseExpr])
      completionV8 stInner hExprCall13
  have hBlockEntry15 : runTask p o 15
      (.stmt stEntry
        (Stmt.block completionEntryFunc.span completionEntryFunc.body)) =
      .ex (.returned completionV8 stEntryReturn) := by
    have hdef : stEntry.defers = [] := rfl
    have hbody14 : runTask p o 14
        (.stmt { stEntry with defers := [] } completionEntryFunc.body) =
        .ex (.returned completionV8 stInner) := by
      simpa [stEntry] using hRetEntry14
    exact runTask_stmt_block_returned p o 13 stEntry
      completionEntryFunc.span completionEntryFunc.body
      completionV8 stInner hbody14 hdef
  have hCallEntry16 : runTask p o 16
      (.call 0 [completionVSome7] st0) =
      .run (.ok completionV8 st0) := by
    have hfunc0 : p.func? 0 = some completionEntryFunc := by
      simp [p, completionProgram, completionEntryFunc, Program.func?]
    have hlen0 : [completionVSome7].length =
        completionEntryFunc.params.length := by
      simp [completionEntryFunc]
    have hty0 : completionV8.hasTy completionEntryFunc.ret = true := by
      simp [completionV8, Val.hasTy, Val.ty?, completionEntryFunc,
        Ty.u32, ty_beq_self]
    have hbody15 : runTask p o 15
        (.stmt { st0 with
            env := Env.ofParams completionEntryFunc.params [completionVSome7],
            defers := [] }
          (Stmt.block completionEntryFunc.span completionEntryFunc.body)) =
        .ex (.returned completionV8 stEntryReturn) := by
      simpa [stEntry, entryEnv] using hBlockEntry15
    have hres := runTask_call_returned p o 15 0 [completionVSome7] st0
      completionEntryFunc completionV8 stEntryReturn
      hfunc0 hlen0 hbody15 hty0
    have hfinal :
        ({ stEntryReturn with env := st0.env, defers := st0.defers } : State) =
          st0 := by
      rfl
    rw [hfinal] at hres
    exact hres
  have hCall16' : runTask completionProgram ExternOracle.never 16
      (.call completionProgram.entry [completionVSome7]
        (Z0InitialState completionMem)) =
      .run (.ok completionV8 (Z0InitialState completionMem)) := by
    have hentry : completionProgram.entry = 0 := rfl
    simp only [hentry]
    simpa [p, o, st0] using hCallEntry16
  unfold call
  rw [hCall16']
  rfl

theorem completionModel_not_refinesSource :
    ¬ RefinesSource completionProgram ExternOracle.never completionModel :=
  w_refinesSource_wall completionProgram ExternOracle.never completionModel
    ⟨completionDoc, completionMem, completionBS,
      fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem completion_entry_eq :
    ModelFused.entry completionBS = .ok (.number completionBS) := by
  decide +kernel

theorem completion_memory_safety :
    MemorySafety emptyBoundaryAssumptions completionDoc completionMem completionMem
      completionBS [] .accepted false false := by
  refine
    { input_buffer := docOfBytes_input completionBytes (by decide)
      input_agrees := docOfBytes_agrees completionBytes
      input_preserved := ?_
      input_live := docOfBytes_live completionBytes
      mem_wf := ⟨memOfBytes_wf completionBytes, memOfBytes_wf completionBytes⟩
      trace_wf := TraceWellFormed.nil completionMem
      no_double_free := ?_
      no_zig_leaks := memOfBytes_noZigLeaks completionBytes
      scratch_key_cache_discharged := ?_
      cpython_errors := ?_ }
  · intro i hi
    rfl
  · intro p
    simp
  · refine ⟨?_, ?_, ?_⟩
    · intro id h
      rcases h with ⟨e, he, _⟩
      simp at he
    · intro id h
      rcases h with ⟨e, he, _⟩
      simp at he
    · intro i j eA eF id hi hj _ _
      simp at hi
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro hk
      cases hk
    · intro _
      rfl
    · intro i p h
      simp at h

def completionValueOf : Val → Option Value
  | .scalar (.int false 32 8) => some (.number completionBS)
  | _ => none

def completionRefiningVerdict : SourceVerdict :=
  .accepted (.number completionBS)

def completionRefiningObservation : SourceObservation :=
  { verdict := completionRefiningVerdict
    finalMem := completionMem
    events := []
    initialError := false
    finalError := false }

def completionRefiningModel : FusedSourceModel :=
  { admits := fun d m bs args =>
      d = completionDoc ∧ m = completionMem ∧ bs = completionBS ∧
        args = [completionVSome7]
    observes := fun d m bs r obs =>
      d = completionDoc ∧ m = completionMem ∧ bs = completionBS ∧
        r = .ok completionV8 (Z0InitialState completionMem) ∧
        obs = completionRefiningObservation
    valueOf := completionValueOf
    refusalOf := fun _ => none
    depthOf := fun _ => none
    internalOf := fun _ => none
    boundary := emptyBoundaryAssumptions }

theorem w_completionRefining_run :
    completionRefiningModel.admits completionDoc completionMem completionBS
        [completionVSome7] ∧
      Z0RunFrom completionProgram ExternOracle.never completionMem 16
          [completionVSome7] completionRefiningModel completionDoc completionBS
          (obs := completionRefiningObservation) =
        .done (.ok completionV8 (Z0InitialState completionMem))
          completionRefiningObservation := by
  constructor
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · unfold Z0RunFrom
    dsimp only
    rw [completionProgram_run]
    have hobs : completionRefiningModel.observes completionDoc completionMem
        completionBS (.ok completionV8 (Z0InitialState completionMem))
        completionRefiningObservation := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp [RunCompletes, hobs]

theorem w_fuelAdequate_completion :
    FuelAdequate completionProgram ExternOracle.never completionRefiningModel := by
  intro d m bs args hadm
  obtain ⟨hd, hm, hbs, hargs⟩ := hadm
  subst hd
  subst hm
  subst hbs
  subst hargs
  refine ⟨16, .ok completionV8 (Z0InitialState completionMem),
    completionRefiningObservation, ?_⟩
  unfold Z0RunFrom
  dsimp only
  rw [completionProgram_run]
  have hobs : completionRefiningModel.observes completionDoc completionMem
      completionBS (.ok completionV8 (Z0InitialState completionMem))
      completionRefiningObservation := by
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp [RunCompletes, hobs]

theorem w_refinesSource_completion :
    RefinesSource completionProgram ExternOracle.never completionRefiningModel := by
  refine ⟨?_, w_fuelAdequate_completion⟩
  intro d m bs fuel args r obs hadm hdone
  obtain ⟨hd, hm, hbs, hargs⟩ := hadm
  subst hd
  subst hm
  subst hbs
  subst hargs
  obtain ⟨_hcall, hcomp, hobs⟩ := Z0RunFrom_done hdone
  have hobs0 : completionRefiningModel.observes completionDoc completionMem
      completionBS r obs := hobs
  rcases hobs with ⟨_, _, _, hr, ho⟩
  subst hr
  subst ho
  refine ⟨hobs0, hcomp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FusedSourceModel.verdictMatches, completionRefiningModel,
      completionRefiningObservation, completionRefiningVerdict,
      completionValueOf, completionV8]
  · simp [DocumentAgreement, completionRefiningObservation,
      completionRefiningVerdict, SourceVerdict.toDocument?,
      completion_entry_eq]
  · simp [HeapImage, Z0InitialState, completionRefiningObservation]
  · rfl
  · simpa [completionRefiningModel, completionRefiningObservation,
      completionRefiningVerdict, SourceVerdict.kind]
      using completion_memory_safety

theorem w_concrete_completion :
    completionModel.admits completionDoc completionMem completionBS
        [completionVSome7] ∧
      Z0RunFrom completionProgram ExternOracle.never completionMem 16
          [completionVSome7] completionModel completionDoc completionBS
          (obs := completionObservation) =
        .done (.ok completionV8 (Z0InitialState completionMem))
          completionObservation ∧
      RunCompletes (.ok completionV8 (Z0InitialState completionMem)) := by
  refine ⟨?_, ?_, trivial⟩
  · exact ⟨rfl, rfl, rfl⟩
  · unfold Z0RunFrom
    dsimp only
    rw [completionProgram_run]
    have hobs : completionModel.observes completionDoc completionMem completionBS
        (.ok completionV8 (Z0InitialState completionMem))
        completionObservation := by
      simp [completionModel, CompletionAccept]
    have hcond :
        RunCompletes (.ok completionV8 (Z0InitialState completionMem)) ∧
          completionModel.observes completionDoc completionMem completionBS
            (.ok completionV8 (Z0InitialState completionMem))
            completionObservation :=
      ⟨trivial, hobs⟩
    simp [hcond]

end Zjson.ParserProof.FusedRefinement
