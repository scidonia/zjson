/-
Generic last-in-first-out defer unwinding together with a bridge to the
existing Z0 `.defers` task.

A defer stack is an ordered list of entries from front to back; the front
entry is the most recently registered action and runs first. Each action is a
partial state transformer carrying a semantic fault on failure. The selected
view drops error-only entries on normal exits and keeps everything on error
exits. The Z0 bridge defines only an action and entry-list view over the
existing `runTask` defer equations, never a second operational semantics.
-/
import Zjson.Theory.ZigSubset.Core.Constructs

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset

/-! ## Generic unwind model -/

inductive DeferKind where
  | normal
  | err
deriving Repr, DecidableEq

structure UnwindAction (σ : Type) (ε : Type) where
  run : σ → Except ε σ

structure UnwindEntry (σ : Type) (ε : Type) where
  kind : DeferKind
  action : UnwindAction σ ε

abbrev UnwindStack (σ : Type) (ε : Type) := List (UnwindEntry σ ε)

namespace UnwindAction

def id (σ : Type) (ε : Type) : UnwindAction σ ε := ⟨fun s => .ok s⟩

def comp {σ : Type} {ε : Type} (a b : UnwindAction σ ε) : UnwindAction σ ε :=
  ⟨fun s => match a.run s with
    | .ok s' => b.run s'
    | .error e => .error e⟩

theorem run_id {σ : Type} {ε : Type} (s : σ) :
    (UnwindAction.id σ ε).run s = .ok s := rfl

theorem run_comp {σ : Type} {ε : Type} (a b : UnwindAction σ ε) (s : σ) :
    (a.comp b).run s =
      (match a.run s with
       | .ok s' => b.run s'
       | .error e => .error e) := rfl

theorem comp_assoc {σ : Type} {ε : Type} (a b c : UnwindAction σ ε) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  cases a with
  | mk ar =>
      cases b with
      | mk br =>
          cases c with
          | mk cr =>
              simp only [UnwindAction.comp]
              congr 1
              funext s
              cases har : ar s with
              | error e => simp
              | ok s' =>
                  cases hbr : br s' with
                  | error e => simp
                  | ok s'' => simp

end UnwindAction

namespace UnwindStack

def selected {σ : Type} {ε : Type} (onError : Bool)
    (st : UnwindStack σ ε) : UnwindStack σ ε :=
  st.filter (fun e => decide (e.kind = .err → onError))

def runUnwind {σ : Type} {ε : Type} :
    UnwindStack σ ε → σ → Except ε σ
  | [], s => .ok s
  | e :: rest, s =>
      match e.action.run s with
      | .ok s' => runUnwind rest s'
      | .error err => .error err

theorem runUnwind_nil {σ : Type} {ε : Type} (s : σ) :
    runUnwind ([] : UnwindStack σ ε) s = .ok s := rfl

theorem runUnwind_cons_ok {σ : Type} {ε : Type}
    (e : UnwindEntry σ ε) (rest : UnwindStack σ ε) (s s' : σ)
    (h : e.action.run s = .ok s') :
    runUnwind (e :: rest) s = runUnwind rest s' := by
  simp [runUnwind, h]

theorem runUnwind_cons_error {σ : Type} {ε : Type}
    (e : UnwindEntry σ ε) (rest : UnwindStack σ ε) (s : σ) (err : ε)
    (h : e.action.run s = .error err) :
    runUnwind (e :: rest) s = .error err := by
  simp [runUnwind, h]

theorem selected_false {σ : Type} {ε : Type} (st : UnwindStack σ ε) :
    selected (σ := σ) (ε := ε) false st =
      st.filter (fun e => decide (e.kind = .normal)) := by
  unfold selected
  apply List.filter_congr
  intro e _
  cases e.kind <;> rfl

theorem selected_true {σ : Type} {ε : Type} (st : UnwindStack σ ε) :
    selected (σ := σ) (ε := ε) true st = st := by
  unfold selected
  induction st with
  | nil => rfl
  | cons e es ih =>
      simp

theorem selected_false_cons_err {σ : Type} {ε : Type}
    (e : UnwindEntry σ ε) (st : UnwindStack σ ε) (hk : e.kind = .err) :
    selected (σ := σ) (ε := ε) false (e :: st) = selected (σ := σ) (ε := ε) false st := by
  unfold selected
  simp [hk]

theorem selected_false_cons_normal {σ : Type} {ε : Type}
    (e : UnwindEntry σ ε) (st : UnwindStack σ ε) (hk : e.kind = .normal) :
    selected (σ := σ) (ε := ε) false (e :: st) = e :: selected (σ := σ) (ε := ε) false st := by
  unfold selected
  simp [hk]

theorem runUnwind_selected_false_skip_err {σ : Type} {ε : Type}
    (e : UnwindEntry σ ε) (st : UnwindStack σ ε) (s : σ) (hk : e.kind = .err) :
    runUnwind (selected (σ := σ) (ε := ε) false (e :: st)) s =
      runUnwind (selected (σ := σ) (ε := ε) false st) s := by
  rw [selected_false_cons_err e st hk]

theorem selected_true_cons {σ : Type} {ε : Type}
    (e : UnwindEntry σ ε) (st : UnwindStack σ ε) :
    selected (σ := σ) (ε := ε) true (e :: st) = e :: selected (σ := σ) (ε := ε) true st := by
  unfold selected
  simp

theorem runUnwind_append {σ : Type} {ε : Type}
    (a b : UnwindStack σ ε) (s : σ) :
    runUnwind (a ++ b) s =
      (match runUnwind a s with
       | .ok s' => runUnwind b s'
       | .error e => .error e) := by
  induction a generalizing s with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.cons_append, runUnwind]
      cases h : e.action.run s with
      | ok s' => simp [ih s']
      | error err => simp

theorem runUnwind_error_prefix {σ : Type} {ε : Type}
    (a b : UnwindStack σ ε) (s : σ) (err : ε)
    (h : runUnwind a s = .error err) :
    runUnwind (a ++ b) s = .error err := by
  rw [runUnwind_append, h]

theorem runUnwind_preserves {σ : Type} {ε : Type}
    (P : σ → Prop) (st : UnwindStack σ ε) (s t : σ)
    (h : runUnwind st s = .ok t) (hp : P s)
    (hpres : ∀ e ∈ st, ∀ x y,
      e.action.run x = .ok y → P x → P y) : P t := by
  induction st generalizing s with
  | nil =>
      simp [runUnwind] at h
      subst h
      exact hp
  | cons e rest ih =>
      simp only [runUnwind] at h
      cases hr : e.action.run s with
      | error err => simp [hr] at h
      | ok s' =>
          simp [hr] at h
          have hmem : e ∈ e :: rest := by simp
          have hP' : P s' := hpres e hmem s s' hr hp
          apply ih s' h hP'
          intro e' he' x y hrun hx
          exact hpres e' (by simp [he']) x y hrun hx

end UnwindStack

/-! ## Z0 `.defers` bridge -/

def z0DeferAction (p : Program) (o : ExternOracle) (fuel : Nat)
    (d : Defer) (onError : Bool) : UnwindAction State SemFault where
  run := fun st =>
    match (runTask p o fuel (.stmt { st with defers := [] } d.body)).asExit with
    | .normal st' =>
        match (runTask p o fuel
            (.defers { st' with defers := [] } onError st'.defers)).asDefs with
        | .ok st'' => .ok st''
        | .error f => .error f
    | .faulted f => .error f
    | _ => .error .unsupported

def z0DeferEntries (p : Program) (o : ExternOracle) (fuel : Nat)
    (onError : Bool) (ds : List Defer) : UnwindStack State SemFault :=
  match ds with
  | [] => []
  | d :: rest =>
      { kind := if d.isErr then DeferKind.err else DeferKind.normal
        action := z0DeferAction p o fuel d onError } ::
      z0DeferEntries p o (fuel - 1) onError rest

theorem z0DeferEntries_nil (p : Program) (o : ExternOracle) (fuel : Nat)
    (onError : Bool) :
    z0DeferEntries p o fuel onError [] = [] := rfl

theorem z0DeferEntries_cons (p : Program) (o : ExternOracle) (fuel : Nat)
    (onError : Bool) (d : Defer) (rest : List Defer) :
    z0DeferEntries p o fuel onError (d :: rest) =
      { kind := if d.isErr then DeferKind.err else DeferKind.normal
        action := z0DeferAction p o fuel d onError } ::
      z0DeferEntries p o (fuel - 1) onError rest := rfl

theorem selected_z0DeferEntries_false_kinds (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (ds : List Defer) :
    UnwindStack.selected false (z0DeferEntries p o fuel false ds) =
      (z0DeferEntries p o fuel false ds).filter
        (fun e => decide (e.kind = .normal)) :=
  UnwindStack.selected_false _

theorem z0DeferAction_run_normal
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (d : Defer) (onError : Bool) (st' st'' : State)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex (.normal st'))
    (hinner : runTask p o fuel
      (.defers { st' with defers := [] } onError st'.defers) =
        .defs (.ok st'')) :
    (z0DeferAction p o fuel d onError).run st = .ok st'' := by
  simp [z0DeferAction, TaskRes.asExit, TaskRes.asDefs, hbody, hinner]

theorem z0DeferAction_run_faulted
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (d : Defer) (onError : Bool) (f : SemFault)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex (.faulted f)) :
    (z0DeferAction p o fuel d onError).run st = .error f := by
  simp [z0DeferAction, TaskRes.asExit, hbody]

theorem z0DeferAction_run_inner_error
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (d : Defer) (onError : Bool) (st' : State) (f : SemFault)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex (.normal st'))
    (hinner : runTask p o fuel
      (.defers { st' with defers := [] } onError st'.defers) =
        .defs (.error f)) :
    (z0DeferAction p o fuel d onError).run st = .error f := by
  simp [z0DeferAction, TaskRes.asExit, TaskRes.asDefs, hbody, hinner]

theorem z0DeferAction_run_unsupported
    (p : Program) (o : ExternOracle) (fuel : Nat) (st : State)
    (d : Defer) (onError : Bool) (e : Exit)
    (hne : ∀ st' : State, e ≠ .normal st')
    (hnf : ∀ f : SemFault, e ≠ .faulted f)
    (hbody : runTask p o fuel
      (.stmt { st with defers := [] } d.body) = .ex e) :
    (z0DeferAction p o fuel d onError).run st = .error .unsupported := by
  cases e <;> simp_all [z0DeferAction, TaskRes.asExit]

theorem runUnwind_z0DeferEntries
    (p : Program) (o : ExternOracle) (fuel : Nat) (onError : Bool)
    (st : State) (ds : List Defer) (hfuel : ds.length ≤ fuel) :
    UnwindStack.runUnwind
        (UnwindStack.selected onError
          (z0DeferEntries p o fuel onError ds)) st =
      (runTask p o (fuel + 1) (.defers st onError ds)).asDefs := by
  induction ds generalizing fuel st with
  | nil =>
      simp [z0DeferEntries, UnwindStack.selected, UnwindStack.runUnwind,
        runTask_defers_nil, TaskRes.asDefs]
  | cons d rest ih =>
      rw [z0DeferEntries_cons]
      have hflen : rest.length ≤ fuel - 1 := by simp at hfuel; omega
      have hfuelpos : 0 < fuel := by simp at hfuel; omega
      have hfuel1 : (fuel - 1) + 1 = fuel := Nat.sub_add_cancel hfuelpos
      by_cases hskip : (d.isErr && !onError) = true
      · have hdi : d.isErr = true := by
          cases hdi : d.isErr <;> cases ho : onError <;> simp_all
        have hno : onError = false := by
          cases ho : onError <;> simp_all
        have hsel : UnwindStack.selected onError
            ({ kind := if d.isErr then DeferKind.err else DeferKind.normal,
               action := z0DeferAction p o fuel d onError } ::
              z0DeferEntries p o (fuel - 1) onError rest) =
            UnwindStack.selected onError
              (z0DeferEntries p o (fuel - 1) onError rest) := by
          subst hno
          have hk : (if d.isErr then DeferKind.err else DeferKind.normal) =
              DeferKind.err := by simp [hdi]
          rw [hk]
          exact UnwindStack.selected_false_cons_err _ _ rfl
        subst hno
        rw [hsel, ih (fuel - 1) st hflen, hfuel1]
        rw [runTask_defers_skip_error p o fuel st d rest hdi]
      · have hskipf : (d.isErr && !onError) = false := by
          cases hdi : d.isErr <;> cases ho : onError <;> simp_all
        have hsel : UnwindStack.selected onError
            ({ kind := if d.isErr then DeferKind.err else DeferKind.normal,
               action := z0DeferAction p o fuel d onError } ::
              z0DeferEntries p o (fuel - 1) onError rest) =
            { kind := if d.isErr then DeferKind.err else DeferKind.normal,
              action := z0DeferAction p o fuel d onError } ::
              UnwindStack.selected onError
                (z0DeferEntries p o (fuel - 1) onError rest) := by
          cases ho : onError with
          | true =>
              exact UnwindStack.selected_true_cons _ _
          | false =>
              have hdi : d.isErr = false := by
                cases hdi : d.isErr <;> simp_all
              have hk : (if d.isErr then DeferKind.err else DeferKind.normal) =
                  DeferKind.normal := by simp [hdi]
              rw [hk]
              exact UnwindStack.selected_false_cons_normal _ _ rfl
        rw [hsel]
        conv =>
          rhs
          rw [runTask.eq_def]
        simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
        -- Match the body exit shared by the action and the `.defers` rule.
        generalize hbodyExit :
          (runTask p o fuel
            (.stmt { st with defers := [] } d.body)).asExit = ex
        cases ex with
        | normal st' =>
            generalize hinner :
              (runTask p o fuel
                (.defers { st' with defers := [] } onError st'.defers)).asDefs
                = inner
            cases inner with
            | ok st'' =>
                simp only [UnwindStack.runUnwind, z0DeferAction,
                  hbodyExit, hinner]
                -- LHS needs the selected view of the rest stack.
                have hrest := ih (fuel - 1) st'' hflen
                rw [hfuel1] at hrest
                simpa [hbodyExit, hinner] using hrest
            | error f =>
                simp only [UnwindStack.runUnwind, z0DeferAction, hbodyExit]
                rw [hinner]
                simp only [TaskRes.asDefs]
        | returned v st' =>
            simp [z0DeferAction, UnwindStack.runUnwind, hbodyExit,
              TaskRes.asDefs]
        | errored e st' =>
            simp [z0DeferAction, UnwindStack.runUnwind, hbodyExit,
              TaskRes.asDefs]
        | broke st' =>
            simp [z0DeferAction, UnwindStack.runUnwind, hbodyExit,
              TaskRes.asDefs]
        | continued st' =>
            simp [z0DeferAction, UnwindStack.runUnwind, hbodyExit,
              TaskRes.asDefs]
        | faulted f =>
            simp [z0DeferAction, UnwindStack.runUnwind, hbodyExit,
              TaskRes.asDefs]
        | exhausted =>
            simp [z0DeferAction, UnwindStack.runUnwind, hbodyExit,
              TaskRes.asDefs]

theorem runUnwind_z0DeferEntries_normal
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (ds : List Defer) (hfuel : ds.length ≤ fuel) :
    UnwindStack.runUnwind
        (UnwindStack.selected false
          (z0DeferEntries p o fuel false ds)) st =
      (runTask p o (fuel + 1) (.defers st false ds)).asDefs :=
  runUnwind_z0DeferEntries p o fuel false st ds hfuel

theorem runUnwind_z0DeferEntries_errored
    (p : Program) (o : ExternOracle) (fuel : Nat)
    (st : State) (ds : List Defer) (hfuel : ds.length ≤ fuel) :
    UnwindStack.runUnwind
        (UnwindStack.selected true
          (z0DeferEntries p o fuel true ds)) st =
      (runTask p o (fuel + 1) (.defers st true ds)).asDefs :=
  runUnwind_z0DeferEntries p o fuel true st ds hfuel

#print axioms UnwindStack.runUnwind_selected_false_skip_err
#print axioms UnwindStack.selected_false
#print axioms UnwindStack.selected_true
#print axioms UnwindStack.runUnwind_append
#print axioms UnwindStack.runUnwind_preserves
#print axioms UnwindStack.runUnwind_error_prefix
#print axioms UnwindAction.comp_assoc
#print axioms runUnwind_z0DeferEntries
#print axioms z0DeferAction_run_normal
#print axioms z0DeferAction_run_faulted

end Zjson.Theory.ZigSubset
