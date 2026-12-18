/-
Local environment and value laws over the existing `Env` and `Val`
definitions.

These lemmas expose the lookup, assignment, scope-drop, and parameter-binding
behavior of the local environment together with the optional and error-union
observation helpers on runtime values.
-/
import Zjson.Theory.ZigSubset.Values

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset

/-! ## Environment lookup and binding -/

theorem Env.lookup_nil (x : LocalId) : Env.lookup [] x = none := rfl

theorem Env.lookup_cons_self (x : LocalId) (v : Val) (m : Mutability) (bs : Env) :
    Env.lookup (⟨x, v, m⟩ :: bs) x = some ⟨x, v, m⟩ := by
  simp [Env.lookup]

theorem Env.lookup_cons_ne
    {x y : LocalId} (hne : y ≠ x) (v : Val) (m : Mutability) (bs : Env) :
    Env.lookup (⟨x, v, m⟩ :: bs) y = Env.lookup bs y := by
  have hxy : x ≠ y := Ne.symm hne
  simp [Env.lookup, hxy]

theorem Env.lookup_push_self (b : Binding) (l : Env) :
    Env.lookup (Env.push b l) b.id = some b := by
  simp [Env.push, Env.lookup]

theorem Env.lookup_push_ne {b : Binding} {l : Env} {x : LocalId}
    (hne : x ≠ b.id) :
    Env.lookup (Env.push b l) x = Env.lookup l x := by
  have hbid : b.id ≠ x := Ne.symm hne
  simp [Env.push, Env.lookup, hbid]

/-! ## Assignment -/

theorem Env.assign?_nil (x : LocalId) (v : Val) :
    Env.assign? [] x v = .error (.unbound x) := rfl

theorem Env.assign?_cons_self_var
    (x : LocalId) (v v' : Val) (bs : Env) :
    Env.assign? (⟨x, v, .var⟩ :: bs) x v' = .ok (⟨x, v', .var⟩ :: bs) := by
  simp [Env.assign?]

theorem Env.assign?_cons_self_const
    (x : LocalId) (v v' : Val) (bs : Env) :
    Env.assign? (⟨x, v, .const⟩ :: bs) x v' = .error (.constAssign x) := by
  simp [Env.assign?]

theorem Env.assign?_cons_ne
    {x y : LocalId} (hne : x ≠ y) (m : Mutability) (v v' : Val) (bs : Env) :
    Env.assign? (⟨x, v, m⟩ :: bs) y v' =
      (match Env.assign? bs y v' with
       | .ok bs' => .ok (⟨x, v, m⟩ :: bs')
       | .error e => .error e) := by
  cases h : Env.assign? bs y v' with
  | ok bs' => simp [Env.assign?, hne, h]
  | error e => simp [Env.assign?, hne, h]

theorem Env.assign?_lookup_other
    {env env' : Env} {x : LocalId} {v : Val} {y : LocalId}
    (h : Env.assign? env x v = .ok env') (hne : x ≠ y) :
    Env.lookup env' y = Env.lookup env y := by
  induction env generalizing env' with
  | nil => simp [Env.assign?] at h
  | cons b bs ih =>
      unfold Env.assign? at h
      by_cases hbx : b.id = x
      · simp only [hbx, ↓reduceIte] at h
        by_cases hm : b.mut = .var
        · simp only [hm, ↓reduceIte] at h
          simp only [Except.ok.injEq] at h
          subst h
          have hby : b.id ≠ y := by
            intro hby
            exact hne (hbx.symm.trans hby)
          simp [Env.lookup, hby, hne]
        · simp only [hm, ↓reduceIte] at h
          cases h
      · simp only [hbx, ↓reduceIte] at h
        cases hrec : Env.assign? bs x v with
        | error e =>
            rw [hrec] at h
            cases h
        | ok bs' =>
            rw [hrec] at h
            simp only [Except.ok.injEq] at h
            subst h
            by_cases hby : b.id = y
            · simp [Env.lookup, hby]
            · simp [Env.lookup, hby, ih hrec]

theorem Env.assign?_lookup_eq
    {env env' : Env} {x : LocalId} {v : Val}
    (h : Env.assign? env x v = .ok env') :
    ∃ b : Binding, Env.lookup env x = some b ∧ b.id = x ∧
      Env.lookup env' x = some { b with val := v } := by
  induction env generalizing env' with
  | nil => simp [Env.assign?] at h
  | cons b bs ih =>
      unfold Env.assign? at h
      by_cases hbx : b.id = x
      · simp only [hbx, ↓reduceIte] at h
        by_cases hm : b.mut = .var
        · simp only [hm, ↓reduceIte] at h
          simp only [Except.ok.injEq] at h
          subst h
          refine ⟨b, ?_, hbx, ?_⟩
          · simp [Env.lookup, hbx]
          · simp [Env.lookup, hbx, hm]
        · simp only [hm, ↓reduceIte] at h
          cases h
      · simp only [hbx, ↓reduceIte] at h
        cases hrec : Env.assign? bs x v with
        | error e =>
            rw [hrec] at h
            cases h
        | ok bs' =>
            rw [hrec] at h
            simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨b0, hlk, hid, hlk'⟩ := ih hrec
            refine ⟨b0, ?_, hid, ?_⟩
            · simp [Env.lookup, hbx, hlk]
            · simp [Env.lookup, hbx, hlk']

theorem Env.assign?_lookup_self
    {env env' : Env} {x : LocalId} {v : Val}
    (h : Env.assign? env x v = .ok env') :
    ∃ m : Mutability, Env.lookup env' x = some ⟨x, v, m⟩ := by
  obtain ⟨b, hlk, hid, hlk'⟩ := Env.assign?_lookup_eq h
  refine ⟨b.mut, ?_⟩
  rw [hlk']
  subst hid
  rfl

/-! ## Scope drop -/

theorem Env.drop_nil (x : LocalId) : Env.drop [] x = [] := rfl

theorem Env.drop_cons_self (x : LocalId) (v : Val) (m : Mutability) (bs : Env) :
    Env.drop (⟨x, v, m⟩ :: bs) x = bs := by
  simp [Env.drop]

theorem Env.drop_cons_ne
    {x y : LocalId} (hne : x ≠ y) (v : Val) (m : Mutability) (bs : Env) :
    Env.drop (⟨x, v, m⟩ :: bs) y = ⟨x, v, m⟩ :: Env.drop bs y := by
  simp [Env.drop, hne]

theorem Env.drop_lookup_ne
    {x y : LocalId} (env : Env) (hne : x ≠ y) :
    Env.lookup (Env.drop env y) x = Env.lookup env x := by
  induction env with
  | nil => rfl
  | cons b bs ih =>
      by_cases hby : b.id = y
      · have hbx : b.id ≠ x := fun h => hne (h.symm.trans hby)
        have hdrop : Env.drop (b :: bs) y = bs := by simp [Env.drop, hby]
        have hlook : Env.lookup (b :: bs) x = Env.lookup bs x := by
          simp [Env.lookup, hbx]
        rw [hdrop, hlook]
      · have hdrop : Env.drop (b :: bs) y = b :: Env.drop bs y := by
          simp [Env.drop, hby]
        by_cases hbxx : b.id = x
        · rw [hdrop]
          simp [Env.lookup, hbxx]
        · rw [hdrop]
          simp [Env.lookup, hbxx, ih]

theorem Env.drop_push_self (b : Binding) (l : Env) :
    Env.drop (Env.push b l) b.id = l := by
  simp [Env.push, Env.drop]

/-! ## Parameter environments -/

theorem Env.ofParams_nil_params (args : List Val) :
    Env.ofParams [] args = [] := by
  simp [Env.ofParams]

theorem Env.ofParams_nil_args (ps : List Param) :
    Env.ofParams ps [] = [] := by
  simp [Env.ofParams]

theorem Env.ofParams_cons (p : Param) (ps : List Param) (arg : Val) (args : List Val) :
    Env.ofParams (p :: ps) (arg :: args) =
      ⟨p.id, arg, .const⟩ :: Env.ofParams ps args := by
  simp [Env.ofParams]

theorem Env.ofParams_length (ps : List Param) (args : List Val) :
    (Env.ofParams ps args).length = (ps.zip args).length := by
  simp [Env.ofParams]

theorem Env.ofParams_all_const (ps : List Param) (args : List Val) :
    ∀ b ∈ Env.ofParams ps args, b.mut = .const := by
  intro b hb
  induction ps generalizing args with
  | nil => simp [Env.ofParams] at hb
  | cons p ps ih =>
      cases args with
      | nil => simp [Env.ofParams] at hb
      | cons arg args =>
          rw [Env.ofParams_cons] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact ih args hb'

theorem Env.lookup_ofParams_cons (p : Param) (ps : List Param)
    (arg : Val) (args : List Val) :
    Env.lookup (Env.ofParams (p :: ps) (arg :: args)) p.id =
      some ⟨p.id, arg, .const⟩ := by
  rw [Env.ofParams_cons]
  exact Env.lookup_cons_self p.id arg .const _

/-! ## Runtime value observations -/

theorem Val.asOpt?_opt (e : Ty) (o : Option Val) :
    Val.asOpt? (.opt e o) = some o := rfl

theorem Val.asOpt?_opt_some (e : Ty) (v : Val) :
    Val.asOpt? (.opt e (some v)) = some (some v) := rfl

theorem Val.asOpt?_opt_none (e : Ty) :
    Val.asOpt? (.opt e none) = some none := rfl

theorem Val.asOk?_ok (t : Ty) (v : Val) : Val.asOk? (.ok t v) = some v := rfl

theorem Val.asErr?_err (t : Ty) (n : Nat) : Val.asErr? (.err t n) = some n := rfl

theorem Val.ty?_opt (e : Ty) (o : Option Val) :
    Val.ty? (.opt e o) = some (.optional e) := rfl

theorem Val.ty?_ok (t : Ty) (v : Val) : Val.ty? (.ok t v) = some t := rfl

theorem Val.ty?_err (t : Ty) (n : Nat) : Val.ty? (.err t n) = some t := rfl

theorem Val.asOpt?_eq_some_iff (v : Val) (o : Option Val) :
    Val.asOpt? v = some o ↔ ∃ e : Ty, v = .opt e o := by
  cases v <;> simp [Val.asOpt?]

theorem Val.asOk?_eq_some_iff (v : Val) (x : Val) :
    Val.asOk? v = some x ↔ ∃ t : Ty, v = .ok t x := by
  cases v <;> simp [Val.asOk?]

theorem Val.asErr?_eq_some_iff (v : Val) (n : Nat) :
    Val.asErr? v = some n ↔ ∃ t : Ty, v = .err t n := by
  cases v <;> simp [Val.asErr?]

theorem Val.asOpt?_none_of_scalar (s : SVal) :
    Val.asOpt? (.scalar s) = none := rfl

theorem Val.asOk?_none_of_err (t : Ty) (n : Nat) :
    Val.asOk? (.err t n) = none := rfl

theorem Val.asErr?_none_of_ok (t : Ty) (v : Val) :
    Val.asErr? (.ok t v) = none := rfl

#print axioms Env.assign?_cons_self_var
#print axioms Env.assign?_cons_self_const
#print axioms Env.assign?_cons_ne
#print axioms Env.assign?_lookup_eq
#print axioms Env.drop_cons_self
#print axioms Env.lookup_cons_ne
#print axioms Env.drop_lookup_ne
#print axioms Val.asOpt?_opt_some
#print axioms Val.asOpt?_opt_none
#print axioms Val.asOk?_ok
#print axioms Val.asErr?_err
#print axioms Val.ty?_opt

end Zjson.Theory.ZigSubset
