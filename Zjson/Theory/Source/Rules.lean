/-
The composition rule and the five statement rules of the source semantics:
sequence, branch, load, store, and the counted loop.
-/

import Zjson.Theory.Source.Basic

namespace Zjson.Theory.Source

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-! ## Concatenation and continuation resumption -/

theorem steps_trans {a b : Nat} {c c' c'' : Config}
    (h1 : Steps a c c') (h2 : Steps b c' c'') : Steps (a + b) c c'' := by
  induction h1 with
  | zero c => simpa using h2
  | succ h hs ih =>
      have := ih h2
      simpa [Nat.succ_add] using Steps.succ h this

theorem finish_seq (l : Env) (h : Heap) (b : Stmt) (fs : List Frame) :
    finish l h (Frame.seq b :: fs) = ⟨l, h, .run b, fs⟩ := by simp [finish]

theorem finish_decl (l : Env) (h : Heap) (x : LocalId) (fs : List Frame) :
    finish l h (Frame.decl x :: fs) = finish (Env.drop l x) h fs := by simp [finish]

theorem finish_block (l : Env) (h : Heap) (fs : List Frame) :
    finish l h (Frame.block :: fs) = finish l h fs := by simp [finish]

/-! ## Sequence -/

/-- Sequencing: `seq a b` runs `a` with `b` as its continuation. -/
theorem seq_rule {sp : Span} {a b : Stmt} {l : Env} {h : Heap} {F : List Frame}
    {c : Config} {n : Nat}
    (hsteps : Steps n ⟨l, h, .run a, Frame.seq b :: F⟩ c) :
    Steps (n + 1) ⟨l, h, .run (.seq sp a b), F⟩ c := by
  simpa [stepSeq] using Steps.succ (Step.seq l h F sp a b) hsteps

/-! ## Branch -/

theorem ite_true_rule {sp : Span} {cond : Expr} {t e : Stmt} {l : Env} {h : Heap}
    {F : List Frame}
    (hcond : eval l h cond = .ok (.scalar (.bool true))) :
    Steps 1 ⟨l, h, .run (.ite sp cond t e), F⟩ ⟨l, h, .run t, F⟩ := by
  simpa [stepIte, hcond] using Steps.succ (Step.ite l h F sp cond t e) (Steps.zero _)

theorem ite_false_rule {sp : Span} {cond : Expr} {t e : Stmt} {l : Env} {h : Heap}
    {F : List Frame}
    (hcond : eval l h cond = .ok (.scalar (.bool false))) :
    Steps 1 ⟨l, h, .run (.ite sp cond t e), F⟩ ⟨l, h, .run e, F⟩ := by
  simpa [stepIte, hcond] using Steps.succ (Step.ite l h F sp cond t e) (Steps.zero _)

/-! ## Load and store -/

/-- Load: a readable indexed byte evaluates to the model's byte value. -/
theorem load_rule {sp : Span} {sl i : Expr} {l : Env} {h : Heap} {sd : SliceDesc}
    {iv : Zjson.Semantics.Exec.Value} {n : Nat} {b : UInt8}
    (hsl : eval l h sl = .ok (.slice sd)) (hi : eval l h i = .ok iv)
    (hn : iv.toNat? = some n) (hr : Slice.read? sd h n = .ok b) :
    eval l h (.loadByte sp sl i) = .ok (.scalar (.u8 b)) := by
  simp [eval, hsl, hi, hn, hr]

/-- Store: a writable indexed byte updates the heap and completes the statement. -/
theorem store_rule {sp : Span} {sl i v : Expr} {l : Env} {h : Heap} {F : List Frame}
    {sd : SliceDesc} {iv rv : Zjson.Semantics.Exec.Value} {n : Nat} {b : UInt8}
    {h' : Heap}
    (hsl : eval l h sl = .ok (.slice sd)) (hi : eval l h i = .ok iv)
    (hn : iv.toNat? = some n) (hv : eval l h v = .ok rv)
    (hrv : rv.asScalar = some (.u8 b)) (hw : Slice.write? sd h n b = .ok h') :
    Steps 1 ⟨l, h, .run (.store sp sl i v), F⟩ (finish l h' F) := by
  simpa [stepStore, hsl, hi, hn, hv, hrv, hw] using
    Steps.succ (Step.store l h F sp sl i v) (Steps.zero _)

/-! ## The counted loop -/

/-- The loop body induction. From a body start whose condition holds, one body
execution — including the machine's `finish` resumption of the loop frame —
either finishes the loop (`done`) or re-establishes the invariant at a strictly
smaller variant. -/
theorem loop_body_rule {cond : Expr} {body : Stmt} {F : List Frame}
    {inv : Nat → Env → Heap → Prop} {done : Env → Heap → Prop}
    (hcond : ∀ n l h, inv n l h → ∃ b : Bool, eval l h cond = .ok (.scalar (.bool b)))
    (hexit : ∀ n l h, inv n l h → eval l h cond = .ok (.scalar (.bool false)) → done l h)
    (hbody : ∀ n l h, inv n l h → eval l h cond = .ok (.scalar (.bool true)) →
      ∃ m, m < n ∧ ∃ k l₁ h₁,
        Steps k ⟨l, h, .run body, Frame.while cond body :: F⟩
          (finish l₁ h₁ (Frame.while cond body :: F)) ∧ inv m l₁ h₁) :
    ∀ n l h, inv n l h → eval l h cond = .ok (.scalar (.bool true)) →
      ∃ k l' h', Steps k ⟨l, h, .run body, Frame.while cond body :: F⟩
        (finish l' h' F) ∧ done l' h' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l h hinv htrue
    obtain ⟨m, hm, k1, l1, h1, hsteps, hinv1⟩ := hbody n l h hinv htrue
    obtain ⟨b, hb⟩ := hcond m l1 h1 hinv1
    cases b with
    | false =>
        have hres : finish l1 h1 (Frame.while cond body :: F) = finish l1 h1 F := by
          simp [finish, hb]
        exact ⟨k1, l1, h1, by rw [hres] at hsteps; exact hsteps,
          hexit m l1 h1 hinv1 hb⟩
    | true =>
        have hres : finish l1 h1 (Frame.while cond body :: F)
            = ⟨l1, h1, .run body, Frame.while cond body :: F⟩ := by
          simp [finish, hb]
        obtain ⟨k2, l', h', hsteps2, hdone⟩ := ih m hm l1 h1 hinv1 hb
        exact ⟨k1 + k2, l', h',
          by rw [hres] at hsteps; exact steps_trans hsteps hsteps2, hdone⟩

/-- The counted loop rule: invariant plus a strictly decreasing variant. -/
theorem while_rule {sp : Span} {cond : Expr} {body : Stmt} {F : List Frame}
    {inv : Nat → Env → Heap → Prop} {done : Env → Heap → Prop}
    (hcond : ∀ n l h, inv n l h → ∃ b : Bool, eval l h cond = .ok (.scalar (.bool b)))
    (hexit : ∀ n l h, inv n l h → eval l h cond = .ok (.scalar (.bool false)) → done l h)
    (hbody : ∀ n l h, inv n l h → eval l h cond = .ok (.scalar (.bool true)) →
      ∃ m, m < n ∧ ∃ k l₁ h₁,
        Steps k ⟨l, h, .run body, Frame.while cond body :: F⟩
          (finish l₁ h₁ (Frame.while cond body :: F)) ∧ inv m l₁ h₁) :
    ∀ n l h, inv n l h →
      ∃ k l' h', Steps k ⟨l, h, .run (.while sp cond body), F⟩
        (finish l' h' F) ∧ done l' h' := by
  intro n l h hinv
  obtain ⟨b, hb⟩ := hcond n l h hinv
  cases b with
  | false =>
      refine ⟨1, l, h, ?_, hexit n l h hinv hb⟩
      simpa [stepWhile, hb] using Steps.succ (Step.while l h F sp cond body) (Steps.zero _)
  | true =>
      have hstep : Steps 1 ⟨l, h, .run (.while sp cond body), F⟩
          ⟨l, h, .run body, Frame.while cond body :: F⟩ := by
        simpa [stepWhile, hb] using Steps.succ (Step.while l h F sp cond body) (Steps.zero _)
      obtain ⟨k, l', h', hsteps, hdone⟩ := loop_body_rule hcond hexit hbody n l h hinv hb
      exact ⟨1 + k, l', h', steps_trans hstep hsteps, hdone⟩

end Zjson.Theory.Source
