/-
The signed entry point against the kernel machine: the rewritten module is
what the kernel denotation runs, the extern boundary admits exactly the erased
32-bit values, and the kernel simulation is inherited unchanged.

The landed machine carries no runtime range-site mechanism (`stepK` and
`stepKE` take the extern table and the oracle only), so the signed entry point
adds no fault and no range-site theorem: a signed `c_int` is the whole erased
32-bit range, and the one-step and run simulations are L6's own theorems
instantiated at the kernel record.
-/

import Zjson.JsonSurface.DenoteSigned.SignedResolve
import Zjson.JsonSurface.DenoteKernel.Simulation

namespace Zjson.JsonSurface.DenoteSigned

open Zjson.JsonSurface.DenoteExt
open Zjson.JsonSurface.DenoteKernel
open Zjson.Semantics.Model
open Zjson.Core (CmpOp)

/-- A denoting signed module's kernel record is the kernel denotation of some
rewritten module. -/
theorem denoteSigned_kernel {m : Syntax.Module} {d : SignedDenotation}
    (h : denoteSigned m = .ok d) :
    ∃ m' : Syntax.Module, signedModule m = .ok m' ∧
      DenoteKernel.denoteKernel m' = .ok d.kernel := by
  unfold denoteSigned at h
  cases h1 : signedModule m with
  | error e => simp [h1] at h
  | ok m' =>
      cases h2 : DenoteKernel.denoteKernel m' with
      | error e => simp [h1, h2] at h
      | ok k =>
          simp only [h1, h2, Except.ok.injEq] at h
          subst h
          exact ⟨m', rfl, h2⟩

/-- The extern boundary admits exactly the erased 32-bit scalar. The statement
is over scalar values: a runtime *slice* or *pointer* descriptor whose stored
`ty` field is `.u32` would also satisfy `admit`'s type test, which is why the
boundary claim is stated for the scalars the extern table carries. -/
theorem signedBoundary_iff (w : Zjson.Core.Value) :
    Aty.admits .cUInt (.scalar w) = true ↔ ∃ u : UInt32, w = .u32 u := by
  cases w <;> simp [Aty.admits, EValue.ty?, Zjson.Core.Value.ty]

/-- The signed range's erasure is every 32-bit pattern. -/
theorem cIntErasure_surjective (u : UInt32) : sIntToU32 (u32ToSInt u) = u :=
  sIntToU32_u32ToSInt u

/-- The kernel simulation, inherited unchanged at the signed entry point's
kernel record. The extern table is the kernel record's own table. -/
theorem denoteSigned_simulates {m : Syntax.Module} {d : SignedDenotation}
    (h : denoteSigned m = .ok d) :
    Option.map EFunc.body d.kernel.entry = Option.map toEStmt d.kernel.surface ∧
    (∀ (X : List ExternSig) (Ω : Oracle),
      X = d.kernel.externs →
      ∀ (sc : SConfig) (c : EConfig),
        DenoteConfig sc c →
        (∀ (sc' : SConfig), KStep X Ω sc sc' →
          ∃ (n : Nat) (c' : EConfig), KESteps X Ω n c c' ∧ n = 1 ∧
            DenoteConfig sc' c') ∧
        outcomeS sc = outcomeOf c) := by
  obtain ⟨m', _, hk⟩ := denoteSigned_kernel h
  exact DenoteKernel.denoteKernel_simulates hk


/-! ## The table-erasure identity -/

open Zjson.JsonSurface.DenoteKernel

private theorem scalarElem?_signedTy : (t : Syntax.Ty) → scalarElem? (signedTy t) = scalarElem? t
  | .prim sp n => by
      by_cases hc : n = "c_int"
      · subst hc; rfl
      · simp [signedTy, hc]
  | .int sp s b => rfl
  | .slice sp c e => rfl
  | .array sp n e => rfl
  | .manyPtr sp c e => rfl
  | .ptr sp c a e => rfl
  | .vector sp n e => rfl
  | .optional sp e => rfl
  | .errorUnion sp errs ok => rfl

private theorem span_signedTy : (t : Syntax.Ty) → Syntax.Ty.span (signedTy t) = Syntax.Ty.span t
  | .prim sp n => by
      by_cases hc : n = "c_int"
      · subst hc; rfl
      · simp [signedTy, hc]
  | .int sp s b => rfl
  | .slice sp c e => rfl
  | .array sp n e => rfl
  | .manyPtr sp c e => rfl
  | .ptr sp c a e => rfl
  | .vector sp n e => rfl
  | .optional sp e => rfl
  | .errorUnion sp errs ok => rfl

/-- If the erased signed type is admitted, the original type is admitted too. -/
private theorem eraseTy_signedTy_converse (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts)
    (t : Syntax.Ty) (a : Aty) (t' : Syntax.Ty)
    (h : eraseTy layouts (signedTy t) = .ok (a, t')) :
    ∃ a0 : Aty, eraseTy layouts t = .ok (a0, t') := by
  cases t with
  | prim sp n =>
      by_cases hc : n = "c_int"
      · subst hc
        have hred : eraseTy layouts (signedTy (.prim sp "c_int")) =
            .ok (Aty.cUInt, Syntax.Ty.prim sp "u32") := by simp [signedTy, eraseTy]
        rw [hred] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Aty.cInt, by simp [eraseTy]⟩
      · have hs : signedTy (.prim sp n) = .prim sp n := by simp [signedTy, hc]
        rw [hs] at h
        exact ⟨a, h⟩
  | «int» sp s b => exact ⟨a, h⟩
  | slice sp c e =>
      cases e with
      | prim p n =>
          by_cases hc : n = "c_int"
          · subst hc
            simp only [signedTy] at h
            cases h
          · have hs : signedTy (.slice sp c (.prim p n)) = .slice sp c (.prim p n) := by
              simp [signedTy, hc]
            rw [hs] at h
            exact ⟨a, h⟩
      | «int» p s b =>
          have hs : signedTy (.slice sp c (.int p s b)) = .slice sp c (.int p s b) := by
            simp [signedTy]
          rw [hs] at h
          exact ⟨a, h⟩
      | slice p c' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
      | array p n' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
      | manyPtr p c' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
      | ptr p c' al' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
      | vector p n' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
      | optional p e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
      | errorUnion p errs' ok' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
  | array sp n e =>
      simp only [signedTy, eraseTy] at h
      cases h
  | manyPtr sp c e =>
      simp only [signedTy, eraseTy] at h ⊢
      rw [scalarElem?_signedTy e] at h
      rw [span_signedTy e] at h
      cases hsc : scalarElem? e with
      | none =>
          rw [hsc] at h
          cases h
      | some t =>
          rw [hsc] at h
          cases h
          exact ⟨_, rfl⟩
  | «ptr» sp c align e =>
      cases align with
      | some al =>
          simp only [signedTy, eraseTy] at h
          cases h
      | none =>
          cases e with
          | prim p n =>
              by_cases hc : n = "c_int"
              · subst hc
                have hnc : "c_uint" ∉ layouts := hlay.2
                have hred : eraseTy layouts (.ptr sp c none (.prim p "c_uint")) =
                    .error ⟨p, .unsupportedType "pointer element"⟩ := by
                  simp [eraseTy, hnc, scalarElem?]
                have hsy : signedTy (.ptr sp c none (.prim p "c_int")) =
                    .ptr sp c none (.prim p "c_uint") := by simp [signedTy]
                rw [hsy, hred] at h
                cases h
              · have hs : signedTy (.ptr sp c none (.prim p n)) =
                    .ptr sp c none (.prim p n) := by simp [signedTy, hc]
                rw [hs] at h
                exact ⟨a, h⟩
          | «int» p s b =>
              have hs : signedTy (.ptr sp c none (.int p s b)) =
                  .ptr sp c none (.int p s b) := by simp [signedTy]
              rw [hs] at h
              exact ⟨a, h⟩
          | slice p c' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
          | array p n' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
          | manyPtr p c' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
          | ptr p c' al' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
          | vector p n' e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
          | optional p e' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
          | errorUnion p errs' ok' => simp only [signedTy, eraseTy, scalarElem?] at h; cases h
  | vector sp n e =>
      simp only [signedTy, eraseTy] at h
      cases h
  | optional sp e =>
      simp only [signedTy, eraseTy] at h
      cases h
  | errorUnion sp errs ok =>
      simp only [signedTy, eraseTy] at h
      cases h

/-- The erased signed type's ABI type is the erasure of the original's. -/
private theorem eraseTy_signedTy_converse_rel (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts)
    (t : Syntax.Ty) (a : Aty) (t' : Syntax.Ty)
    (h : eraseTy layouts (signedTy t) = .ok (a, t')) :
    ∃ a0 : Aty, eraseTy layouts t = .ok (a0, t') ∧ eraseSignedAty a0 = a := by
  obtain ⟨a0, h0⟩ := eraseTy_signedTy_converse layouts hlay t a t' h
  have hf := eraseTy_signedTy layouts hlay t a0 t' h0
  rw [h] at hf
  simp only [Except.ok.injEq, Prod.mk.injEq] at hf
  exact ⟨a0, h0, hf.1.symm⟩


open Zjson.JsonSurface.DenoteKernel
open Zjson.Core (CmpOp)

private def isAnonStructExpr : Syntax.Expr → Bool
  | .anonStruct _ _ _ => true
  | _ => false

private theorem signedCmpSyn_not_anon (sp : Zjson.Surface.Span) (cop : CmpOp)
    (a b : Syntax.Expr) : isAnonStructExpr (signedCmpSyn sp cop a b) = false := by
  cases cop <;> simp [signedCmpSyn, isAnonStructExpr]

private theorem bindE_ok {α β : Type} {x : Except Zjson.JsonSurface.Denote.DenoteError α}
    {f : α → Except Zjson.JsonSurface.Denote.DenoteError β} {b : β}
    (h : bindE x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  unfold bindE at h
  cases x with
  | error e => simp at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem signedNegLit_ok {sp : Zjson.Surface.Span} {v : Nat} {e' : Syntax.Expr}
    (h : signedNegLit sp v = .ok e') :
    e' = .intLit sp (if v = 0 then 0 else 2 ^ 32 - v) := by
  unfold signedNegLit at h
  split at h
  · cases h; rfl
  · cases h

private theorem signedExpr_anonStruct (env : SEnv) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) (expected : Option Aty) (e e' : Syntax.Expr)
    (h : signedExpr env ctx fuel expected e = .ok e') :
    isAnonStructExpr e' = isAnonStructExpr e := by
  cases fuel with
  | zero => cases h
  | succ n =>
      cases e with
      | intLit sp v =>
          cases expected with
          | none => cases h; rfl
          | some a =>
              cases a with
              | cInt =>
                  obtain ⟨_, _, h1⟩ := bindE_ok h
                  cases h1; rfl
              | cUInt => cases h; rfl
              | prim t => cases h; rfl
              | layout c nm => cases h; rfl
      | charLit _ _ => cases h; rfl
      | stringLit _ _ => cases h; rfl
      | boolLit _ _ => cases h; rfl
      | nullLit _ => cases h; rfl
      | undefinedLit _ => cases h; rfl
      | ident _ _ => cases h; rfl
      | field sp r nm =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          cases h1; rfl
      | deref sp x =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          cases h1; rfl
      | index sp base idx =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          obtain ⟨_, _, h2⟩ := bindE_ok h1
          cases h2; rfl
      | range sp base lo hi =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          obtain ⟨_, _, h2⟩ := bindE_ok h1
          obtain ⟨_, _, h3⟩ := bindE_ok h2
          cases h3; rfl
      | call sp callee args =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          obtain ⟨_, _, h2⟩ := bindE_ok h1
          cases h2; rfl
      | builtin sp b args =>
          cases expected with
          | none =>
              obtain ⟨_, _, h1⟩ := bindE_ok h
              cases h1; rfl
          | some a =>
              cases a with
              | cInt =>
                  simp only [signedExpr] at h
                  split at h
                  · split at h
                    · obtain ⟨_, _, h1⟩ := bindE_ok h
                      cases h1; rfl
                    · obtain ⟨_, _, h1⟩ := bindE_ok h
                      obtain ⟨_, _, h2⟩ := bindE_ok h1
                      cases h2; rfl
                  · obtain ⟨_, _, h1⟩ := bindE_ok h
                    cases h1; rfl
              | cUInt =>
                  obtain ⟨_, _, h1⟩ := bindE_ok h
                  cases h1; rfl
              | prim t =>
                  obtain ⟨_, _, h1⟩ := bindE_ok h
                  cases h1; rfl
              | layout c nm =>
                  obtain ⟨_, _, h1⟩ := bindE_ok h
                  cases h1; rfl
      | structLit sp ty fields =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          cases h1; rfl
      | anonStruct sp isE items =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          cases h1; rfl
      | unary sp op x =>
          cases op with
          | neg =>
              cases x with
              | intLit lsp v =>
                  cases expected with
                  | none => cases h; rfl
                  | some a =>
                      cases a with
                      | cInt =>
                          change signedNegLit lsp v = .ok e' at h
                          rw [signedNegLit_ok h]
                          rfl
                      | cUInt => cases h; rfl
                      | prim t => cases h; rfl
                      | layout c nm => cases h; rfl
              | _ =>
                  obtain ⟨_, _, h1⟩ := bindE_ok h
                  cases h1; rfl
          | addrOf =>
              obtain ⟨_, _, h1⟩ := bindE_ok h
              cases h1; rfl
          | deref =>
              obtain ⟨_, _, h1⟩ := bindE_ok h
              cases h1; rfl
          | bitNot =>
              obtain ⟨_, _, h1⟩ := bindE_ok h
              cases h1; rfl
          | not =>
              obtain ⟨_, _, h1⟩ := bindE_ok h
              cases h1; rfl
      | bin sp op a b =>
          cases hcop : cmpOpOf op with
          | none =>
              simp only [signedExpr, hcop] at h
              obtain ⟨_, _, h1⟩ := bindE_ok h
              obtain ⟨_, _, h2⟩ := bindE_ok h1
              cases h2; rfl
          | some cop =>
              simp only [signedExpr, hcop] at h
              split at h
              · obtain ⟨_, _, h1⟩ := bindE_ok h
                obtain ⟨_, _, h2⟩ := bindE_ok h1
                cases h2; rfl
              · split at h
                · split at h
                  · obtain ⟨_, _, h1⟩ := bindE_ok h
                    obtain ⟨_, _, h2⟩ := bindE_ok h1
                    cases h2; exact signedCmpSyn_not_anon _ _ _ _
                  · obtain ⟨_, _, h1⟩ := bindE_ok h
                    obtain ⟨_, _, h2⟩ := bindE_ok h1
                    cases h2; rfl
                · split at h
                  · split at h
                    · obtain ⟨_, _, h1⟩ := bindE_ok h
                      obtain ⟨_, _, h2⟩ := bindE_ok h1
                      cases h2; exact signedCmpSyn_not_anon _ _ _ _
                    · obtain ⟨_, _, h1⟩ := bindE_ok h
                      obtain ⟨_, _, h2⟩ := bindE_ok h1
                      cases h2; rfl
                  · split at h
                    · obtain ⟨_, _, h1⟩ := bindE_ok h
                      obtain ⟨_, _, h2⟩ := bindE_ok h1
                      cases h2; exact signedCmpSyn_not_anon _ _ _ _
                    · obtain ⟨_, _, h1⟩ := bindE_ok h
                      obtain ⟨_, _, h2⟩ := bindE_ok h1
                      cases h2; rfl
      | ifExpr sp c t f =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          obtain ⟨_, _, h2⟩ := bindE_ok h1
          obtain ⟨_, _, h3⟩ := bindE_ok h2
          cases h3; rfl
      | comptimeExpr sp x =>
          obtain ⟨_, _, h1⟩ := bindE_ok h
          cases h1; rfl
      | switchExpr sp scrut arms dflt => cases h
      | retExpr sp v => cases h
      | orelseExpr sp a b => cases h
      | tryExpr sp a => cases h
      | catchBlock sp a n b => cases h
      | catchExpr sp a n b => cases h


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private theorem layoutNames_const_cons (sp : Zjson.Surface.Span) (p : Bool) (name : String)
    (ty : Option Syntax.Ty) (init : Syntax.Expr) (rest : List Syntax.Item) :
    layoutNames (Syntax.Item.constDecl sp p name ty init :: rest) =
      (if isAnonStructExpr init then name :: layoutNames rest else layoutNames rest) := by
  cases init <;> simp [layoutNames, isAnonStructExpr]

private theorem layoutNames_signedItems (ctx : List (String × List Aty × Aty)) (fuel : Nat) :
    ∀ (items items' : List Syntax.Item),
      signedItems ctx fuel items = .ok items' →
      layoutNames items' = layoutNames items
  | [], items', hs => by
      simp only [signedItems] at hs
      cases hs; rfl
  | it :: rest, items', hs => by
      simp only [signedItems] at hs
      cases hsi : signedItem ctx fuel it with
      | error e => simp [bindE, hsi] at hs
      | ok it' =>
          simp only [bindE, hsi] at hs
          cases hsr : signedItems ctx fuel rest with
          | error e => simp [bindE, hsr] at hs
          | ok rest' =>
              simp only [bindE, hsr] at hs
              cases hs
              have htail := layoutNames_signedItems ctx fuel rest rest' hsr
              cases it with
              | fnItem f =>
                  cases f with
                  | mk nm ps rt body pub inl ext cc sp =>
                      simp only [signedItem] at hsi
                      cases hf : signedFn [] ctx fuel (.mk nm ps rt body pub inl ext cc sp) with
                      | error e => simp [bindE, hf] at hsi
                      | ok f' =>
                          simp only [bindE, hf] at hsi
                          cases hsi
                          simp only [layoutNames]
                          exact htail
              | constDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          rw [layoutNames_const_cons, layoutNames_const_cons, htail,
                            signedExpr_anonStruct [] ctx fuel (tyOpt.bind syntacticAty?) init init' hex]
              | varDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          simp only [layoutNames]
                          exact htail
              | comptimeBlock sp2 b =>
                  simp only [signedItem] at hsi
                  cases hb : signedBlock [] ctx fuel none b with
                  | error e => simp [bindE, hb] at hsi
                  | ok b' =>
                      simp only [bindE, hb] at hsi
                      cases hsi
                      simp only [layoutNames]
                      exact htail
              | errorSetDecl sp2 isPub nm2 parts =>
                  simp only [signedItem] at hsi
                  cases hsi
                  simp only [layoutNames]
                  exact htail

private theorem not_mem_layoutNames_of_shadow_none (items : List Syntax.Item)
    (h : shadowLayoutSpan? items = none) (nm : String)
    (hbad : nm = "c_int" ∨ nm = "c_uint") : nm ∉ layoutNames items := by
  induction items with
  | nil => simp [layoutNames]
  | cons it rest ih =>
      cases it with
      | constDecl sp isPub nm0 tyOpt init =>
          cases init with
          | anonStruct esp isE sits =>
              simp only [shadowLayoutSpan?] at h
              by_cases hname : nm0 = "c_int" ∨ nm0 = "c_uint"
              · simp [hname] at h
              · rw [if_neg hname] at h
                have hrec := ih h
                simp only [layoutNames]
                intro hm
                rcases List.mem_cons.mp hm with rfl | hmem
                · exact hname hbad
                · exact hrec hmem
          | _ =>
              simp only [shadowLayoutSpan?, layoutNames] at h ⊢
              exact ih h
      | varDecl sp isPub nm0 tyOpt init =>
          simp only [shadowLayoutSpan?, layoutNames] at h ⊢
          exact ih h
      | fnItem f =>
          simp only [shadowLayoutSpan?, layoutNames] at h ⊢
          exact ih h
      | comptimeBlock sp b =>
          simp only [shadowLayoutSpan?, layoutNames] at h ⊢
          exact ih h
      | errorSetDecl sp isPub nm0 parts =>
          simp only [shadowLayoutSpan?, layoutNames] at h ⊢
          exact ih h

private theorem shadowLayoutSpan?_none_hlay (items : List Syntax.Item)
    (h : shadowLayoutSpan? items = none) :
    "c_int" ∉ layoutNames items ∧ "c_uint" ∉ layoutNames items :=
  ⟨not_mem_layoutNames_of_shadow_none items h "c_int" (Or.inl rfl),
   not_mem_layoutNames_of_shadow_none items h "c_uint" (Or.inr rfl)⟩


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private theorem externRetAty_cInt {layouts : List String} {ty : Syntax.Ty} {t' : Syntax.Ty}
    (h : eraseTy layouts ty = .ok (Aty.cInt, t')) :
    externRetAty layouts ty = .ok Aty.cInt := by
  unfold externRetAty
  rw [h]
  rfl

private theorem externRetAty_cUInt {layouts : List String} {ty : Syntax.Ty} {t' : Syntax.Ty}
    (h : eraseTy layouts ty = .ok (Aty.cUInt, t')) :
    externRetAty layouts ty = .ok Aty.cUInt := by
  unfold externRetAty
  rw [h]
  rfl

private theorem externRetAty_prim {layouts : List String} {ty : Syntax.Ty} {t' : Syntax.Ty}
    {t : Zjson.Core.Ty} (h : eraseTy layouts ty = .ok (Aty.prim t, t'))
    (hu : t.isUnsigned = true) :
    externRetAty layouts ty = .ok (Aty.prim t) := by
  unfold externRetAty
  rw [h]
  simp only [bind, Except.bind, hu, if_true]
  rfl

private theorem externParams_cons {layouts : List String} {p : Syntax.Param}
    {ps : List Syntax.Param} {a : Aty} {as_ : List Aty}
    (hp : externParamAty layouts p = .ok a)
    (hr : externParams layouts ps = .ok as_) :
    externParams layouts (p :: ps) = .ok (a :: as_) := by
  unfold externParams
  rw [hp, hr]
  rfl


private theorem externParamAty_converse (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (p : Syntax.Param) (a : Aty)
    (h : externParamAty layouts (signedParam p) = .ok a) :
    ∃ a0, externParamAty layouts p = .ok a0 := by
  cases p with
  | mk nm ty sp ic =>
      cases ic
      · rw [show signedParam (.mk nm ty sp false) = .mk nm (signedTy ty) sp false from rfl,
            externParamAty_false] at h
        cases he : eraseTy layouts (signedTy ty) with
        | error e =>
            rw [he] at h
            change Except.error e = Except.ok a at h
            cases h
        | ok x =>
            obtain ⟨a', t'⟩ := x
            rw [he] at h
            obtain ⟨a0, h0⟩ := eraseTy_signedTy_converse layouts hlay ty a' t' he
            exact ⟨a0, by rw [externParamAty_false]; simp [h0, Except.map]⟩
      · change externParamAty layouts (.mk nm (signedTy ty) sp true) = .ok a at h
        cases h

private theorem externParams_converse (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) :
    ∀ (ps : List Syntax.Param) (as' : List Aty),
      externParams layouts (ps.map signedParam) = .ok as' →
      ∃ as, externParams layouts ps = .ok as
  | [], as', h => by
      simp [externParams] at h
      cases h
      exact ⟨[], rfl⟩
  | p :: ps, as', h => by
      simp only [List.map_cons, externParams] at h
      cases hp : externParamAty layouts (signedParam p) with
      | error e =>
          rw [hp] at h
          change Except.error e = Except.ok as' at h
          cases h
      | ok a =>
          cases hrest : externParams layouts (ps.map signedParam) with
          | error e =>
              rw [hp, hrest] at h
              change Except.error e = Except.ok as' at h
              cases h
          | ok as_ =>
              obtain ⟨a0, h0⟩ := externParamAty_converse layouts hlay p a hp
              obtain ⟨as0, h0'⟩ := externParams_converse layouts hlay ps as_ hrest
              exact ⟨a0 :: as0, externParams_cons h0 h0'⟩

private theorem externRetAty_converse (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (ty : Syntax.Ty) (a : Aty)
    (h : externRetAty layouts (signedTy ty) = .ok a) :
    ∃ a0, externRetAty layouts ty = .ok a0 := by
  simp only [externRetAty] at h
  cases he : eraseTy layouts (signedTy ty) with
  | error e =>
      rw [he] at h
      change Except.error e = Except.ok a at h
      cases h
  | ok x =>
      obtain ⟨a', t'⟩ := x
      rw [he] at h
      obtain ⟨a0, h0, hrel⟩ := eraseTy_signedTy_converse_rel layouts hlay ty a' t' he
      cases a0 with
      | cInt => exact ⟨.cInt, externRetAty_cInt h0⟩
      | cUInt => exact ⟨.cUInt, externRetAty_cUInt h0⟩
      | prim t =>
          subst a'
          by_cases hu : t.isUnsigned
          · exact ⟨.prim t, externRetAty_prim h0 hu⟩
          · simp only [bind, Except.bind, eraseSignedAty] at h
            rw [if_neg hu] at h
            cases h
      | layout c n =>
          subst a'
          simp only [bind, Except.bind, eraseSignedAty] at h
          cases h

private theorem scanKernelExterns_signedItems_converse (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (ctx : List (String × List Aty × Aty))
    (fuel : Nat) :
    ∀ (items items' : List Syntax.Item) (externs' : List ExternSig),
      signedItems ctx fuel items = .ok items' →
      scanKernelExterns layouts items' = .ok externs' →
      ∃ externs, scanKernelExterns layouts items = .ok externs
  | [], items', es', hs, he => by
      simp only [signedItems] at hs
      cases hs
      simp only [scanKernelExterns] at he
      cases he
      exact ⟨[], rfl⟩
  | it :: rest, items', es', hs, he => by
      simp only [signedItems] at hs
      cases hsi : signedItem ctx fuel it with
      | error e => simp [bindE, hsi] at hs
      | ok it' =>
          simp only [bindE, hsi] at hs
          cases hsr : signedItems ctx fuel rest with
          | error e => simp [bindE, hsr] at hs
          | ok rest' =>
              simp only [bindE, hsr] at hs
              cases hs
              cases it with
              | fnItem f =>
                  cases f with
                  | mk nm ps rt body pub inl ext cc sp =>
                      simp only [signedItem] at hsi
                      cases hfn : signedFn [] ctx fuel (.mk nm ps rt body pub inl ext cc sp) with
                      | error e => simp [bindE, hfn] at hsi
                      | ok f' =>
                          simp only [bindE, hfn] at hsi
                          cases hsi
                          cases ext
                          · obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
                              signedFn_facts [] ctx fuel _ f' hfn nm ps rt body pub inl false cc sp rfl
                            subst hshape
                            simp only [scanKernelExterns] at he
                            exact scanKernelExterns_signedItems_converse layouts hlay ctx fuel
                              rest rest' es' hsr he
                          · cases body with
                            | some b =>
                                obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
                                  signedFn_facts [] ctx fuel _ f' hfn nm ps rt (some b) pub inl true cc sp rfl
                                subst hshape
                                cases body' with
                                | none => simp at hbody
                                | some b' =>
                                    simp only [scanKernelExterns] at he
                                    cases he
                            | none =>
                                obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
                                  signedFn_facts [] ctx fuel _ f' hfn nm ps rt none pub inl true cc sp rfl
                                subst hshape
                                cases body' with
                                | some b' => simp at hbody
                                | none =>
                                    simp only [scanKernelExterns] at he
                                    cases hpe : externParams layouts ps'.toList with
                                    | error e =>
                                        rw [hpe] at he
                                        change Except.error e = Except.ok es' at he
                                        cases he
                                    | ok as_ =>
                                        cases hre : externRetAty layouts (signedTy rt) with
                                        | error e =>
                                            rw [hpe, hre] at he
                                            change Except.error e = Except.ok es' at he
                                            cases he
                                        | ok r =>
                                            cases hrest : scanKernelExterns layouts rest' with
                                            | error e =>
                                                rw [hpe, hre, hrest] at he
                                                change Except.error e = Except.ok es' at he
                                                cases he
                                            | ok restEx =>
                                                simp only [hpe, hre, hrest] at he
                                                rw [hmap] at hpe
                                                obtain ⟨as0, has0⟩ :=
                                                  externParams_converse layouts hlay ps.toList as_ hpe
                                                obtain ⟨r0, hr0⟩ :=
                                                  externRetAty_converse layouts hlay rt r hre
                                                obtain ⟨restEx0, hrest0⟩ :=
                                                  scanKernelExterns_signedItems_converse layouts hlay ctx fuel
                                                    rest rest' restEx hsr hrest
                                                refine ⟨⟨nm, as0, r0, sp⟩ :: restEx0, ?_⟩
                                                simp only [scanKernelExterns]
                                                rw [has0, hr0, hrest0]
                                                rfl
              | constDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          simp only [scanKernelExterns] at he
                          exact scanKernelExterns_signedItems_converse layouts hlay ctx fuel
                            rest rest' es' hsr he
              | varDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          simp only [scanKernelExterns] at he
                          exact scanKernelExterns_signedItems_converse layouts hlay ctx fuel
                            rest rest' es' hsr he
              | comptimeBlock sp2 b =>
                  simp only [signedItem] at hsi
                  cases hb : signedBlock [] ctx fuel none b with
                  | error e => simp [bindE, hb] at hsi
                  | ok b' =>
                      simp only [bindE, hb] at hsi
                      cases hsi
                      simp only [scanKernelExterns] at he
                      exact scanKernelExterns_signedItems_converse layouts hlay ctx fuel
                        rest rest' es' hsr he
              | errorSetDecl sp2 isPub nm2 parts =>
                  simp only [signedItem] at hsi
                  cases hsi
                  simp only [scanKernelExterns] at he
                  exact scanKernelExterns_signedItems_converse layouts hlay ctx fuel
                    rest rest' es' hsr he


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private theorem signedParamAtys?_kernelParams (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts) (fnName : String) :
    ∀ (ps : List Syntax.Param) (as' : List Aty) (cps : List KComptimeParam)
      (env : List (String × KLocal)),
      kernelParams layouts fnName (ps.map signedParam) = .ok (as', cps, env) →
      ∃ as0, signedParamAtys? layouts ps = some as0 ∧ as0.map eraseSignedAty = as' := by
  intro ps
  induction ps with
  | nil =>
      intro as' cps env hk
      simp only [List.map_nil, kernelParams] at hk
      cases hk
      exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
      intro as' cps env hk
      cases p with
      | mk nm ty sp ic =>
          cases ic
          · simp only [List.map_cons, kernelParams, signedParam] at hk
            cases hkp : kernelParam layouts fnName (.mk nm (signedTy ty) sp false) with
            | error e => rw [hkp] at hk; cases hk
            | ok x =>
                obtain ⟨a?, cp?, k⟩ := x
                rw [hkp] at hk
                cases hkr : kernelParams layouts fnName (List.map signedParam ps) with
                | error e => rw [hkr] at hk; cases hk
                | ok y =>
                    obtain ⟨as_, cpsr, envr⟩ := y
                    rw [hkr] at hk
                    simp only [bind, Except.bind] at hk
                    change Except.ok (a?.toList ++ as_, cp?.toList ++ cpsr, k :: envr) =
                      Except.ok (as', cps, env) at hk
                    cases hk
                    obtain ⟨as0, hsa, hmap⟩ := ih as_ cpsr envr hkr
                    have hkp' : ∃ a0' t', eraseTy layouts (signedTy ty) = .ok (a0', t') ∧
                        a? = some a0' := by
                      simp only [kernelParam] at hkp
                      symm at hkp
                      cases he : eraseTy layouts (signedTy ty) with
                      | error e => rw [he] at hkp; cases hkp
                      | ok z =>
                          obtain ⟨a0', t'⟩ := z
                          rw [he] at hkp
                          simp only [bind, Except.bind] at hkp
                          cases hkp
                          exact ⟨a0', t', rfl, rfl⟩
                    obtain ⟨a0', t', he, ha⟩ := hkp'
                    obtain ⟨a0, h0, hrel⟩ :=
                      eraseTy_signedTy_converse_rel layouts hlay ty a0' t' he
                    refine ⟨a0 :: as0, ?_, ?_⟩
                    · simp [signedParamAtys?, hsa, h0]
                    · rw [ha]
                      simp only [Option.toList, List.map_cons]
                      rw [hrel, hmap]
                      simp
          · simp only [List.map_cons, kernelParams, signedParam] at hk
            cases hkp : kernelParam layouts fnName (.mk nm (signedTy ty) sp true) with
            | error e => rw [hkp] at hk; cases hk
            | ok x =>
                obtain ⟨a?, cp?, k⟩ := x
                rw [hkp] at hk
                cases hkr : kernelParams layouts fnName (List.map signedParam ps) with
                | error e => rw [hkr] at hk; cases hk
                | ok y =>
                    obtain ⟨as_, cpsr, envr⟩ := y
                    rw [hkr] at hk
                    simp only [bind, Except.bind] at hk
                    change Except.ok (a?.toList ++ as_, cp?.toList ++ cpsr, k :: envr) =
                      Except.ok (as', cps, env) at hk
                    cases hk
                    obtain ⟨as0, hsa, hmap⟩ := ih as_ cpsr envr hkr
                    have ha : a? = none := by
                      simp only [kernelParam] at hkp
                      symm at hkp
                      cases hx : syntacticAty? (signedTy ty) with
                      | none => rw [hx] at hkp; cases hkp
                      | some a0 => rw [hx] at hkp; cases hkp; rfl
                    refine ⟨as0, ?_, ?_⟩
                    · simp only [signedParamAtys?]; exact hsa
                    · rw [ha]
                      simp only [Option.toList, List.nil_append]
                      exact hmap


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private theorem signedFnSig?_kernelSig (layouts : List String)
    (hlay : "c_int" ∉ layouts ∧ "c_uint" ∉ layouts)
    (env : SEnv) (ctx : List (String × List Aty × Aty)) (fuel : Nat)
    (f f' : Syntax.FnDecl) (hsf : signedFn env ctx fuel f = .ok f')
    (ctx' : KCallCtx) (sig : KFuncSig) (cps : List KComptimeParam)
    (klocals : List (String × KLocal))
    (hk : kernelSig layouts ctx' fuel f' = .ok (sig, cps, klocals)) :
    ∃ s0, signedFnSig? layouts f = some s0 ∧ mapSig eraseSignedAty s0 = sig := by
  cases f with
  | mk nm ps rt body pub inl ext cc sp =>
      cases body with
      | none =>
          obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
            signedFn_facts env ctx fuel _ f' hsf nm ps rt none pub inl ext cc sp rfl
          subst hshape
          cases body' with
          | some b' => simp at hbody
          | none =>
              simp only [kernelSig] at hk
              cases hk
      | some b =>
          obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
            signedFn_facts env ctx fuel _ f' hsf nm ps rt (some b) pub inl ext cc sp rfl
          subst hshape
          cases body' with
          | none => simp at hbody
          | some b' =>
            simp only [kernelSig] at hk
            simp only [bind, Except.bind] at hk
            split at hk
            · cases hk
            · rename_i x v hkp
              obtain ⟨atys, cps', env'⟩ := v
              simp only [bind, Except.bind] at hk
              split at hk
              · cases hk
              · rename_i x1 v1 hr
                obtain ⟨ret, t'⟩ := v1
                cases ret with
                | cInt =>
                    simp only [bind, Except.bind] at hk
                    split at hk
                    · cases hk
                    · rename_i x2 u hcs
                      change Except.ok (⟨nm, atys, Aty.cInt⟩, cps', env') =
                        Except.ok (sig, cps, klocals) at hk
                      cases hk
                      rw [hmap] at hkp
                      obtain ⟨as0, hsa, hmapA⟩ :=
                        signedParamAtys?_kernelParams layouts hlay nm ps.toList atys cps klocals hkp
                      obtain ⟨ret0, hret0, hrelret⟩ :=
                        eraseTy_signedTy_converse_rel layouts hlay rt Aty.cInt t' hr
                      refine ⟨⟨nm, as0, ret0⟩, ?_, ?_⟩
                      · simp only [signedFnSig?, hret0, hsa]; rfl
                      · simp only [mapSig]
                        rw [hmapA, hrelret]
                | cUInt =>
                    simp only [bind, Except.bind] at hk
                    split at hk
                    · cases hk
                    · rename_i x2 u hcs
                      change Except.ok (⟨nm, atys, Aty.cUInt⟩, cps', env') =
                        Except.ok (sig, cps, klocals) at hk
                      cases hk
                      rw [hmap] at hkp
                      obtain ⟨as0, hsa, hmapA⟩ :=
                        signedParamAtys?_kernelParams layouts hlay nm ps.toList atys cps klocals hkp
                      obtain ⟨ret0, hret0, hrelret⟩ :=
                        eraseTy_signedTy_converse_rel layouts hlay rt Aty.cUInt t' hr
                      refine ⟨⟨nm, as0, ret0⟩, ?_, ?_⟩
                      · simp only [signedFnSig?, hret0, hsa]; rfl
                      · simp only [mapSig]
                        rw [hmapA, hrelret]
                | prim t =>
                    simp only [bind, Except.bind] at hk
                    split at hk
                    · rename_i hu
                      split at hk
                      · cases hk
                      · rename_i x2 u hcs
                        change Except.ok (⟨nm, atys, Aty.prim t⟩, cps', env') =
                          Except.ok (sig, cps, klocals) at hk
                        cases hk
                        rw [hmap] at hkp
                        obtain ⟨as0, hsa, hmapA⟩ :=
                          signedParamAtys?_kernelParams layouts hlay nm ps.toList atys cps klocals hkp
                        obtain ⟨ret0, hret0, hrelret⟩ :=
                          eraseTy_signedTy_converse_rel layouts hlay rt (Aty.prim t) t' hr
                        refine ⟨⟨nm, as0, ret0⟩, ?_, ?_⟩
                        · simp only [signedFnSig?, hret0, hsa]; rfl
                        · simp only [mapSig]
                          rw [hmapA, hrelret]
                    · cases hk
                | layout c n =>
                    simp only [bind, Except.bind] at hk
                    split at hk
                    · cases hk
                    · rename_i hth
                      cases hth


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private structure ScanEntry where
  fn : Syntax.FnDecl
  sig : KFuncSig
  cps : List KComptimeParam

private def entryCandidate? (it : Syntax.Item) : Option Syntax.Item :=
  match it with
  | .fnItem (.mk _ _ _ body _ _ isExtern _ _) =>
      match body with
      | some _ => if isExtern then none else some it
      | none => none
  | _ => none

@[simp] private theorem entryCandidate?_fnItem_none (nm : String) (ps : Array Syntax.Param)
    (rt : Syntax.Ty) (pub inl ext : Bool) (cc : Option String) (sp : Zjson.Surface.Span) :
    entryCandidate? (.fnItem (.mk nm ps rt none pub inl ext cc sp)) = none := rfl

@[simp] private theorem entryCandidate?_fnItem_extern (nm : String) (ps : Array Syntax.Param)
    (rt : Syntax.Ty) (body : Option Syntax.Block) (pub inl : Bool) (cc : Option String)
    (sp : Zjson.Surface.Span) :
    entryCandidate? (.fnItem (.mk nm ps rt body pub inl true cc sp)) = none := by
  cases body <;> rfl

@[simp] private theorem entryCandidate?_constDecl (sp : Zjson.Surface.Span) (isPub : Bool)
    (nm : String) (ty : Option Syntax.Ty) (init : Syntax.Expr) :
    entryCandidate? (.constDecl sp isPub nm ty init) = none := rfl

@[simp] private theorem entryCandidate?_varDecl (sp : Zjson.Surface.Span) (isPub : Bool)
    (nm : String) (ty : Option Syntax.Ty) (init : Syntax.Expr) :
    entryCandidate? (.varDecl sp isPub nm ty init) = none := rfl

@[simp] private theorem entryCandidate?_comptimeBlock (sp : Zjson.Surface.Span) (b : Syntax.Block) :
    entryCandidate? (.comptimeBlock sp b) = none := rfl

@[simp] private theorem entryCandidate?_errorSetDecl (sp : Zjson.Surface.Span)
    (isPub : Bool) (nm : String) (parts : Array Syntax.ErrorSetPart) :
    entryCandidate? (.errorSetDecl sp isPub nm parts) = none := rfl

private def entryCandidates (items : List Syntax.Item) : List Syntax.Item :=
  items.filterMap entryCandidate?

private theorem entryCandidates_cons_none (it : Syntax.Item) (rest : List Syntax.Item)
    (h : entryCandidate? it = none) :
    entryCandidates (it :: rest) = entryCandidates rest := by
  simp [entryCandidates, List.filterMap_cons, h]

private def lastEntryItem? (items : List Syntax.Item) : Option Syntax.Item :=
  (entryCandidates items).getLast?

private theorem signedEntryOf_eq (m : Syntax.Module) :
    signedEntryOf m = (lastEntryItem? m.items.toList).bind (fun it =>
      match it with
      | .fnItem f => signedFnSig? (layoutNames m.items.toList) f
      | _ => none) := rfl

private theorem getLast?_map {α β : Type} (g : α → β) :
    ∀ (l : List α) (b : β),
      (l.map g).getLast? = some b → ∃ a, l.getLast? = some a ∧ g a = b
  | [], b, h => by simp [List.getLast?] at h
  | [a], b, h => by
      simp only [List.map_cons, List.map_nil, List.getLast?] at h
      cases h
      exact ⟨a, rfl, rfl⟩
  | a :: b' :: l, b, h => by
      change (List.map g (b' :: l)).getLast? = some b at h
      exact getLast?_map g (b' :: l) b h

private theorem scanKernelFunctions_candidates (layouts : List String) (externs : List ExternSig)
    (fuel : Nat) :
    ∀ (items : List Syntax.Item) (acc : List (String × List Aty))
      (sigs : List (KFuncSig × List KComptimeParam)),
      scanKernelFunctions layouts externs fuel items acc = .ok sigs →
      ∃ entries : List ScanEntry,
        (entries.map (fun e => Syntax.Item.fnItem e.fn)) = entryCandidates items ∧
        sigs = entries.map (fun e => (e.sig, e.cps)) ∧
        (∀ e ∈ entries, ∃ ctx env,
          kernelSig layouts ctx fuel e.fn = .ok (e.sig, e.cps, env))
  | [], acc, sigs, h => by
      simp only [scanKernelFunctions] at h
      cases h
      exact ⟨[], rfl, rfl, by simp⟩
  | it :: rest, acc, sigs, h => by
      cases it with
      | fnItem f =>
          cases f with
          | mk nm ps rt body pub inl ext cc sp =>
              cases ext
              · cases body with
                | none =>
                    simp [scanKernelFunctions] at h
                    obtain ⟨entries, hc, hs, hp⟩ :=
                      scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
                    refine ⟨entries, ?_, hs, hp⟩
                    rw [entryCandidates_cons_none _ _
                      (entryCandidate?_fnItem_none nm ps rt pub inl false cc sp)]
                    exact hc
                | some b =>
                    simp [scanKernelFunctions] at h
                    simp only [bind, Except.bind] at h
                    split at h
                    · cases h
                    · rename_i x v hk
                      obtain ⟨sigl, cpsl, envl⟩ := v
                      cases hrest : scanKernelFunctions layouts externs fuel rest
                        (acc ++ [(sigl.name, sigl.params)]) with
                      | error e => rw [hrest] at h; cases h
                      | ok sigsRest =>
                          rw [hrest] at h
                          simp only [Except.map, Except.ok.injEq] at h
                          cases h
                          obtain ⟨entries, hc, hs, hp⟩ :=
                            scanKernelFunctions_candidates layouts externs fuel rest
                              (acc ++ [(sigl.name, sigl.params)]) sigsRest hrest
                          refine ⟨⟨.mk nm ps rt (some b) pub inl false cc sp, sigl, cpsl⟩ :: entries,
                            ?_, ?_, ?_⟩
                          · simp [entryCandidates, entryCandidate?, hc]
                          · simp only [List.map_cons]
                            rw [hs]
                          · intro e he
                            rcases List.mem_cons.mp he with rfl | he
                            · exact ⟨⟨externs, acc⟩, envl, hk⟩
                            · exact hp e he
              · cases body with
                | none =>
                    simp [scanKernelFunctions] at h
                    obtain ⟨entries, hc, hs, hp⟩ :=
                      scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
                    refine ⟨entries, ?_, hs, hp⟩
                    rw [entryCandidates_cons_none _ _
                      (entryCandidate?_fnItem_none nm ps rt pub inl true cc sp)]
                    exact hc
                | some b =>
                    simp [scanKernelFunctions] at h
                    obtain ⟨entries, hc, hs, hp⟩ :=
                      scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
                    refine ⟨entries, ?_, hs, hp⟩
                    rw [entryCandidates_cons_none _ _
                      (entryCandidate?_fnItem_extern nm ps rt (some b) pub inl cc sp)]
                    exact hc
      | constDecl sp isPub nm tyOpt init =>
          simp [scanKernelFunctions] at h
          obtain ⟨entries, hc, hs, hp⟩ :=
            scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
          refine ⟨entries, ?_, hs, hp⟩
          rw [entryCandidates_cons_none _ _ (entryCandidate?_constDecl sp isPub nm tyOpt init)]
          exact hc
      | varDecl sp isPub nm tyOpt init =>
          simp [scanKernelFunctions] at h
          obtain ⟨entries, hc, hs, hp⟩ :=
            scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
          refine ⟨entries, ?_, hs, hp⟩
          rw [entryCandidates_cons_none _ _ (entryCandidate?_varDecl sp isPub nm tyOpt init)]
          exact hc
      | comptimeBlock sp b =>
          simp [scanKernelFunctions] at h
          obtain ⟨entries, hc, hs, hp⟩ :=
            scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
          refine ⟨entries, ?_, hs, hp⟩
          rw [entryCandidates_cons_none _ _ (entryCandidate?_comptimeBlock sp b)]
          exact hc
      | errorSetDecl sp isPub nm parts =>
          simp [scanKernelFunctions] at h
          obtain ⟨entries, hc, hs, hp⟩ :=
            scanKernelFunctions_candidates layouts externs fuel rest acc sigs h
          refine ⟨entries, ?_, hs, hp⟩
          rw [entryCandidates_cons_none _ _ (entryCandidate?_errorSetDecl sp isPub nm parts)]
          exact hc


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private theorem denoteKernelPre_parts {m : Syntax.Module} {items' : List Syntax.Item}
    {externs : List ExternSig} {sigs : List (KFuncSig × List KComptimeParam)}
    {layouts : List String}
    (h : denoteKernelPre m = .ok (items', externs, sigs, layouts)) :
    scanKernelExterns (layoutNames m.items.toList) m.items.toList = .ok externs ∧
    scanKernelFunctions (layoutNames m.items.toList) externs m.span.stop m.items.toList [] = .ok sigs := by
  unfold denoteKernelPre at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i x1 h1
    split at h
    · cases h
    · rename_i v h2
      split at h
      · cases h
      · rename_i v1 h3
        split at h
        · split at h
          · cases h
          · rename_i v2 hthrow
            cases hthrow
        · split at h
          · cases h
          · rename_i v3 h4
            change Except.ok (v3, v, v1, layoutNames m.items.toList) =
              Except.ok (items', externs, sigs, layouts) at h
            cases h
            exact ⟨h2, h3⟩


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

@[simp] private theorem entryCandidate?_fnItem_some (nm : String) (ps : Array Syntax.Param)
    (rt : Syntax.Ty) (b : Syntax.Block) (pub inl : Bool) (cc : Option String)
    (sp : Zjson.Surface.Span) :
    entryCandidate? (.fnItem (.mk nm ps rt (some b) pub inl false cc sp)) =
      some (.fnItem (.mk nm ps rt (some b) pub inl false cc sp)) := rfl

private theorem entryCandidates_signedItems (ctx : List (String × List Aty × Aty)) (fuel : Nat) :
    ∀ (items items' : List Syntax.Item),
      signedItems ctx fuel items = .ok items' →
      ∃ prs : List (Syntax.FnDecl × Syntax.FnDecl),
        entryCandidates items = prs.map (fun p => Syntax.Item.fnItem p.1) ∧
        entryCandidates items' = prs.map (fun p => Syntax.Item.fnItem p.2) ∧
        (∀ p ∈ prs, signedFn [] ctx fuel p.1 = .ok p.2)
  | [], items', hs => by
      simp only [signedItems] at hs
      cases hs
      exact ⟨[], rfl, rfl, by simp⟩
  | it :: rest, items', hs => by
      simp only [signedItems] at hs
      cases hsi : signedItem ctx fuel it with
      | error e => simp [bindE, hsi] at hs
      | ok it' =>
          simp only [bindE, hsi] at hs
          cases hsr : signedItems ctx fuel rest with
          | error e => simp [bindE, hsr] at hs
          | ok rest' =>
              simp only [bindE, hsr] at hs
              cases hs
              obtain ⟨prs, hc, hc', hp⟩ := entryCandidates_signedItems ctx fuel rest rest' hsr
              simp only [entryCandidates] at hc hc'
              cases it with
              | fnItem f =>
                  cases f with
                  | mk nm ps rt body pub inl ext cc sp =>
                      simp only [signedItem] at hsi
                      cases hf : signedFn [] ctx fuel (.mk nm ps rt body pub inl ext cc sp) with
                      | error e => simp [bindE, hf] at hsi
                      | ok f' =>
                          simp only [bindE, hf] at hsi
                          cases hsi
                          obtain ⟨ps', body', hshape, hmap, hbody⟩ :=
                            signedFn_facts [] ctx fuel _ f' hf nm ps rt body pub inl ext cc sp rfl
                          subst hshape
                          cases ext
                          · cases body with
                            | none =>
                                cases body' with
                                | some b' => simp at hbody
                                | none =>
                                    refine ⟨prs, ?_, ?_, hp⟩
                                    · rw [entryCandidates, List.filterMap_cons,
                                        entryCandidate?_fnItem_none]
                                      exact hc
                                    · rw [entryCandidates, List.filterMap_cons,
                                        entryCandidate?_fnItem_none]
                                      exact hc'
                            | some b =>
                                cases body' with
                                | none => simp at hbody
                                | some b' =>
                                    refine ⟨(.mk nm ps rt (some b) pub inl false cc sp,
                                      .mk nm ps' (signedTy rt) (some b') pub inl false cc sp) :: prs,
                                      ?_, ?_, ?_⟩
                                    · rw [entryCandidates, List.filterMap_cons,
                                        entryCandidate?_fnItem_some]
                                      rw [hc]
                                      rfl
                                    · rw [entryCandidates, List.filterMap_cons,
                                        entryCandidate?_fnItem_some]
                                      rw [hc']
                                      rfl
                                    · intro q hq
                                      rcases List.mem_cons.mp hq with rfl | hq
                                      · exact hf
                                      · exact hp q hq
                          · cases body with
                            | none =>
                                refine ⟨prs, ?_, ?_, hp⟩
                                · rw [entryCandidates, List.filterMap_cons,
                                    entryCandidate?_fnItem_extern]
                                  exact hc
                                · rw [entryCandidates, List.filterMap_cons,
                                    entryCandidate?_fnItem_extern]
                                  exact hc'
                            | some b =>
                                refine ⟨prs, ?_, ?_, hp⟩
                                · rw [entryCandidates, List.filterMap_cons,
                                    entryCandidate?_fnItem_extern]
                                  exact hc
                                · rw [entryCandidates, List.filterMap_cons,
                                    entryCandidate?_fnItem_extern]
                                  exact hc'
              | constDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          refine ⟨prs, ?_, ?_, hp⟩
                          · rw [entryCandidates, List.filterMap_cons, entryCandidate?_constDecl]
                            exact hc
                          · rw [entryCandidates, List.filterMap_cons, entryCandidate?_constDecl]
                            exact hc'
              | varDecl sp2 isPub nm2 tyOpt init =>
                  simp only [signedItem] at hsi
                  cases hty : signedTyOpt tyOpt with
                  | error e => simp [bindE, hty] at hsi
                  | ok ty' =>
                      simp only [bindE, hty] at hsi
                      cases hex : signedExpr [] ctx fuel (tyOpt.bind syntacticAty?) init with
                      | error e => simp [bindE, hex] at hsi
                      | ok init' =>
                          simp only [bindE, hex] at hsi
                          cases hsi
                          refine ⟨prs, ?_, ?_, hp⟩
                          · rw [entryCandidates, List.filterMap_cons, entryCandidate?_varDecl]
                            exact hc
                          · rw [entryCandidates, List.filterMap_cons, entryCandidate?_varDecl]
                            exact hc'
              | comptimeBlock sp2 b =>
                  simp only [signedItem] at hsi
                  cases hb : signedBlock [] ctx fuel none b with
                  | error e => simp [bindE, hb] at hsi
                  | ok b' =>
                      simp only [bindE, hb] at hsi
                      cases hsi
                      refine ⟨prs, ?_, ?_, hp⟩
                      · rw [entryCandidates, List.filterMap_cons, entryCandidate?_comptimeBlock]
                        exact hc
                      · rw [entryCandidates, List.filterMap_cons, entryCandidate?_comptimeBlock]
                        exact hc'
              | errorSetDecl sp2 isPub nm2 parts =>
                  simp only [signedItem] at hsi
                  cases hsi
                  refine ⟨prs, ?_, ?_, hp⟩
                  · rw [entryCandidates, List.filterMap_cons, entryCandidate?_errorSetDecl]
                    exact hc
                  · rw [entryCandidates, List.filterMap_cons, entryCandidate?_errorSetDecl]
                    exact hc'

private theorem getLast?_eq_none_iff {α : Type} : ∀ (l : List α), l.getLast? = none ↔ l = []
  | [] => by simp [List.getLast?]
  | a :: l => by simp [List.getLast?]

private theorem getLast?_map_of_getLast? {α β : Type} (g : α → β) :
    ∀ (l : List α) (a : α), l.getLast? = some a → (l.map g).getLast? = some (g a)
  | [], a, h => by simp [List.getLast?] at h
  | [x], a, h => by
      simp only [List.getLast?, List.map_cons, List.map_nil] at h ⊢
      cases h
      rfl
  | x :: y :: l, a, h => by
      change (y :: l).getLast? = some a at h
      change (List.map g (y :: l)).getLast? = some (g a)
      exact getLast?_map_of_getLast? g (y :: l) a h

private theorem getLast?_mem {α : Type} {l : List α} {a : α} (h : l.getLast? = some a) : a ∈ l := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

private theorem lastEntryItem?_signedItems_none (ctx : List (String × List Aty × Aty)) (fuel : Nat) :
    ∀ (items items' : List Syntax.Item),
      signedItems ctx fuel items = .ok items' →
      lastEntryItem? items = none → lastEntryItem? items' = none := by
  intro items items' hs hnone
  obtain ⟨prs, hc, hc', hp⟩ := entryCandidates_signedItems ctx fuel items items' hs
  have hprs : prs = [] := by
    have hnil : prs.map (fun p => Syntax.Item.fnItem p.1) = [] := by
      rw [← getLast?_eq_none_iff]
      simpa [lastEntryItem?, hc] using hnone
    exact List.map_eq_nil_iff.mp hnil
  subst hprs
  simpa [lastEntryItem?, hc']

private theorem lastEntryItem?_signedItems_some (ctx : List (String × List Aty × Aty)) (fuel : Nat) :
    ∀ (items items' : List Syntax.Item),
      signedItems ctx fuel items = .ok items' →
      ∀ (f : Syntax.FnDecl), lastEntryItem? items = some (.fnItem f) →
        ∃ f', lastEntryItem? items' = some (.fnItem f') ∧ signedFn [] ctx fuel f = .ok f' := by
  intro items items' hs f hlast
  obtain ⟨prs, hc, hc', hp⟩ := entryCandidates_signedItems ctx fuel items items' hs
  rw [lastEntryItem?, hc] at hlast
  obtain ⟨p, hpLast, hpf⟩ := getLast?_map (fun p => Syntax.Item.fnItem p.1) prs (.fnItem f) hlast
  have h1 : p.1 = f := by injection hpf
  refine ⟨p.2, ?_, ?_⟩
  · rw [lastEntryItem?, hc']
    exact getLast?_map_of_getLast? (fun p => Syntax.Item.fnItem p.2) prs p hpLast
  · rw [← h1]
    exact hp p (getLast?_mem hpLast)


open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt

private theorem lastEntryItem?_isFnItem {items : List Syntax.Item} {it : Syntax.Item}
    (h : lastEntryItem? items = some it) : ∃ f, it = .fnItem f := by
  have hmem : it ∈ entryCandidates items := by
    unfold lastEntryItem? at h
    exact getLast?_mem h
  clear h
  induction items with
  | nil => simp [entryCandidates] at hmem
  | cons x xs ih =>
      simp only [entryCandidates, List.filterMap_cons] at hmem
      split at hmem
      · exact ih hmem
      · rename_i y hy
        rcases List.mem_cons.mp hmem with rfl | hmem
        · cases x with
          | fnItem f =>
              cases f with
              | mk nm ps rt body pub inl ext cc sp =>
                  cases body with
                  | none => simp [entryCandidate?] at hy
                  | some b =>
                      cases ext
                      · simp only [entryCandidate?] at hy
                        cases hy
                        exact ⟨_, rfl⟩
                      · simp [entryCandidate?] at hy
          | constDecl sp isPub nm ty init => simp [entryCandidate?] at hy
          | varDecl sp isPub nm ty init => simp [entryCandidate?] at hy
          | comptimeBlock sp b => simp [entryCandidate?] at hy
          | errorSetDecl sp isPub nm parts => simp [entryCandidate?] at hy
        · exact ih hmem

end Zjson.JsonSurface.DenoteSigned

namespace Zjson.JsonSurface.DenoteSigned
open Zjson.JsonSurface.DenoteKernel
open Zjson.JsonSurface.DenoteExt


theorem signedExterns_erase {m : Syntax.Module} {d : SignedDenotation}
    (h : denoteSigned m = .ok d) :
    d.signedExterns.map (mapExtern eraseSignedAty) = d.kernel.externs := by
  unfold denoteSigned at h
  cases hm : signedModule m with
  | error e => simp [hm] at h
  | ok m' =>
      cases hk : DenoteKernel.denoteKernel m' with
      | error e => simp [hm, hk] at h
      | ok k =>
          simp only [hm, hk, Except.ok.injEq] at h
          subst h
          unfold signedModule at hm
          split at hm
          · cases hm
          · rename_i hshadow
            split at hm
            · cases hm
            · rename_i items hsigned
              simp only [Except.ok.injEq] at hm
              unfold DenoteKernel.denoteKernel at hk
              split at hk
              · cases hk
              · rename_i x items0 externs sigs layouts0 hpre
                split at hk
                · cases hk
                · rename_i den hden
                  simp only [Except.ok.injEq] at hk
                  subst hk
                  obtain ⟨hscanE, hscanF⟩ := denoteKernelPre_parts hpre
                  have hmitems : m'.items.toList = items := by rw [← hm]
                  have hlayouts2 : layoutNames items = layoutNames m.items.toList :=
                    layoutNames_signedItems (signedCallCtx m) m.span.stop m.items.toList items hsigned
                  have hlay := shadowLayoutSpan?_none_hlay m.items.toList hshadow
                  rw [hmitems, hlayouts2] at hscanE
                  obtain ⟨es, hes⟩ := scanKernelExterns_signedItems_converse
                    (layoutNames m.items.toList) hlay (signedCallCtx m) m.span.stop
                    m.items.toList items externs hsigned hscanE
                  have hfwd := scanKernelExterns_signedItems (layoutNames m.items.toList) hlay
                    (signedCallCtx m) m.span.stop m.items.toList items es hsigned hes
                  rw [hscanE] at hfwd
                  simp only [Except.ok.injEq] at hfwd
                  change List.map (mapExtern eraseSignedAty) (signedExternsOf m) = externs
                  rw [show signedExternsOf m = es from by simp [signedExternsOf, hes]]
                  exact hfwd.symm

theorem signedEntry_erases {m : Syntax.Module} {d : SignedDenotation}
    (h : denoteSigned m = .ok d) :
    d.signedEntry.map (mapSig eraseSignedAty) = d.kernel.entrySig := by
  unfold denoteSigned at h
  cases hm : signedModule m with
  | error e => simp [hm] at h
  | ok m' =>
      cases hk : DenoteKernel.denoteKernel m' with
      | error e => simp [hm, hk] at h
      | ok k =>
          simp only [hm, hk, Except.ok.injEq] at h
          subst h
          unfold signedModule at hm
          split at hm
          · cases hm
          · rename_i hshadow
            split at hm
            · cases hm
            · rename_i items hsigned
              simp only [Except.ok.injEq] at hm
              unfold DenoteKernel.denoteKernel at hk
              split at hk
              · cases hk
              · rename_i x items0 externs sigs layouts0 hpre
                split at hk
                · cases hk
                · rename_i den hden
                  simp only [Except.ok.injEq] at hk
                  subst hk
                  obtain ⟨hscanE, hscanF⟩ := denoteKernelPre_parts hpre
                  have hmitems : m'.items.toList = items := by rw [← hm]
                  have hlayouts2 : layoutNames items = layoutNames m.items.toList :=
                    layoutNames_signedItems (signedCallCtx m) m.span.stop m.items.toList items hsigned
                  have hlay := shadowLayoutSpan?_none_hlay m.items.toList hshadow
                  rw [hmitems, hlayouts2] at hscanF
                  obtain ⟨entries, hcand, hsigs, hprop⟩ :=
                    scanKernelFunctions_candidates (layoutNames m.items.toList) externs m'.span.stop
                      items [] sigs hscanF
                  change Option.map (mapSig eraseSignedAty) (signedEntryOf m) =
                    Option.map (fun s => s.1) (sigs.getLast?)
                  rw [signedEntryOf_eq]
                  cases hlast : lastEntryItem? m.items.toList with
                  | none =>
                      have hnone' : lastEntryItem? items = none :=
                        lastEntryItem?_signedItems_none (signedCallCtx m) m.span.stop
                          m.items.toList items hsigned hlast
                      have hempty : entryCandidates items = [] :=
                        (getLast?_eq_none_iff (entryCandidates items)).mp hnone'
                      have hentries : entries = [] := by
                        apply List.map_eq_nil_iff.mp
                        rw [hcand, hempty]
                      subst hentries
                      rw [hsigs]
                      simp
                  | some it =>
                      obtain ⟨f, rfl⟩ := lastEntryItem?_isFnItem hlast
                      obtain ⟨f', hlast', hsf⟩ :=
                        lastEntryItem?_signedItems_some (signedCallCtx m) m.span.stop
                          m.items.toList items hsigned f hlast
                      have hcandLast : (entries.map (fun e => Syntax.Item.fnItem e.fn)).getLast? =
                          some (.fnItem f') := by
                        rw [hcand]; exact hlast'
                      obtain ⟨e, heLast, hef⟩ :=
                        getLast?_map (fun e => Syntax.Item.fnItem e.fn) entries (.fnItem f') hcandLast
                      have hefn : e.fn = f' := by injection hef
                      have hsigLast : sigs.getLast? = some (e.sig, e.cps) := by
                        rw [hsigs]
                        exact getLast?_map_of_getLast? (fun e => (e.sig, e.cps)) entries e heLast
                      obtain ⟨kctx, kenv, hkentry⟩ := hprop e (getLast?_mem heLast)
                      rw [hefn] at hkentry
                      have hspan : m'.span = m.span := by rw [← hm]
                      have hsf' : signedFn [] (signedCallCtx m) m'.span.stop f = .ok f' := by
                        rw [hspan]; exact hsf
                      obtain ⟨s0, hs0, hmap0⟩ :=
                        signedFnSig?_kernelSig (layoutNames m.items.toList) hlay [] (signedCallCtx m)
                          m'.span.stop f f' hsf' kctx e.sig e.cps kenv hkentry
                      show Option.map (mapSig eraseSignedAty)
                          (signedFnSig? (layoutNames m.items.toList) f) =
                        Option.map (fun s => s.1) (sigs.getLast?)
                      rw [hs0]
                      rw [hsigLast]
                      change some (mapSig eraseSignedAty s0) = some e.sig
                      rw [hmap0]

theorem kernelEntrySig_not_cInt {m : Syntax.Module} {d : SignedDenotation}
    (h : denoteSigned m = .ok d) :
    ∀ s, d.kernel.entrySig = some s →
      (∀ a ∈ s.params, a ≠ Aty.cInt) ∧ s.ret ≠ Aty.cInt := by
  intro s hs
  have he := signedEntry_erases h
  rw [hs] at he
  cases hse : d.signedEntry with
  | none => simp [hse] at he
  | some s0 =>
      simp only [hse, Option.map] at he
      cases he
      constructor
      · intro a ha
        simp only [mapSig] at ha
        rcases List.mem_map.mp ha with ⟨a0, _, ha0⟩
        rw [← ha0]
        cases a0 <;> simp [eraseSignedAty]
      · simp only [mapSig]
        cases s0.ret <;> simp [eraseSignedAty]

theorem kernelExterns_not_cInt {m : Syntax.Module} {d : SignedDenotation}
    (h : denoteSigned m = .ok d) :
    ∀ e ∈ d.kernel.externs, (∀ a ∈ e.params, a ≠ Aty.cInt) ∧ e.ret ≠ Aty.cInt := by
  intro e he
  have herase := signedExterns_erase h
  rw [← herase] at he
  rcases List.mem_map.mp he with ⟨e0, _, rfl⟩
  constructor
  · intro a ha
    simp only [mapExtern] at ha
    rcases List.mem_map.mp ha with ⟨a0, _, ha0⟩
    rw [← ha0]
    cases a0 <;> simp [eraseSignedAty]
  · simp only [mapExtern]
    cases e0.ret <;> simp [eraseSignedAty]


end Zjson.JsonSurface.DenoteSigned
