/-
The signed-comparison expansion at three levels, and its evaluation.

A signed ordering on `c_int` operands is a surface expression over the erased
`u32` operands: the sign test `x >= 2^31` at `u32`, combined with Boolean
`!`, `&&`, `||`, `==` and the unsigned ordering. `signedCmpSyn` is the surface
syntax the rewriter inserts, `signedCmpS` the resolved surface form, and
`signedCmpE` the extended core form; `toEExpr` maps the last two, and
`evalE_signedCmp` states that the core expansion evaluates to the signed
comparison's Bool whenever the two operands evaluate to `u32` patterns.

The operand subterms are wrapped in `@as(u32, ·)` at the operand's own span,
so each occurrence resolves at `u32` regardless of its own shape and the
wrapper adds no coercion when the operand already has `u32`.
-/

import Zjson.JsonSurface.DenoteSigned.Order
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.JsonSurface.DenoteExt.Resolve
import Zjson.JsonSurface.DenoteExt.IR
import Zjson.JsonSurface.Syntax.Ast

namespace Zjson.JsonSurface.DenoteSigned

open Zjson.Core (CmpOp)
open Zjson.JsonSurface.DenoteExt
open Zjson.Semantics.Model

/-! ## The three expansion shapes -/

/-- The `@as(u32, ·)` wrapper at the operand's own span. -/
def signedWrap (sp : Zjson.Surface.Span) (x : Syntax.Expr) : Syntax.Expr :=
  .builtin (Syntax.Expr.span x) .asCast (.asArg (.prim sp "u32") x)

/-- The sign test `wrap x >= 2^31`, the building block of every ordering
expansion. -/
def signedSignTest (sp : Zjson.Surface.Span) (x : Syntax.Expr) : Syntax.Expr :=
  .bin sp .ge (signedWrap sp x) (.intLit sp 2147483648)

/-- The surface expansion the rewriter emits for a signed comparison. The
operands are wrapped in `@as(u32, ·)` at their own span; the sign constant is
the `u32` literal `2^31`. -/
def signedCmpSyn (sp : Zjson.Surface.Span) (op : CmpOp)
    (a b : Syntax.Expr) : Syntax.Expr :=
  let u32Ty : Syntax.Ty := .prim sp "u32"
  let wa : Syntax.Expr := .builtin (Syntax.Expr.span a) .asCast (.asArg u32Ty a)
  let wb : Syntax.Expr := .builtin (Syntax.Expr.span b) .asCast (.asArg u32Ty b)
  let k : Syntax.Expr := .intLit sp 2147483648
  let sa : Syntax.Expr := .bin sp .ge wa k
  let sb : Syntax.Expr := .bin sp .ge wb k
  let sameSign : Syntax.Expr := .bin sp .eq sa sb
  match op with
  | .eq => .bin sp .eq wa wb
  | .ne => .bin sp .ne wa wb
  | .lt =>
      .bin sp .orOp (.bin sp .andOp sa (.unary sp .not sb))
        (.bin sp .andOp sameSign (.bin sp .lt wa wb))
  | .le =>
      .bin sp .orOp (.bin sp .andOp sa (.unary sp .not sb))
        (.bin sp .andOp sameSign (.bin sp .le wa wb))
  | .gt =>
      .bin sp .orOp (.bin sp .andOp (.unary sp .not sa) sb)
        (.bin sp .andOp sameSign (.bin sp .gt wa wb))
  | .ge =>
      .bin sp .orOp (.bin sp .andOp (.unary sp .not sa) sb)
        (.bin sp .andOp sameSign (.bin sp .ge wa wb))

/-- The resolved surface form of the expansion. -/
def signedCmpS (sp : Zjson.Surface.Span) (op : CmpOp) (a b : SExpr) : SExpr :=
  let k : SExpr := .u32Lit sp signConst
  let sa : SExpr := .cmp sp .ge a k
  let sb : SExpr := .cmp sp .ge b k
  let sameSign : SExpr := .cmp sp .eq sa sb
  match op with
  | .eq => .cmp sp .eq a b
  | .ne => .cmp sp .ne a b
  | .lt => .orE sp (.andE sp sa (.notE sp sb)) (.andE sp sameSign (.cmp sp .lt a b))
  | .le => .orE sp (.andE sp sa (.notE sp sb)) (.andE sp sameSign (.cmp sp .le a b))
  | .gt => .orE sp (.andE sp (.notE sp sa) sb) (.andE sp sameSign (.cmp sp .gt a b))
  | .ge => .orE sp (.andE sp (.notE sp sa) sb) (.andE sp sameSign (.cmp sp .ge a b))

/-- The extended core form of the expansion. -/
def signedCmpE (sp : Zjson.Core.Span) (op : CmpOp) (a b : EExpr) : EExpr :=
  let k : EExpr := .u32Lit sp signConst
  let sa : EExpr := .cmp sp .ge a k
  let sb : EExpr := .cmp sp .ge b k
  let sameSign : EExpr := .cmp sp .eq sa sb
  match op with
  | .eq => .cmp sp .eq a b
  | .ne => .cmp sp .ne a b
  | .lt => .orE sp (.andE sp sa (.notE sp sb)) (.andE sp sameSign (.cmp sp .lt a b))
  | .le => .orE sp (.andE sp sa (.notE sp sb)) (.andE sp sameSign (.cmp sp .le a b))
  | .gt => .orE sp (.andE sp (.notE sp sa) sb) (.andE sp sameSign (.cmp sp .gt a b))
  | .ge => .orE sp (.andE sp (.notE sp sa) sb) (.andE sp sameSign (.cmp sp .ge a b))

/-- The resolved surface expansion translates to the core expansion. -/
theorem toEExpr_signedCmpS (sp : Zjson.Surface.Span) (op : CmpOp) (a b : SExpr) :
    toEExpr (signedCmpS sp op a b) =
      signedCmpE (toCoreSpan sp) op (toEExpr a) (toEExpr b) := by
  cases op <;> simp [signedCmpS, signedCmpE, toEExpr, toCoreSpan]

/-! ## Evaluation lemmas for the expansion's nodes -/

/-- The sign test `x >= 2^31` evaluates to the sign bit of the pattern. -/
theorem evalE_signTest (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a : EExpr) (ua : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua))) :
    evalE l h (.cmp sp .ge a (.u32Lit sp signConst)) =
      .ok (.scalar (.bool (signBit ua))) := by
  simp [evalE, lift2, cmp?, cmpNat, EValue.toNat?, signBit, signConst, ha]

/-- Boolean conjunction of two evaluated operands. -/
theorem evalE_and (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {b1 b2 : Bool}
    (ha : evalE l h a = .ok (.scalar (.bool b1)))
    (hb : evalE l h b = .ok (.scalar (.bool b2))) :
    evalE l h (.andE sp a b) = .ok (.scalar (.bool (b1 && b2))) := by
  cases b1 <;> cases b2 <;> simp [evalE, ha, hb]

/-- Boolean disjunction of two evaluated operands. -/
theorem evalE_or (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {b1 b2 : Bool}
    (ha : evalE l h a = .ok (.scalar (.bool b1)))
    (hb : evalE l h b = .ok (.scalar (.bool b2))) :
    evalE l h (.orE sp a b) = .ok (.scalar (.bool (b1 || b2))) := by
  cases b1 <;> cases b2 <;> simp [evalE, ha, hb]

/-- Boolean negation of an evaluated operand. -/
theorem evalE_not (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a : EExpr} {b1 : Bool}
    (ha : evalE l h a = .ok (.scalar (.bool b1))) :
    evalE l h (.notE sp a) = .ok (.scalar (.bool (!b1))) := by
  cases b1 <;> simp [evalE, ha]

/-- The unsigned `<` on two evaluated `u32` operands. -/
theorem evalE_cmp_lt (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {ua ub : UInt32}
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (.cmp sp .lt a b) = .ok (.scalar (.bool (decide (ua.toNat < ub.toNat)))) := by
  simp [evalE, lift2, cmp?, cmpNat, EValue.toNat?, ha, hb]

/-- The unsigned `<=` on two evaluated `u32` operands. -/
theorem evalE_cmp_le (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {ua ub : UInt32}
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (.cmp sp .le a b) = .ok (.scalar (.bool (decide (ua.toNat ≤ ub.toNat)))) := by
  simp [evalE, lift2, cmp?, cmpNat, EValue.toNat?, ha, hb]

/-- The unsigned `>` on two evaluated `u32` operands. -/
theorem evalE_cmp_gt (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {ua ub : UInt32}
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (.cmp sp .gt a b) = .ok (.scalar (.bool (decide (ub.toNat < ua.toNat)))) := by
  simp [evalE, lift2, cmp?, cmpNat, EValue.toNat?, ha, hb]

/-- The unsigned `>=` on two evaluated `u32` operands. -/
theorem evalE_cmp_ge (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {ua ub : UInt32}
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (.cmp sp .ge a b) = .ok (.scalar (.bool (decide (ub.toNat ≤ ua.toNat)))) := by
  simp [evalE, lift2, cmp?, cmpNat, EValue.toNat?, ha, hb]

/-- Equality of two evaluated operands. -/
theorem evalE_cmp_eq (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {x y : EValue}
    (ha : evalE l h a = .ok x) (hb : evalE l h b = .ok y) :
    evalE l h (.cmp sp .eq a b) = .ok (.scalar (.bool (decide (x = y)))) := by
  simp [evalE, lift2, cmp?, ha, hb]

/-- Inequality of two evaluated operands. -/
theorem evalE_cmp_ne (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    {a b : EExpr} {x y : EValue}
    (ha : evalE l h a = .ok x) (hb : evalE l h b = .ok y) :
    evalE l h (.cmp sp .ne a b) = .ok (.scalar (.bool (decide (x ≠ y)))) := by
  simp [evalE, lift2, cmp?, ha, hb]

/-- The scalar-Bool equality decision is the Bool comparison. -/
theorem decide_scalar_bool (b1 b2 : Bool) :
    decide (EValue.scalar (.bool b1) = EValue.scalar (.bool b2)) = (b1 == b2) := by
  cases b1 <;> cases b2 <;> rfl

/-- The Bool equality decision is the Bool comparison. -/
theorem decide_bool_eq_beq (b1 b2 : Bool) : decide (b1 = b2) = (b1 == b2) := by
  cases b1 <;> cases b2 <;> rfl

/-- The scalar-`u32` equality decision is pattern equality. -/
theorem decide_scalar_u32 (a b : UInt32) :
    decide (EValue.scalar (.u32 a) = EValue.scalar (.u32 b)) = decide (a = b) := by
  rw [decide_eq_decide]
  constructor
  · intro h; cases h; rfl
  · intro h; rw [h]

/-- The scalar-`u32` inequality decision is pattern inequality. -/
theorem decide_scalar_u32_ne (a b : UInt32) :
    decide (EValue.scalar (.u32 a) ≠ EValue.scalar (.u32 b)) = decide (a ≠ b) := by
  rw [decide_eq_decide]
  constructor
  · intro h e; exact h (by rw [e])
  · intro h e; exact h (by cases e; rfl)

/-! ## The expansion evaluates to the signed comparison -/

/-- The expansion at `<` evaluates to the signed `<`. -/
theorem evalE_signedCmp_lt (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp .lt a b) = .ok (.scalar (.bool (sLtEnc ua ub))) := by
  have hsA := evalE_signTest l h sp a ua ha
  have hsB := evalE_signTest l h sp b ub hb
  have hnotB := evalE_not l h sp hsB
  have hand1 := evalE_and l h sp hsA hnotB
  have heq := evalE_cmp_eq l h sp hsA hsB
  have hlt := evalE_cmp_lt l h sp ha hb
  have hand2 := evalE_and l h sp heq hlt
  have hor := evalE_or l h sp hand1 hand2
  simpa [signedCmpE, sLtEnc, decide_scalar_bool, decide_bool_eq_beq] using hor

/-- The expansion at `<=` evaluates to the signed `<=`. -/
theorem evalE_signedCmp_le (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp .le a b) = .ok (.scalar (.bool (sLeEnc ua ub))) := by
  have hsA := evalE_signTest l h sp a ua ha
  have hsB := evalE_signTest l h sp b ub hb
  have hnotB := evalE_not l h sp hsB
  have hand1 := evalE_and l h sp hsA hnotB
  have heq := evalE_cmp_eq l h sp hsA hsB
  have hle := evalE_cmp_le l h sp ha hb
  have hand2 := evalE_and l h sp heq hle
  have hor := evalE_or l h sp hand1 hand2
  simpa [signedCmpE, sLeEnc, decide_scalar_bool, decide_bool_eq_beq] using hor

/-- The expansion at `>` evaluates to the signed `>`. -/
theorem evalE_signedCmp_gt (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp .gt a b) = .ok (.scalar (.bool (sGtEnc ua ub))) := by
  have hsA := evalE_signTest l h sp a ua ha
  have hsB := evalE_signTest l h sp b ub hb
  have hnotA := evalE_not l h sp hsA
  have hand1 := evalE_and l h sp hnotA hsB
  have heq := evalE_cmp_eq l h sp hsA hsB
  have hgt := evalE_cmp_gt l h sp ha hb
  have hand2 := evalE_and l h sp heq hgt
  have hor := evalE_or l h sp hand1 hand2
  simpa [signedCmpE, sGtEnc, decide_scalar_bool, decide_bool_eq_beq] using hor

/-- The expansion at `>=` evaluates to the signed `>=`. -/
theorem evalE_signedCmp_ge (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp .ge a b) = .ok (.scalar (.bool (sGeEnc ua ub))) := by
  have hsA := evalE_signTest l h sp a ua ha
  have hsB := evalE_signTest l h sp b ub hb
  have hnotA := evalE_not l h sp hsA
  have hand1 := evalE_and l h sp hnotA hsB
  have heq := evalE_cmp_eq l h sp hsA hsB
  have hge := evalE_cmp_ge l h sp ha hb
  have hand2 := evalE_and l h sp heq hge
  have hor := evalE_or l h sp hand1 hand2
  simpa [signedCmpE, sGeEnc, decide_scalar_bool, decide_bool_eq_beq] using hor

/-- The expansion at `==` evaluates to pattern equality. -/
theorem evalE_signedCmp_eq (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp .eq a b) = .ok (.scalar (.bool (sCmp .eq ua ub))) := by
  have heq := evalE_cmp_eq l h sp (x := EValue.scalar (.u32 ua))
    (y := EValue.scalar (.u32 ub)) ha hb
  simpa [signedCmpE, sCmp, decide_scalar_u32] using heq

/-- The expansion at `!=` evaluates to pattern inequality. -/
theorem evalE_signedCmp_ne (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp .ne a b) = .ok (.scalar (.bool (sCmp .ne ua ub))) := by
  have heq := evalE_cmp_ne l h sp (x := EValue.scalar (.u32 ua))
    (y := EValue.scalar (.u32 ub)) ha hb
  simpa [signedCmpE, sCmp, decide_scalar_u32_ne] using heq

/-- The core expansion evaluates to the signed comparison's Bool on `u32`
operands. -/
theorem evalE_signedCmp (l : EEnv) (h : Heap) (sp : Zjson.Core.Span)
    (op : CmpOp) (a b : EExpr) (ua ub : UInt32)
    (ha : evalE l h a = .ok (.scalar (.u32 ua)))
    (hb : evalE l h b = .ok (.scalar (.u32 ub))) :
    evalE l h (signedCmpE sp op a b) = .ok (.scalar (.bool (sCmp op ua ub))) := by
  cases op
  · exact evalE_signedCmp_eq l h sp a b ua ub ha hb
  · exact evalE_signedCmp_ne l h sp a b ua ub ha hb
  · exact evalE_signedCmp_lt l h sp a b ua ub ha hb
  · exact evalE_signedCmp_le l h sp a b ua ub ha hb
  · exact evalE_signedCmp_gt l h sp a b ua ub ha hb
  · exact evalE_signedCmp_ge l h sp a b ua ub ha hb

/-! ## Site irrelevance of expression resolution -/

theorem resolveExpr_site_irrelevant (expected : Option Zjson.Core.Ty)
    (e : Syntax.Expr) (st : RCtx) (s1 s2 : Option Zjson.Surface.Span) (e' : SExpr) (st' : RCtx)
    (hsite : s1.getD (Syntax.Expr.span e) = s2.getD (Syntax.Expr.span e))
    (h1 : resolveExpr expected s1 e st = .ok (e', st')) :
    resolveExpr expected s2 e st = .ok (e', st') := by
  cases e with
  | intLit sp v => simp only [resolveExpr] at h1 ⊢; exact h1
  | charLit sp t => simp only [resolveExpr] at h1 ⊢; exact h1
  | stringLit sp t => simp only [resolveExpr] at h1 ⊢; exact h1
  | boolLit sp bl =>
      cases expected with
      | none => simp only [resolveExpr] at h1 ⊢; exact h1
      | some T =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr, siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
  | nullLit sp => simp only [resolveExpr] at h1 ⊢; exact h1
  | undefinedLit sp => simp only [resolveExpr] at h1 ⊢; exact h1
  | ident sp name =>
      cases expected with
      | none => simp only [resolveExpr] at h1 ⊢; exact h1
      | some T =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr, siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
  | field sp r n => simp only [resolveExpr] at h1 ⊢; exact h1
  | deref sp x => simp only [resolveExpr] at h1 ⊢; exact h1
  | index sp s idx =>
      cases expected with
      | none => simp only [resolveExpr] at h1 ⊢; exact h1
      | some T =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr, siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
  | range sp base lo hi =>
      cases expected with
      | none => simp only [resolveExpr] at h1 ⊢; exact h1
      | some T =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr, siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
  | call sp c args => simp only [resolveExpr] at h1 ⊢; exact h1
  | builtin sp b args =>
      cases b <;> cases args <;>
        (simp only [resolveExpr] at h1 ⊢; exact h1)
  | structLit sp n f => simp only [resolveExpr] at h1 ⊢; exact h1
  | anonStruct sp isE items => simp only [resolveExpr] at h1 ⊢; exact h1
  | unary sp op x =>
      cases op with
      | addrOf => simp only [resolveExpr] at h1 ⊢; exact h1
      | deref => simp only [resolveExpr] at h1 ⊢; exact h1
      | neg => simp only [resolveExpr] at h1 ⊢; exact h1
      | bitNot => simp only [resolveExpr] at h1 ⊢; exact h1
      | not =>
          cases expected with
          | none => simp only [resolveExpr] at h1 ⊢; exact h1
          | some T =>
              have hsite' : s1.getD sp = s2.getD sp := hsite
              simp only [resolveExpr, siteSpanS] at h1 ⊢
              simp only [hsite'] at h1
              exact h1
  | bin sp op a b =>
      cases op with
      | andOp =>
          cases expected with
          | none => simp only [resolveExpr] at h1 ⊢; exact h1
          | some T =>
              have hsite' : s1.getD sp = s2.getD sp := hsite
              simp only [resolveExpr, siteSpanS] at h1 ⊢
              simp only [hsite'] at h1
              exact h1
      | orOp =>
          cases expected with
          | none => simp only [resolveExpr] at h1 ⊢; exact h1
          | some T =>
              have hsite' : s1.getD sp = s2.getD sp := hsite
              simp only [resolveExpr, siteSpanS] at h1 ⊢
              simp only [hsite'] at h1
              exact h1
      | bitOr =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [bitBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | bitAnd => simp only [resolveExpr] at h1 ⊢; exact h1
      | shl =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [bitBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | shr => simp only [resolveExpr] at h1 ⊢; exact h1
      | mul => simp only [resolveExpr] at h1 ⊢; exact h1
      | addWrap => simp only [resolveExpr] at h1 ⊢; exact h1
      | subWrap => simp only [resolveExpr] at h1 ⊢; exact h1
      | mulWrap => simp only [resolveExpr] at h1 ⊢; exact h1
      | add =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [numericBinFromX.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | sub =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [numericBinFromX.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | eq =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | ne =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | lt =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | le =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | gt =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
      | ge =>
          have hsite' : s1.getD sp = s2.getD sp := hsite
          simp only [resolveExpr] at h1 ⊢
          simp only [numericBin.eq_def] at h1 ⊢
          simp only [finishBin.eq_def] at h1 ⊢
          simp only [siteSpanS] at h1 ⊢
          simp only [hsite'] at h1
          exact h1
  | ifExpr sp c t el => simp only [resolveExpr] at h1 ⊢; exact h1
  | comptimeExpr sp x => simp only [resolveExpr] at h1 ⊢; exact h1
  | switchExpr sp scrut arms dflt => simp only [resolveExpr] at h1 ⊢; exact h1
  | retExpr sp v => simp only [resolveExpr] at h1 ⊢; exact h1
  | orelseExpr sp a b => simp only [resolveExpr] at h1 ⊢; exact h1
  | tryExpr sp a => simp only [resolveExpr] at h1 ⊢; exact h1
  | catchBlock sp a n b => simp only [resolveExpr] at h1 ⊢; exact h1
  | catchExpr sp a n b => simp only [resolveExpr] at h1 ⊢; exact h1

/-! ## Resolver correspondence -/

theorem stateT_bind_apply {σ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : StateT σ m α) (f : α → StateT σ m β) (s : σ) :
    (x >>= f) s = (do let p ← x s; f p.1 p.2) :=
  StateT.run_bind x f s

theorem except_ok_bind {ε : Type} {α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem liftExceptD_ok_bind {α β : Type} (a : α) (f : α → RM β) (s : RCtx) :
    ((liftExceptD (Except.ok a)) >>= f) s = f a s := rfl

theorem litSE_signConst (sp : Zjson.Surface.Span) :
    litSE sp (some .u32) 2147483648 = .ok (.u32Lit sp 2147483648) := rfl

theorem resolveExpr_asU32 (sp0 : Zjson.Surface.Span) (a : Syntax.Expr) (s : RCtx) (a' : SExpr)
    (ha : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s)) :
    resolveExpr none none (signedWrap sp0 a) s = .ok (a', s) := by
  simp [signedWrap, resolveExpr, resolveTyE, Zjson.JsonSurface.Denote.resolveTy,
    Zjson.JsonSurface.Denote.toSurfaceTy, Zjson.Elab.elabTy, liftExceptD,
    stateT_bind_apply, bind_pure]
  exact ha

theorem resolveExpr_signTest (sp : Zjson.Surface.Span) (a : Syntax.Expr) (s : RCtx) (a' : SExpr)
    (ha : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s))
    (hta : a'.ty = .u32) :
    resolveExpr none none (signedSignTest sp a) s =
      .ok (.cmp sp .ge a' (.u32Lit sp 2147483648), s) := by
  simp only [signedSignTest, signedWrap, resolveExpr, numericBin.eq_def,
    finishBin.eq_def, isIntLitS,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [resolveExpr_asU32 sp a s a' ha, liftExceptD_ok_bind, except_ok_bind,
    stateT_bind_apply, ha, hta, litSE_signConst, liftExceptD, bind_pure,
    Except.bind, resolveTyE, Zjson.JsonSurface.Denote.resolveTy,
    Zjson.JsonSurface.Denote.toSurfaceTy, Zjson.Elab.elabTy,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar,
    SExpr.ty, beq_iff_eq, decide_eq_true_eq, StateT.run_pure, StateT.pure,
    Pure.pure, pure, Except.pure, beq_self_eq_true, ite_true, ite_false, reduceIte]
  rfl

theorem resolveExpr_and (sp : Zjson.Surface.Span) (x y : Syntax.Expr) (s : RCtx) (x' y' : SExpr)
    (hx : resolveExpr none none x s = .ok (x', s))
    (hy : resolveExpr none none y s = .ok (y', s))
    (htx : x'.ty = .bool) (hty : y'.ty = .bool) :
    resolveExpr none none (.bin sp .andOp x y) s = .ok (.andE sp x' y', s) := by
  simp only [resolveExpr, isIntLitS, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [hx, hy, htx, hty, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte]
  rfl

theorem resolveExpr_or (sp : Zjson.Surface.Span) (x y : Syntax.Expr) (s : RCtx) (x' y' : SExpr)
    (hx : resolveExpr none none x s = .ok (x', s))
    (hy : resolveExpr none none y s = .ok (y', s))
    (htx : x'.ty = .bool) (hty : y'.ty = .bool) :
    resolveExpr none none (.bin sp .orOp x y) s = .ok (.orE sp x' y', s) := by
  simp only [resolveExpr, isIntLitS, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [hx, hy, htx, hty, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte]
  rfl

theorem resolveExpr_not (sp : Zjson.Surface.Span) (x : Syntax.Expr) (s : RCtx) (x' : SExpr)
    (hx : resolveExpr none none x s = .ok (x', s)) (htx : x'.ty = .bool) :
    resolveExpr none none (.unary sp .not x) s = .ok (.notE sp x', s) := by
  simp only [resolveExpr, isIntLitS, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [hx, htx, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte]
  rfl


theorem resolveExpr_cmp_lt (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (.bin sp .lt a b) s = .ok (.cmp sp .lt a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl


theorem resolveExpr_cmp_le (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (.bin sp .le a b) s = .ok (.cmp sp .le a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl


theorem resolveExpr_cmp_gt (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (.bin sp .gt a b) s = .ok (.cmp sp .gt a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl


theorem resolveExpr_cmp_ge (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (.bin sp .ge a b) s = .ok (.cmp sp .ge a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl


theorem resolveExpr_cmp_eq_u32 (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = Zjson.Core.Ty.u32) (htb : b'.ty = Zjson.Core.Ty.u32) :
    resolveExpr none none (.bin sp .eq a b) s = .ok (.cmp sp .eq a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl

theorem resolveExpr_cmp_eq_bool (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = Zjson.Core.Ty.bool) (htb : b'.ty = Zjson.Core.Ty.bool) :
    resolveExpr none none (.bin sp .eq a b) s = .ok (.cmp sp .eq a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl

theorem resolveExpr_cmp_ne_u32 (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = Zjson.Core.Ty.u32) (htb : b'.ty = Zjson.Core.Ty.u32) :
    resolveExpr none none (.bin sp .ne a b) s = .ok (.cmp sp .ne a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl

theorem resolveExpr_cmp_ne_bool (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (hla : isIntLitS a = false) (hlb : isIntLitS b = false)
    (ha : resolveExpr none none a s = .ok (a', s))
    (hb : resolveExpr none none b s = .ok (b', s))
    (hta : a'.ty = Zjson.Core.Ty.bool) (htb : b'.ty = Zjson.Core.Ty.bool) :
    resolveExpr none none (.bin sp .ne a b) s = .ok (.cmp sp .ne a' b', s) := by
  simp only [resolveExpr, numericBin.eq_def, finishBin.eq_def, hla, hlb,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false] at ⊢
  simp [ha, hb, hta, htb, except_ok_bind, stateT_bind_apply, liftExceptD, bind_pure,
    Except.bind, Except.pure, StateT.pure, StateT.run_pure, Pure.pure, pure, SExpr.ty,
    beq_iff_eq, decide_eq_true_eq, beq_self_eq_true, ite_true, ite_false, reduceIte,
    Bool.false_eq_true, Bool.true_eq_false,
    Zjson.Core.Ty.wf, Zjson.Core.Ty.isUnsigned, Zjson.Core.Ty.isScalar]
  rfl

theorem resolveExpr_signedCmpSyn_lt (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp .lt a b) s = .ok (signedCmpS sp .lt a' b', s) := by
  have ha' : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s) :=
    resolveExpr_site_irrelevant (some .u32) a s none (some (Syntax.Expr.span a)) a' s (by rfl) ha
  have hb' : resolveExpr (some .u32) (some (Syntax.Expr.span b)) b s = .ok (b', s) :=
    resolveExpr_site_irrelevant (some .u32) b s none (some (Syntax.Expr.span b)) b' s (by rfl) hb
  have hsa : resolveExpr none none (signedSignTest sp a) s = .ok (((.cmp sp .ge a' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp a s a' ha' hta
  have hsb : resolveExpr none none (signedSignTest sp b) s = .ok (((.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp b s b' hb' htb
  have hnot : resolveExpr none none (.unary sp .not (signedSignTest sp b)) s =
      .ok ((.notE sp (.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_not sp _ s _ hsb rfl
  have hand1 : resolveExpr none none
      (.bin sp .andOp (signedSignTest sp a) (.unary sp .not (signedSignTest sp b))) s =
      .ok (((.andE sp (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.notE sp (.cmp sp .ge b' (.u32Lit sp 2147483648))))), s) :=
    resolveExpr_and sp _ _ s _ _ hsa hnot rfl rfl
  have hcmp : resolveExpr none none (.bin sp .lt (signedWrap sp a) (signedWrap sp b)) s =
      .ok (.cmp sp .lt a' b', s) :=
    resolveExpr_cmp_lt sp _ _ s _ _ rfl rfl
      (resolveExpr_asU32 sp a s a' ha') (resolveExpr_asU32 sp b s b' hb') hta htb
  have heq : resolveExpr none none (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b)) s =
      .ok ((.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_cmp_eq_bool sp _ _ s _ _ rfl rfl hsa hsb rfl rfl
  have hand2 : resolveExpr none none
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .lt (signedWrap sp a) (signedWrap sp b))) s =
      .ok ((.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .lt a' b')), s) :=
    resolveExpr_and sp _ _ s _ _ heq hcmp rfl rfl
  have hor : resolveExpr none none
      (.bin sp .orOp
      (.bin sp .andOp (signedSignTest sp a) (.unary sp .not (signedSignTest sp b)))
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .lt (signedWrap sp a) (signedWrap sp b)))) s =
      .ok ((.orE sp
      (.andE sp (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.notE sp (.cmp sp .ge b' (.u32Lit sp 2147483648))))
      (.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .lt a' b'))), s) :=
    resolveExpr_or sp _ _ s _ _ hand1 hand2 rfl rfl
  simpa [signedCmpSyn, signedCmpS, signedWrap, signedSignTest, signConst] using hor


theorem resolveExpr_signedCmpSyn_le (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp .le a b) s = .ok (signedCmpS sp .le a' b', s) := by
  have ha' : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s) :=
    resolveExpr_site_irrelevant (some .u32) a s none (some (Syntax.Expr.span a)) a' s (by rfl) ha
  have hb' : resolveExpr (some .u32) (some (Syntax.Expr.span b)) b s = .ok (b', s) :=
    resolveExpr_site_irrelevant (some .u32) b s none (some (Syntax.Expr.span b)) b' s (by rfl) hb
  have hsa : resolveExpr none none (signedSignTest sp a) s = .ok (((.cmp sp .ge a' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp a s a' ha' hta
  have hsb : resolveExpr none none (signedSignTest sp b) s = .ok (((.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp b s b' hb' htb
  have hnot : resolveExpr none none (.unary sp .not (signedSignTest sp b)) s =
      .ok ((.notE sp (.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_not sp _ s _ hsb rfl
  have hand1 : resolveExpr none none
      (.bin sp .andOp (signedSignTest sp a) (.unary sp .not (signedSignTest sp b))) s =
      .ok (((.andE sp (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.notE sp (.cmp sp .ge b' (.u32Lit sp 2147483648))))), s) :=
    resolveExpr_and sp _ _ s _ _ hsa hnot rfl rfl
  have hcmp : resolveExpr none none (.bin sp .le (signedWrap sp a) (signedWrap sp b)) s =
      .ok (.cmp sp .le a' b', s) :=
    resolveExpr_cmp_le sp _ _ s _ _ rfl rfl
      (resolveExpr_asU32 sp a s a' ha') (resolveExpr_asU32 sp b s b' hb') hta htb
  have heq : resolveExpr none none (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b)) s =
      .ok ((.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_cmp_eq_bool sp _ _ s _ _ rfl rfl hsa hsb rfl rfl
  have hand2 : resolveExpr none none
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .le (signedWrap sp a) (signedWrap sp b))) s =
      .ok ((.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .le a' b')), s) :=
    resolveExpr_and sp _ _ s _ _ heq hcmp rfl rfl
  have hor : resolveExpr none none
      (.bin sp .orOp
      (.bin sp .andOp (signedSignTest sp a) (.unary sp .not (signedSignTest sp b)))
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .le (signedWrap sp a) (signedWrap sp b)))) s =
      .ok ((.orE sp
      (.andE sp (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.notE sp (.cmp sp .ge b' (.u32Lit sp 2147483648))))
      (.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .le a' b'))), s) :=
    resolveExpr_or sp _ _ s _ _ hand1 hand2 rfl rfl
  simpa [signedCmpSyn, signedCmpS, signedWrap, signedSignTest, signConst] using hor


theorem resolveExpr_signedCmpSyn_gt (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp .gt a b) s = .ok (signedCmpS sp .gt a' b', s) := by
  have ha' : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s) :=
    resolveExpr_site_irrelevant (some .u32) a s none (some (Syntax.Expr.span a)) a' s (by rfl) ha
  have hb' : resolveExpr (some .u32) (some (Syntax.Expr.span b)) b s = .ok (b', s) :=
    resolveExpr_site_irrelevant (some .u32) b s none (some (Syntax.Expr.span b)) b' s (by rfl) hb
  have hsa : resolveExpr none none (signedSignTest sp a) s = .ok (((.cmp sp .ge a' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp a s a' ha' hta
  have hsb : resolveExpr none none (signedSignTest sp b) s = .ok (((.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp b s b' hb' htb
  have hnot : resolveExpr none none (.unary sp .not (signedSignTest sp a)) s =
      .ok ((.notE sp (.cmp sp .ge a' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_not sp _ s _ hsa rfl
  have hand1 : resolveExpr none none
      (.bin sp .andOp (.unary sp .not (signedSignTest sp a)) (signedSignTest sp b)) s =
      .ok (((.andE sp (.notE sp (.cmp sp .ge a' (.u32Lit sp 2147483648))) (.cmp sp .ge b' (.u32Lit sp 2147483648)))), s) :=
    resolveExpr_and sp _ _ s _ _ hnot hsb rfl rfl
  have hcmp : resolveExpr none none (.bin sp .gt (signedWrap sp a) (signedWrap sp b)) s =
      .ok (.cmp sp .gt a' b', s) :=
    resolveExpr_cmp_gt sp _ _ s _ _ rfl rfl
      (resolveExpr_asU32 sp a s a' ha') (resolveExpr_asU32 sp b s b' hb') hta htb
  have heq : resolveExpr none none (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b)) s =
      .ok ((.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_cmp_eq_bool sp _ _ s _ _ rfl rfl hsa hsb rfl rfl
  have hand2 : resolveExpr none none
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .gt (signedWrap sp a) (signedWrap sp b))) s =
      .ok ((.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .gt a' b')), s) :=
    resolveExpr_and sp _ _ s _ _ heq hcmp rfl rfl
  have hor : resolveExpr none none
      (.bin sp .orOp
      (.bin sp .andOp (.unary sp .not (signedSignTest sp a)) (signedSignTest sp b))
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .gt (signedWrap sp a) (signedWrap sp b)))) s =
      .ok ((.orE sp
      (.andE sp (.notE sp (.cmp sp .ge a' (.u32Lit sp 2147483648))) (.cmp sp .ge b' (.u32Lit sp 2147483648)))
      (.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .gt a' b'))), s) :=
    resolveExpr_or sp _ _ s _ _ hand1 hand2 rfl rfl
  simpa [signedCmpSyn, signedCmpS, signedWrap, signedSignTest, signConst] using hor


theorem resolveExpr_signedCmpSyn_ge (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp .ge a b) s = .ok (signedCmpS sp .ge a' b', s) := by
  have ha' : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s) :=
    resolveExpr_site_irrelevant (some .u32) a s none (some (Syntax.Expr.span a)) a' s (by rfl) ha
  have hb' : resolveExpr (some .u32) (some (Syntax.Expr.span b)) b s = .ok (b', s) :=
    resolveExpr_site_irrelevant (some .u32) b s none (some (Syntax.Expr.span b)) b' s (by rfl) hb
  have hsa : resolveExpr none none (signedSignTest sp a) s = .ok (((.cmp sp .ge a' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp a s a' ha' hta
  have hsb : resolveExpr none none (signedSignTest sp b) s = .ok (((.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_signTest sp b s b' hb' htb
  have hnot : resolveExpr none none (.unary sp .not (signedSignTest sp a)) s =
      .ok ((.notE sp (.cmp sp .ge a' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_not sp _ s _ hsa rfl
  have hand1 : resolveExpr none none
      (.bin sp .andOp (.unary sp .not (signedSignTest sp a)) (signedSignTest sp b)) s =
      .ok (((.andE sp (.notE sp (.cmp sp .ge a' (.u32Lit sp 2147483648))) (.cmp sp .ge b' (.u32Lit sp 2147483648)))), s) :=
    resolveExpr_and sp _ _ s _ _ hnot hsb rfl rfl
  have hcmp : resolveExpr none none (.bin sp .ge (signedWrap sp a) (signedWrap sp b)) s =
      .ok (.cmp sp .ge a' b', s) :=
    resolveExpr_cmp_ge sp _ _ s _ _ rfl rfl
      (resolveExpr_asU32 sp a s a' ha') (resolveExpr_asU32 sp b s b' hb') hta htb
  have heq : resolveExpr none none (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b)) s =
      .ok ((.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))), s) :=
    resolveExpr_cmp_eq_bool sp _ _ s _ _ rfl rfl hsa hsb rfl rfl
  have hand2 : resolveExpr none none
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .ge (signedWrap sp a) (signedWrap sp b))) s =
      .ok ((.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .ge a' b')), s) :=
    resolveExpr_and sp _ _ s _ _ heq hcmp rfl rfl
  have hor : resolveExpr none none
      (.bin sp .orOp
      (.bin sp .andOp (.unary sp .not (signedSignTest sp a)) (signedSignTest sp b))
      (.bin sp .andOp (.bin sp .eq (signedSignTest sp a) (signedSignTest sp b))
        (.bin sp .ge (signedWrap sp a) (signedWrap sp b)))) s =
      .ok ((.orE sp
      (.andE sp (.notE sp (.cmp sp .ge a' (.u32Lit sp 2147483648))) (.cmp sp .ge b' (.u32Lit sp 2147483648)))
      (.andE sp (.cmp sp .eq (.cmp sp .ge a' (.u32Lit sp 2147483648)) (.cmp sp .ge b' (.u32Lit sp 2147483648))) (.cmp sp .ge a' b'))), s) :=
    resolveExpr_or sp _ _ s _ _ hand1 hand2 rfl rfl
  simpa [signedCmpSyn, signedCmpS, signedWrap, signedSignTest, signConst] using hor


theorem resolveExpr_signedCmpSyn_eq (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp .eq a b) s = .ok (signedCmpS sp .eq a' b', s) := by
  have ha' : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s) :=
    resolveExpr_site_irrelevant (some .u32) a s none (some (Syntax.Expr.span a)) a' s (by rfl) ha
  have hb' : resolveExpr (some .u32) (some (Syntax.Expr.span b)) b s = .ok (b', s) :=
    resolveExpr_site_irrelevant (some .u32) b s none (some (Syntax.Expr.span b)) b' s (by rfl) hb
  have hc : resolveExpr none none (.bin sp .eq (signedWrap sp a) (signedWrap sp b)) s =
      .ok (.cmp sp .eq a' b', s) :=
    resolveExpr_cmp_eq_u32 sp _ _ s _ _ rfl rfl
      (resolveExpr_asU32 sp a s a' ha') (resolveExpr_asU32 sp b s b' hb') hta htb
  simpa [signedCmpSyn, signedCmpS, signedWrap, signedSignTest, signConst] using hc


theorem resolveExpr_signedCmpSyn_ne (sp : Zjson.Surface.Span) (a b : Syntax.Expr) (s : RCtx) (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp .ne a b) s = .ok (signedCmpS sp .ne a' b', s) := by
  have ha' : resolveExpr (some .u32) (some (Syntax.Expr.span a)) a s = .ok (a', s) :=
    resolveExpr_site_irrelevant (some .u32) a s none (some (Syntax.Expr.span a)) a' s (by rfl) ha
  have hb' : resolveExpr (some .u32) (some (Syntax.Expr.span b)) b s = .ok (b', s) :=
    resolveExpr_site_irrelevant (some .u32) b s none (some (Syntax.Expr.span b)) b' s (by rfl) hb
  have hc : resolveExpr none none (.bin sp .ne (signedWrap sp a) (signedWrap sp b)) s =
      .ok (.cmp sp .ne a' b', s) :=
    resolveExpr_cmp_ne_u32 sp _ _ s _ _ rfl rfl
      (resolveExpr_asU32 sp a s a' ha') (resolveExpr_asU32 sp b s b' hb') hta htb
  simpa [signedCmpSyn, signedCmpS, signedWrap, signedSignTest, signConst] using hc


theorem resolveExpr_signedCmpSyn (sp : Zjson.Surface.Span) (op : CmpOp) (a b : Syntax.Expr) (s : RCtx)
    (a' b' : SExpr)
    (ha : resolveExpr (some .u32) none a s = .ok (a', s))
    (hb : resolveExpr (some .u32) none b s = .ok (b', s))
    (hta : a'.ty = .u32) (htb : b'.ty = .u32) :
    resolveExpr none none (signedCmpSyn sp op a b) s = .ok (signedCmpS sp op a' b', s) := by
  cases op
  · exact resolveExpr_signedCmpSyn_eq sp a b s a' b' ha hb hta htb
  · exact resolveExpr_signedCmpSyn_ne sp a b s a' b' ha hb hta htb
  · exact resolveExpr_signedCmpSyn_lt sp a b s a' b' ha hb hta htb
  · exact resolveExpr_signedCmpSyn_le sp a b s a' b' ha hb hta htb
  · exact resolveExpr_signedCmpSyn_gt sp a b s a' b' ha hb hta htb
  · exact resolveExpr_signedCmpSyn_ge sp a b s a' b' ha hb hta htb

end Zjson.JsonSurface.DenoteSigned
