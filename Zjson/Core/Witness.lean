/-
Kernel-checked witness for the admitted core representation: one term for
every expression, coercion, statement, and operator constructor, accepted and
rejected equations for every well-formedness predicate, and an inhabitant of
`WellFormedFunc`.
-/

import Zjson.Core.Basic

namespace Zjson.Core.Witness

/-- A well-formed empty span. -/
def s0 : Span := ⟨0, 0⟩

/-- A span whose start exceeds its stop. -/
def sBad : Span := ⟨1, 0⟩

/-- The witness local context: a `const u8`, a `const []const u8`, a
`const []u8`, and a `var u8`. -/
def Γ : LocalCtx := [
  ⟨0, .u8, .const⟩,
  ⟨1, .sliceConstU8, .const⟩,
  ⟨2, .sliceU8, .const⟩,
  ⟨3, .u8, .var⟩
]

/-- An empty slice descriptor at offset zero. -/
def sdOk : SliceDesc := ⟨0, 0, 0, .readOnly⟩

/-- A descriptor whose length is not representable at `usize`. -/
def sdBad : SliceDesc := ⟨0, 0, 2 ^ 64, .readOnly⟩

/-- One coercion expression per `Coercion` constructor, each over a source of
the coercion's source type. -/
def coercionWitnesses : List Expr := [
  .coerce s0 .u8ToU32 (.local s0 0 .u8),
  .coerce s0 .u8ToU64 (.local s0 0 .u8),
  .coerce s0 .u8ToUsize (.local s0 0 .u8),
  .coerce s0 .u32ToU64 (.u32Lit s0 0),
  .coerce s0 .u32ToUsize (.u32Lit s0 0),
  .coerce s0 .u64ToUsize (.u64Lit s0 0),
  .coerce s0 .usizeToU64 (.usizeLit s0 0),
  .coerce s0 .sliceU8ToConst (.local s0 2 .sliceU8)
]

/-- One expression per `Expr` constructor, every `CmpOp` value, and every
`Coercion` constructor. -/
def exprWitnesses : List Expr :=
  [
    .boolLit s0 true,
    .u8Lit s0 0,
    .u32Lit s0 0,
    .u64Lit s0 0,
    .usizeLit s0 0,
    .local s0 0 .u8,
    .local s0 1 .sliceConstU8,
    .local s0 2 .sliceU8,
    .local s0 3 .u8,
    .cmp s0 .eq (.local s0 0 .u8) (.local s0 3 .u8),
    .cmp s0 .ne (.local s0 0 .u8) (.local s0 3 .u8),
    .cmp s0 .lt (.local s0 0 .u8) (.local s0 3 .u8),
    .cmp s0 .le (.local s0 0 .u8) (.local s0 3 .u8),
    .cmp s0 .gt (.local s0 0 .u8) (.local s0 3 .u8),
    .cmp s0 .ge (.local s0 0 .u8) (.local s0 3 .u8),
    .addWrap s0 (.local s0 0 .u8) (.local s0 3 .u8),
    .add s0 (.local s0 0 .u8) (.local s0 3 .u8),
    .sub s0 (.local s0 0 .u8) (.local s0 3 .u8),
    .andE s0 (.boolLit s0 true) (.boolLit s0 false),
    .orE s0 (.boolLit s0 true) (.boolLit s0 false),
    .notE s0 (.boolLit s0 true),
    .loadByte s0 (.local s0 1 .sliceConstU8) (.usizeLit s0 0),
    .len s0 (.local s0 1 .sliceConstU8)
  ] ++ coercionWitnesses ++ [
    .subslice s0 (.local s0 2 .sliceU8) (.usizeLit s0 0) (.usizeLit s0 0)
  ]

/-- One statement per `Stmt` constructor, well formed at return type `u8` in
`Γ`. -/
def stmtWitnesses : List Stmt := [
  .skip s0,
  .seq s0 (.skip s0) (.skip s0),
  .decl s0 .var 4 .u8 (.u8Lit s0 0) (.ret s0 (.local s0 4 .u8)),
  .assign s0 3 (.u8Lit s0 1),
  .store s0 (.local s0 2 .sliceU8) (.usizeLit s0 0) (.u8Lit s0 0),
  .block s0 (.skip s0),
  .ite s0 (.boolLit s0 true) (.skip s0) (.skip s0),
  .while s0 (.boolLit s0 true) (.skip s0),
  .ret s0 (.u8Lit s0 0)
]

/-- A well-formed function: `u8` return, one `u8` parameter, body returning it. -/
def funcWitness : Func :=
  ⟨s0, "f", [⟨s0, 0, .u8⟩], .u8, .ret s0 (.local s0 0 .u8)⟩

/-- A rejected function: a slice return type and a body reading a local that is
not in the parameter context. -/
def funcBad : Func :=
  ⟨s0, "bad", [], .sliceU8, .ret s0 (.local s0 0 .u8)⟩

/-- An inhabitant of the admitted-core subtype. -/
def wfFuncWitness : WellFormedFunc :=
  ⟨funcWitness, by unfold Func.WF; decide⟩

/-- An expression rejected by `Expr.wf`: wrapping addition over slices. -/
def exprReject : Expr :=
  .addWrap s0 (.local s0 1 .sliceConstU8) (.local s0 1 .sliceConstU8)

/-- An expression rejected by `Expr.wf`: a literal with a malformed span. -/
def exprRejectSpan : Expr := .u8Lit sBad 0

/-- An expression rejected by `Expr.wf`: a conjunction with a non-boolean
operand. -/
def exprRejectBool : Expr := .andE s0 (.u8Lit s0 0) (.boolLit s0 true)

/-- A statement rejected by `Stmt.wf`: assignment to a `const` local. -/
def stmtReject : Stmt := .assign s0 0 (.u8Lit s0 0)

/-- A statement rejected by `Stmt.wf`: a store through a read-only slice. -/
def stmtRejectSlice : Stmt :=
  .store s0 (.local s0 1 .sliceConstU8) (.usizeLit s0 0) (.u8Lit s0 0)

/-- The representation checks: every witness list is well formed, every
well-formedness predicate separates its accepted from its rejected case, the
width facts hold, and an admitted function exists. -/
theorem witness_contract :
    exprWitnesses.all (Expr.wf Γ) = true
    ∧ coercionWitnesses.all (Expr.wf Γ) = true
    ∧ stmtWitnesses.all (Stmt.wf .u8 Γ) = true
    ∧ LocalCtx.wf Γ = true
    ∧ LocalCtx.wf (⟨0, .u8, .const⟩ :: ⟨0, .u8, .const⟩ :: []) = false
    ∧ Value.wfAt .u8 (.u8 0) = true
    ∧ Value.wfAt .u8 (.u32 0) = false
    ∧ funcWitness.wf = true
    ∧ funcBad.wf = false
    ∧ Ty.wf .scalar .u8 = true
    ∧ Ty.wf .scalar .sliceConstU8 = false
    ∧ Ty.wf .unsigned .usize = true
    ∧ Ty.wf .unsigned .bool = false
    ∧ Ty.wf .slice .sliceConstU8 = true
    ∧ Ty.wf .slice .u8 = false
    ∧ Ty.wf .writableSlice .sliceU8 = true
    ∧ Ty.wf .writableSlice .sliceConstU8 = false
    ∧ Ty.bits .usize = 64
    ∧ Ty.bytes .u64 = 8
    ∧ Ty.bytes .sliceU8 = 16
    ∧ Span.wf s0 = true
    ∧ Span.wf sBad = false
    ∧ sdOk.wf = true
    ∧ sdBad.wf = false
    ∧ Expr.wf Γ exprReject = false
    ∧ Expr.wf Γ exprRejectSpan = false
    ∧ Expr.wf Γ exprRejectBool = false
    ∧ Stmt.wf .u8 Γ stmtReject = false
    ∧ Stmt.wf .u8 Γ stmtRejectSlice = false
    := by decide

#print axioms witness_contract

end Zjson.Core.Witness
