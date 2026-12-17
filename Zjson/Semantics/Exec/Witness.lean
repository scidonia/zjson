import Zjson.Core.Basic
import Zjson.Semantics.Model.Basic
import Zjson.Semantics.Exec.Interp

namespace Zjson.Semantics.Exec.Witness

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-- The well-formed empty span. -/
def s0 : Span := ⟨0, 0⟩

/-- A four-byte allocation at identity 0, wholly uninitialised. -/
def buf : Heap := Heap.setAlloc Heap.empty 0 (Alloc.empty 4)

/-- The writable descriptor of bytes 0 and 1. -/
def sdW : SliceDesc := ⟨0, 0, 2, .writable⟩

/-- The read-only descriptor of bytes 0 and 1. -/
def sdR : SliceDesc := ⟨0, 0, 2, .readOnly⟩

/-- Ordinary addition of `200` and `100` at `u8` overflows. -/
def bodyOverflow : Stmt :=
  .ret s0 (.add s0 (.u8Lit s0 200) (.u8Lit s0 100))

/-- Ordinary subtraction `5 - 9` at `u8` underflows. -/
def bodyUnderflow : Stmt :=
  .ret s0 (.sub s0 (.u8Lit s0 5) (.u8Lit s0 9))

/-- A store at index 4 of a length-2 writable slice is out of bounds. -/
def bodyBounds : Stmt :=
  .store s0 (.local s0 0 .sliceU8) (.usizeLit s0 4) (.u8Lit s0 7)

/-- A load of the uninitialised first byte of a length-2 read-only slice. -/
def bodyUninit : Stmt :=
  .ret s0 (.loadByte s0 (.local s0 0 .sliceConstU8) (.usizeLit s0 0))

/-- A counted `while` loop that decrements a mutable `usize` local and then
returns. -/
def bodyWhile : Stmt :=
  .seq s0
    (.decl s0 .var 0 .usize (.usizeLit s0 1)
      (.while s0 (.cmp s0 .gt (.local s0 0 .usize) (.usizeLit s0 0))
        (.assign s0 0 (.sub s0 (.local s0 0 .usize) (.usizeLit s0 1)))))
    (.ret s0 (.u8Lit s0 7))

/-- A `while` loop whose condition never becomes false. -/
def bodyExhaust : Stmt :=
  .while s0 (.boolLit s0 true) (.block s0 (.skip s0))

/-- A store through the writable view followed by a load through the read-only
view of the same allocation. -/
def bodyStoreLoad : Stmt :=
  .seq s0
    (.store s0 (.local s0 0 .sliceU8) (.usizeLit s0 0) (.u8Lit s0 42))
    (.ret s0 (.loadByte s0 (.local s0 1 .sliceConstU8) (.usizeLit s0 0)))

/-- A branch on a true condition returning its then-branch. -/
def bodyIte : Stmt :=
  .ite s0 (.boolLit s0 true) (.ret s0 (.u8Lit s0 1)) (.ret s0 (.u8Lit s0 2))

/-- A wrapping addition of `250` and `10` at `u8`. -/
def bodyWrap : Stmt :=
  .ret s0 (.addWrap s0 (.u8Lit s0 250) (.u8Lit s0 10))

/-- A `u64` literal return. -/
def bodyU64 : Stmt :=
  .ret s0 (.u64Lit s0 0)

/-- A store whose slice is a subslice, whose index is a coerced `u32` literal,
and whose length is read by `len`. -/
def bodyCoverStore : Stmt :=
  .store s0
    (.subslice s0 (.local s0 0 .sliceU8) (.usizeLit s0 0)
      (.len s0 (.local s0 0 .sliceU8)))
    (.coerce s0 .u32ToUsize (.u32Lit s0 0))
    (.u8Lit s0 42)

/-- A conjunction, disjunction, and negation over boolean literals. -/
def bodyBoolOps : Stmt :=
  .ret s0 (.andE s0 (.boolLit s0 true)
    (.orE s0 (.boolLit s0 false) (.notE s0 (.boolLit s0 true))))

/-- The faulting right operand: a load of the uninitialised second byte of the
read-only view of `buf`. -/
def faultRight : Expr :=
  .loadByte s0 (.local s0 0 .sliceConstU8) (.usizeLit s0 1)

/-- `false and <faulting>`: the right operand is not reached. -/
def bodyAndFalse : Stmt := .ret s0 (.andE s0 (.boolLit s0 false) faultRight)

/-- `true or <faulting>`: the right operand is not reached. -/
def bodyOrTrue : Stmt := .ret s0 (.orE s0 (.boolLit s0 true) faultRight)

/-- `true and <faulting>`: the right operand is reached and faults. -/
def bodyAndTrue : Stmt := .ret s0 (.andE s0 (.boolLit s0 true) faultRight)

/-- `false or <faulting>`: the right operand is reached and faults. -/
def bodyOrFalse : Stmt := .ret s0 (.orE s0 (.boolLit s0 false) faultRight)

/-- `not true`. -/
def bodyNotTrue : Stmt := .ret s0 (.notE s0 (.boolLit s0 true))

/-- `not false`. -/
def bodyNotFalse : Stmt := .ret s0 (.notE s0 (.boolLit s0 false))

/-- `not <faulting>`: the fault propagates. -/
def bodyNotFault : Stmt := .ret s0 (.notE s0 faultRight)

/-- The read-only view of `buf`, whose second byte is uninitialised. -/
def envUninit : Env := [⟨0, .slice sdR, .const⟩]

/-- The three connectives over literals on the empty environment. -/
def cBoolOps : Config := ⟨[], Heap.empty, .run bodyBoolOps, []⟩

/-- The short-circuiting conjunction. -/
def cAndFalse : Config := ⟨envUninit, buf, .run bodyAndFalse, []⟩

/-- The short-circuiting disjunction. -/
def cOrTrue : Config := ⟨envUninit, buf, .run bodyOrTrue, []⟩

/-- The evaluated conjunction reaching the fault. -/
def cAndTrue : Config := ⟨envUninit, buf, .run bodyAndTrue, []⟩

/-- The evaluated disjunction reaching the fault. -/
def cOrFalse : Config := ⟨envUninit, buf, .run bodyOrFalse, []⟩

/-- Negation of `true`. -/
def cNotTrue : Config := ⟨[], Heap.empty, .run bodyNotTrue, []⟩

/-- Negation of `false`. -/
def cNotFalse : Config := ⟨[], Heap.empty, .run bodyNotFalse, []⟩

/-- Negation of the faulting operand. -/
def cNotFault : Config := ⟨envUninit, buf, .run bodyNotFault, []⟩

/-- The overflowing program on the empty environment. -/
def cOverflow : Config := ⟨[], Heap.empty, .run bodyOverflow, []⟩

/-- The underflowing program on the empty environment. -/
def cUnderflow : Config := ⟨[], Heap.empty, .run bodyUnderflow, []⟩

/-- The out-of-bounds store on the writable view of `buf`. -/
def cBounds : Config := ⟨[⟨0, .slice sdW, .const⟩], buf, .run bodyBounds, []⟩

/-- The uninitialised load on the read-only view of `buf`. -/
def cUninit : Config := ⟨[⟨0, .slice sdR, .const⟩], buf, .run bodyUninit, []⟩

/-- The counted loop on the empty environment. -/
def cWhile : Config := ⟨[], Heap.empty, .run bodyWhile, []⟩

/-- The non-terminating loop on the empty environment. -/
def cExhaust : Config := ⟨[], Heap.empty, .run bodyExhaust, []⟩

/-- The write/read program on two views of `buf`. -/
def cStoreLoad : Config := ⟨[⟨0, .slice sdW, .const⟩, ⟨1, .slice sdR, .const⟩], buf,
  .run bodyStoreLoad, []⟩

/-- The branch program on the empty environment. -/
def cIte : Config := ⟨[], Heap.empty, .run bodyIte, []⟩

/-- The wrapping program on the empty environment. -/
def cWrap : Config := ⟨[], Heap.empty, .run bodyWrap, []⟩

/-- The `u64` program on the empty environment. -/
def cU64 : Config := ⟨[], Heap.empty, .run bodyU64, []⟩

/-- The covering store program on the writable view of `buf`. -/
def cCoverStore : Config := ⟨[⟨0, .slice sdW, .const⟩], buf, .run bodyCoverStore, []⟩

/-- The programs whose forms the coverage checks inspect. -/
def witnessBodies : List Stmt :=
  [bodyOverflow, bodyUnderflow, bodyBounds, bodyUninit, bodyWhile, bodyExhaust,
   bodyStoreLoad, bodyIte, bodyWrap, bodyU64, bodyCoverStore, bodyBoolOps]

/-- One tag per admitted statement form. -/
inductive StmtTag where
  | skip | seq | decl | assign | store | block | ite | while | ret
deriving Repr, BEq, DecidableEq

/-- One tag per admitted expression form. -/
inductive ExprTag where
  | boolLit | u8Lit | u32Lit | u64Lit | usizeLit | local | cmp | addWrap | add
  | sub | andE | orE | notE | loadByte | len | coerce | subslice
deriving Repr, BEq, DecidableEq

/-- The tags of an expression and its subexpressions. -/
def exprTags : Expr → List ExprTag
  | .boolLit _ _ => [.boolLit]
  | .u8Lit _ _ => [.u8Lit]
  | .u32Lit _ _ => [.u32Lit]
  | .u64Lit _ _ => [.u64Lit]
  | .usizeLit _ _ => [.usizeLit]
  | .local _ _ _ => [.local]
  | .cmp _ _ a b => .cmp :: (exprTags a ++ exprTags b)
  | .addWrap _ a b => .addWrap :: (exprTags a ++ exprTags b)
  | .add _ a b => .add :: (exprTags a ++ exprTags b)
  | .sub _ a b => .sub :: (exprTags a ++ exprTags b)
  | .andE _ a b => .andE :: (exprTags a ++ exprTags b)
  | .orE _ a b => .orE :: (exprTags a ++ exprTags b)
  | .notE _ e => .notE :: exprTags e
  | .loadByte _ s i => .loadByte :: (exprTags s ++ exprTags i)
  | .len _ s => .len :: exprTags s
  | .coerce _ _ e => .coerce :: exprTags e
  | .subslice _ s lo hi => .subslice :: (exprTags s ++ (exprTags lo ++ exprTags hi))

/-- The tags of every expression appearing in a statement. -/
def stmtExprTags : Stmt → List ExprTag
  | .skip _ => []
  | .seq _ a b => stmtExprTags a ++ stmtExprTags b
  | .decl _ _ _ _ init body => exprTags init ++ stmtExprTags body
  | .assign _ _ rhs => exprTags rhs
  | .store _ sl i v => exprTags sl ++ (exprTags i ++ exprTags v)
  | .block _ body => stmtExprTags body
  | .ite _ c t e => exprTags c ++ (stmtExprTags t ++ stmtExprTags e)
  | .while _ c body => exprTags c ++ stmtExprTags body
  | .ret _ e => exprTags e

/-- The tags of a statement and its sub-statements. -/
def stmtTags : Stmt → List StmtTag
  | .skip _ => [.skip]
  | .seq _ a b => .seq :: (stmtTags a ++ stmtTags b)
  | .decl _ _ _ _ _ body => .decl :: stmtTags body
  | .assign _ _ _ => [.assign]
  | .store _ _ _ _ => [.store]
  | .block _ body => .block :: stmtTags body
  | .ite _ _ t e => .ite :: (stmtTags t ++ stmtTags e)
  | .while _ _ body => .while :: stmtTags body
  | .ret _ _ => [.ret]

/-- All admitted statement-form tags. -/
def stmtTagAll : List StmtTag :=
  [.skip, .seq, .decl, .assign, .store, .block, .ite, .while, .ret]

/-- All admitted expression-form tags. -/
def exprTagAll : List ExprTag :=
  [.boolLit, .u8Lit, .u32Lit, .u64Lit, .usizeLit, .local, .cmp, .addWrap,
   .add, .sub, .andE, .orE, .notE, .loadByte, .len, .coerce, .subslice]

/-- Whether the witness programs cover every admitted statement form. -/
def stmtCoverage : Bool :=
  stmtTagAll.all (fun t => (witnessBodies.flatMap stmtTags).contains t)

/-- Whether the witness programs cover every admitted expression form. -/
def exprCoverage : Bool :=
  exprTagAll.all (fun t => (witnessBodies.flatMap stmtExprTags).contains t)

/-- The execution witness: concrete outcomes for arithmetic, memory, loops,
branches, normal completion, exhaustion, and constructor coverage. -/
theorem exec_contract :
    (interp 1 cOverflow).outcome = .faulted .overflow
    ∧ (interp 1 cUnderflow).outcome = .faulted .underflow
    ∧ (interp 1 cBounds).outcome = .faulted (.mem .outOfBounds)
    ∧ (interp 1 cUninit).outcome = .faulted (.mem .uninitializedRead)
    ∧ (interp 8 cWhile).outcome = .returned (.scalar (.u8 7))
    ∧ (interp 3 cExhaust).outcome = .exhausted
    ∧ (interp 3 cStoreLoad).outcome = .returned (.scalar (.u8 42))
    ∧ (interp 3 cStoreLoad).byteAt? 0 0 = some 42
    ∧ (interp 2 cIte).outcome = .returned (.scalar (.u8 1))
    ∧ (interp 1 cWrap).outcome = .returned (.scalar (.u8 4))
    ∧ (interp 1 cU64).outcome = .returned (.scalar (.u64 0))
    ∧ (interp 1 cCoverStore).outcome = .halted
    ∧ stmtCoverage = true
    ∧ exprCoverage = true
    := by decide

/-- The short-circuit witness: a conjunction of `false` and a disjunction of
`true` return their decided boolean without reaching the faulting right
operand, while the opposite connectives do reach it and fault; negation maps
both booleans and propagates the fault. -/
theorem short_circuit_contract :
    (interp 1 cBoolOps).outcome = .returned (.scalar (.bool false))
    ∧ (interp 1 cAndFalse).outcome = .returned (.scalar (.bool false))
    ∧ (interp 1 cOrTrue).outcome = .returned (.scalar (.bool true))
    ∧ (interp 1 cAndTrue).outcome = .faulted (.mem .uninitializedRead)
    ∧ (interp 1 cOrFalse).outcome = .faulted (.mem .uninitializedRead)
    ∧ (interp 1 cNotTrue).outcome = .returned (.scalar (.bool false))
    ∧ (interp 1 cNotFalse).outcome = .returned (.scalar (.bool true))
    ∧ (interp 1 cNotFault).outcome = .faulted (.mem .uninitializedRead)
    := by decide

/-- The agreement theorem applied to the concrete overflowing run. -/
theorem agree_overflow : interp 1 cOverflow = Result.faulted .overflow :=
  interp_agrees (n := 1) (fuel := 1) (c := cOverflow)
    (c' := ⟨[], Heap.empty, .faulted .overflow, []⟩)
    (Nat.le_refl 1)
    (Steps.succ (Step.ret [] Heap.empty [] s0 (.add s0 (.u8Lit s0 200) (.u8Lit s0 100)))
      (Steps.zero _))
    rfl

#print axioms Zjson.Semantics.Exec.Witness.exec_contract
#print axioms Zjson.Semantics.Exec.Witness.short_circuit_contract
#print axioms Zjson.Semantics.Exec.Witness.agree_overflow
