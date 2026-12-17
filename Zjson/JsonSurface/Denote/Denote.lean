/-
The denotation of a surface module: the resolved surface command, the core
entry built from it, and the declaration tables.

A module denotes when its items resolve and its one body-carrying function
resolves to a well-formed core function. The recorded core body is
`toCoreStmt` of the recorded surface body by construction; the well-formedness
guarantee is kept in `Prop` by `entry_wf`, so it erases. A module with no
body-carrying function denotes with both options `none`; a second one is
rejected.

## Limits

The denotation resolves a subset of the surface language. Scalar forms
(`bool`, `u8`, `u32`, `u64`, `usize`) and `[]const u8` / `[]u8` slices are
admitted, together with the statements and expressions built from them. Forms
outside that subset fail with a span and a stable code:

- many-item pointers `[*]T` and single-item pointers `*T` are rejected as
  `unsupportedType` (`D_TYPE`);
- a call in an executable function body is rejected as `unsupportedCall`
  (`D_CALL`);
- `extern` declarations are recorded in the `externs` table, and call sites in
  const initializers are recorded in the `calls` table; neither is executed;
- `and`, `or`, and `not` resolve into the surface IR but have no LLVM
  lowering: the emit stage rejects them with `LowerErrorKind.unsupportedExpr`
  (`Lowering/Emit/Basic.lean`), a separate vocabulary from the denotation's
  `D_EXPR` code (`DenoteErrorKind.unsupportedExpr`).
-/

import Zjson.JsonSurface.Denote.Resolve
import Zjson.JsonSurface.Denote.IR
import Zjson.Core.Basic

namespace Zjson.JsonSurface.Denote

open Zjson.Surface (Span)

/-- A denoted module: the optional resolved surface command, the optional
executable core entry, its well-formedness guarantee, and the recorded
declaration tables. -/
structure Denotation where
  surface  : Option SStmt
  entry    : Option Zjson.Core.Func
  entry_wf : ∀ f, entry = some f → Zjson.Core.Func.WF f
  externs  : List ExternDecl
  consts   : List ConstDecl
  layouts  : List LayoutDecl
  calls    : List CallDecl

/-- The total denotation of a surface module: scan the items, then resolve the
one body-carrying function and admit it only when the core function it builds
is well formed. -/
def denote (m : Syntax.Module) : Except DenoteError Denotation :=
  match scanItems m.items.toList {} with
  | .error e => .error e
  | .ok st =>
      match st.func with
      | none =>
          .ok { surface := none
                entry := none
                entry_wf := fun f h => by cases h
                externs := st.tables.externs
                consts := st.tables.consts
                layouts := st.tables.layouts
                calls := st.tables.calls }
      | some fd =>
          match resolveFunction fd with
          | .error e => .error e
          | .ok rf =>
              let core : Zjson.Core.Func :=
                { span := toCoreSpan rf.span
                  name := rf.name
                  params := rf.params
                  ret := rf.ret
                  body := toCoreStmt rf.body }
              if h : core.wf then
                .ok { surface := some rf.body
                      entry := some core
                      entry_wf := fun f hf => by
                        cases hf
                        exact h
                      externs := st.tables.externs
                      consts := st.tables.consts
                      layouts := st.tables.layouts
                      calls := st.tables.calls }
              else
                .error ⟨rf.span, .nonWellFormed⟩

end Zjson.JsonSurface.Denote
