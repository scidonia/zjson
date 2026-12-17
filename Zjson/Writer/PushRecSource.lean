import Zjson.Writer.PushRecDefs
import Zjson.JsonSurface.DenoteExt.Simulation
import Zjson.JsonSurface.Syntax.Parser

namespace Zjson.Writer

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface
open Zjson.JsonSurface.DenoteExt

/-- The pinned four lines of `kernel/json/zig/walk.zig:425-428`, byte for byte,
including the trailing newline of line 428 (sha256 `31455579…b079055`). -/
def pushRecSrc : String :=
  "inline fn pushRec(rec: [*]u64, count: *u64, tag: u64, start: u64, stop: u64) void {\n" ++
  "    rec[@intCast(count.*)] = tag | (start << 4) | (stop << 34);\n" ++
  "    count.* += 1;\n" ++
  "}\n"

-- The parsed pinned module. `pushRecModule : Syntax.Module` is
-- `Zjson.JsonSurface.Syntax.parse pushRecSrc`; the literal is fixed here
-- because the theorem below cannot re-run the parser. The build-time check
-- after it fails if the literal is not that output.
def pushRecModule : Syntax.Module :=
  { items := #[
      .fnItem ⟨"pushRec",
        #[⟨"rec", .manyPtr ⟨23, 29⟩ false (.int ⟨26, 29⟩ false 64), ⟨18, 29⟩, false⟩,
          ⟨"count", .ptr ⟨38, 42⟩ false none (.int ⟨39, 42⟩ false 64), ⟨31, 42⟩, false⟩,
          ⟨"tag", .int ⟨49, 52⟩ false 64, ⟨44, 52⟩, false⟩,
          ⟨"start", .int ⟨61, 64⟩ false 64, ⟨54, 64⟩, false⟩,
          ⟨"stop", .int ⟨72, 75⟩ false 64, ⟨66, 75⟩, false⟩],
        .prim ⟨77, 81⟩ "void",
        some ⟨#[
          .assign ⟨88, 147⟩
            (.index ⟨88, 110⟩
              (.ident ⟨88, 91⟩ "rec")
              (.builtin ⟨92, 109⟩ .intCast
                (.exprs #[.deref ⟨101, 108⟩ (.ident ⟨101, 106⟩ "count")])))
            .eq
            (.bin ⟨113, 145⟩ .bitOr
              (.bin ⟨113, 130⟩ .bitOr
                (.ident ⟨113, 116⟩ "tag")
                (.bin ⟨120, 130⟩ .shl
                  (.ident ⟨120, 125⟩ "start")
                  (.intLit ⟨129, 130⟩ 4)))
              (.bin ⟨135, 145⟩ .shl
                (.ident ⟨135, 139⟩ "stop")
                (.intLit ⟨143, 145⟩ 34))),
          .assign ⟨152, 165⟩
            (.deref ⟨152, 159⟩ (.ident ⟨152, 157⟩ "count"))
            .addEq
            (.intLit ⟨163, 164⟩ 1)],
          ⟨82, 167⟩⟩,
        false, true, false, none, ⟨7, 167⟩⟩],
    span := ⟨0, 168⟩ }

-- The parse guard: the literal is the parser's exact output. `Except` has no
-- `BEq`, so the module equality is checked inside the match (no axiom).
#guard (match Zjson.JsonSurface.Syntax.parse pushRecSrc with
  | .ok m => m == pushRecModule
  | .error _ => false)

/-- The resolved surface body of the pinned source, exactly as the extended
resolver records it. -/
def pushRecBody : SStmt :=
  SStmt.block ⟨82, 167⟩
    (SStmt.seq ⟨88, 167⟩
      (SStmt.ptrStore ⟨88, 147⟩
        (SExpr.local ⟨88, 91⟩ 0 (.manyPtr false .u64))
        (SExpr.coerce ⟨92, 109⟩ .u64ToUsize
          (SExpr.derefPtr ⟨101, 108⟩ (SExpr.local ⟨101, 106⟩ 1 (.ptr false .u64))))
        (SExpr.bitOr ⟨113, 145⟩
          (SExpr.bitOr ⟨113, 130⟩
            (SExpr.local ⟨113, 116⟩ 2 .u64)
            (SExpr.shl ⟨120, 130⟩ (SExpr.local ⟨120, 125⟩ 3 .u64)
              (SExpr.u64Lit ⟨129, 130⟩ 4)))
          (SExpr.shl ⟨135, 145⟩
            (SExpr.local ⟨135, 139⟩ 4 .u64)
            (SExpr.u64Lit ⟨143, 145⟩ 34))))
      (SStmt.seq ⟨152, 167⟩
        (SStmt.derefStore ⟨152, 165⟩
          (SExpr.local ⟨152, 157⟩ 1 (.ptr false .u64))
          (SExpr.add ⟨152, 165⟩
            (SExpr.derefPtr ⟨152, 165⟩ (SExpr.local ⟨152, 157⟩ 1 (.ptr false .u64)))
            (SExpr.u64Lit ⟨163, 164⟩ 1)))
        (SStmt.skip ⟨82, 167⟩)))

-- The resolved function and denotation of the pinned module:
-- `pushRecSFunc : SFunc` and `pushRecDenotation : Denotation` are the
-- resolver output, with
-- `pushRecDenotation.surface = some pushRecBody`,
-- `.entry = some pushRecSFunc.toE`, `.functions = [pushRecSFunc]`, empty
-- tables, and `.entry_wf` from `pushRecSFunc.toE.wf = true`.
def pushRecSFunc : SFunc :=
  { name := "pushRec"
    span := ⟨7, 167⟩
    params :=
      [⟨⟨18, 29⟩, 0, .manyPtr false .u64⟩,
       ⟨⟨31, 42⟩, 1, .ptr false .u64⟩,
       ⟨⟨44, 52⟩, 2, .u64⟩,
       ⟨⟨54, 64⟩, 3, .u64⟩,
       ⟨⟨66, 75⟩, 4, .u64⟩]
    ret := none
    body := pushRecBody }

def pushRecEFunc : EFunc := pushRecSFunc.toE

def pushRecDenotation : Denotation :=
  { surface := some pushRecBody
    entry := some pushRecEFunc
    entry_wf := by
      intro f hf
      cases hf
      with_unfolding_all decide
    functions := [pushRecSFunc]
    externs := []
    consts := []
    layouts := []
    calls := [] }

/-- The observable shape of a denotation's entry. -/
structure EntryShape where
  name   : String
  ret    : Option Ty
  params : List (Nat × Ty)

def entryShape? (d : Denotation) : Option EntryShape :=
  d.entry.map fun f =>
    { name := f.name, ret := f.ret, params := f.params.map fun p => (p.id, p.ty) }

/-- The pinned module denotes exactly the recorded surface body and entry; the
entry is the void function `pushRec` with the five pinned parameters, and its
core body is the translation of `pushRecBody`. -/
theorem pushRec_module_denotes :
    denote pushRecModule = .ok pushRecDenotation ∧
    pushRecDenotation.surface = some pushRecBody ∧
    entryShape? pushRecDenotation =
      some ⟨"pushRec", none,
        [(0, .manyPtr false .u64), (1, .ptr false .u64),
         (2, .u64), (3, .u64), (4, .u64)]⟩ ∧
    Option.map EFunc.body pushRecDenotation.entry = some (toEStmt pushRecBody) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · with_unfolding_all rfl

end Zjson.Writer
