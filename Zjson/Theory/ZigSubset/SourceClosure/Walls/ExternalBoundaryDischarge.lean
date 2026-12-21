/-
Explicit X3-X5 external-boundary discharge for four Z0 source wall rows:
the LLVM UTF-8 helper (`fused.leanllvm_json_utf8`), the libc allocator pair
(`dumps.malloc`), the CPython tiny object builder
(`fused.zigolean_tiny_materialize`), and the CPython DOM string constructor
(`dom.PyUnicode_New`).

Each row records its exact source pin and Z0 `ExternDecl`, the named
`MemoryBridge.externalAssumptions` record it is dischargeable under, and the
generic `ExternCallOracleBoundary` predicate stating that the extern call's
complete semantics is exactly the `ExternOracle` result.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Walls.Types
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Encoding
import Zjson.Theory.ZigSubset.SourceClosure.ExternDecls
import Zjson.Theory.ZigSubset.SourceClosure.LayoutClosure
import Zjson.Theory.ZigSubset.Semantics
import Zjson.Theory.ZigSubset.Core.Constructs
import Zjson.MemoryBridge.Register
import Zjson.CPython.Private

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 10000

namespace Zjson.Theory.ZigSubset

/-! ## Extern declaration well-formedness -/

namespace ExternDecl

def wf (d : ExternDecl) : Bool :=
  d.params.all Ty.wf && d.ret.wf

end ExternDecl

end Zjson.Theory.ZigSubset

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Semantics.Model

/-! ## Pinned source declarations -/

def dumpsMallocExternSourceText : String :=
  "extern fn malloc(n: usize) ?*anyopaque;\n"

def dumpsFreeExternSourceText : String :=
  "extern fn free(p: ?*anyopaque) void;\n"

def domPyUnicodeNewExternSourceText : String :=
  "extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;\n"

def dumpsMallocExternSha256 : String :=
  "95c16fe0ddc54d54edaa900f906d259ef376f13171b580220724f0d727bf6ef6"

def dumpsFreeExternSha256 : String :=
  "c9bd09f475d07ac4e5f2c5108e40583ba1e24c623d0cebd3e0da0d95866a7496"

def domPyUnicodeNewExternSha256 : String :=
  "3cfb948f1623ed33de77e1b569d549d15cb8c8971c446c6d7de231814ce40af8"

def externalBoundaryPins : List SourcePin :=
  [ ⟨"extern malloc", "python/src/zigolean_dumps.zig", 17, 17,
      dumpsMallocExternSourceText, dumpsMallocExternSha256⟩,
    ⟨"extern free", "python/src/zigolean_dumps.zig", 18, 18,
      dumpsFreeExternSourceText, dumpsFreeExternSha256⟩,
    ⟨"extern PyUnicode_New", "python/src/zigolean_dom.zig", 62, 62,
      domPyUnicodeNewExternSourceText, domPyUnicodeNewExternSha256⟩ ]

/-! ## Extern declarations -/

def dumpsMallocDecl : ExternDecl :=
  { id := 1000,
    params := [Ty.usize],
    ret := .optional (.ptr false .opaque),
    variadic := false, cCall := true }

def dumpsFreeDecl : ExternDecl :=
  { id := 1000,
    params := [.optional (.ptr false .opaque)],
    ret := .unit,
    variadic := false, cCall := true }

def pyUnicodeNewDecl : ExternDecl :=
  { id := 1000,
    params := [Ty.isize, Ty.u32],
    ret := .optional (.ptr false layoutPyObjectTy),
    variadic := false, cCall := true }

private abbrev s100 : Span := ⟨0, 100⟩

private def externalBoundarySpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def allocatorExternCtx : EncCtx :=
  { spans := externalBoundarySpans }

private def domExternCtx : EncCtx :=
  { types := [("PyObject", layoutPyObjectTy)],
    spans := externalBoundarySpans }

#guard (match encodeSourceExtCtx? allocatorExternCtx dumpsMallocExternSourceText with
  | some c => c.externs == [dumpsMallocDecl] &&
      c.externSigs ==
        [("malloc", 1000, [Ty.usize], .optional (.ptr false .opaque))]
  | none => false)

#guard (match encodeSourceExtCtx? allocatorExternCtx dumpsFreeExternSourceText with
  | some c => c.externs == [dumpsFreeDecl] &&
      c.externSigs ==
        [("free", 1000, [.optional (.ptr false .opaque)], Ty.unit)]
  | none => false)

#guard (match encodeSourceExtCtx? domExternCtx domPyUnicodeNewExternSourceText with
  | some c => c.externs == [pyUnicodeNewDecl] &&
      c.externSigs ==
        [("PyUnicode_New", 1000, [Ty.isize, Ty.u32],
          .optional (.ptr false layoutPyObjectTy))]
  | none => false)

/-! ## Boundary rows and discharge predicate -/

structure ExternalBoundaryDischarge where
  symbol : String
  source : String
  lineAnchor : String
  startLine : Nat
  endLine : Nat
  declName : String
  decl : ExternDecl
  system : Zjson.MemoryBridge.ExternalSystem
  assumption : String
deriving Repr

def leanllvmJsonUtf8Row : ExternalBoundaryDischarge :=
  { symbol := "fused.leanllvm_json_utf8"
    source := "python/src/zigolean_fused_ext.zig"
    lineAnchor :=
      "extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;"
    startLine := 56
    endLine := 56
    declName := "leanllvm_json_utf8"
    decl := leanllvmJsonUtf8Decl
    system := .zigCompilerLLVM
    assumption :=
      "the stock Zig compiler and LLVM lower the pinned source to the executed machine code" }

def dumpsMallocRow : ExternalBoundaryDischarge :=
  { symbol := "dumps.malloc"
    source := "python/src/zigolean_dumps.zig"
    lineAnchor := "extern fn malloc(n: usize) ?*anyopaque;"
    startLine := 17
    endLine := 18
    declName := "malloc"
    decl := dumpsMallocDecl
    system := .platformAllocatorLibc
    assumption :=
      "malloc/free and the platform allocator satisfy the M1 local allocation and free contract" }

def fusedTinyMaterializeRow : ExternalBoundaryDischarge :=
  { symbol := "fused.zigolean_tiny_materialize"
    source := "python/src/zigolean_fused_ext.zig"
    lineAnchor :=
      "extern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;"
    startLine := 64
    endLine := 64
    declName := "zigolean_tiny_materialize"
    decl := tinyMaterializeDecl
    system := .cpythonInterpreter
    assumption :=
      "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline" }

def domPyUnicodeNewRow : ExternalBoundaryDischarge :=
  { symbol := "dom.PyUnicode_New"
    source := "python/src/zigolean_dom.zig"
    lineAnchor :=
      "extern fn PyUnicode_New(size: isize, maxchar: u32) ?*PyObject;"
    startLine := 62
    endLine := 62
    declName := "PyUnicode_New"
    decl := pyUnicodeNewDecl
    system := .cpythonInterpreter
    assumption :=
      "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline" }

/-! ## Extern oracle boundary -/

def ExternCallOracleBoundary (fid : Nat) : Prop :=
  ∀ (p : Program) (o : ExternOracle) (fuel : Nat) (st st1 : State)
    (s : Span) (ty : Ty) (args : List Expr) (vs : List Val),
    runTask p o fuel (.args st args) = .evArgs (.ok vs st1) →
    match o.call fid vs st1.heap with
    | some (.ok (v, h')) =>
        runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
          .ev (.ok v { st1 with heap := h' })
    | some (.error err) =>
        runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
          .ev (.err err st1)
    | none =>
        runTask p o (fuel + 1) (.expr st (.callExtern s fid ty args)) =
          .ev (.fault (.unmodeledExtern fid))

def ExternalBoundaryDischarge.Discharged (d : ExternalBoundaryDischarge) : Prop :=
  d.decl.wf = true ∧ d.decl.variadic = false ∧ d.decl.cCall = true ∧
    (∃ a ∈ Zjson.MemoryBridge.externalAssumptions, a.system = d.system ∧
      a.statement = d.assumption) ∧
    ExternCallOracleBoundary d.decl.id

def dischargedZ0WallSymbols : List String :=
  ["fused.leanllvm_json_utf8", "dumps.malloc",
    "fused.zigolean_tiny_materialize", "dom.PyUnicode_New"]

theorem dischargedZ0WallSymbols_count : dischargedZ0WallSymbols.length = 4 := by
  decide

theorem dischargedZ0WallSymbols_nodup : dischargedZ0WallSymbols.Nodup := by
  decide

/-! ## Discharge theorems -/

theorem externCallOracleBoundary (fid : Nat) : ExternCallOracleBoundary fid := by
  intro p o fuel st st1 s ty args vs hargs
  cases hc : o.call fid vs st1.heap with
  | none =>
      exact runTask_expr_callExtern_unmodeled p o fuel st st1 s fid ty args vs hargs hc
  | some res =>
      cases res with
      | ok vh =>
          rcases vh with ⟨v, h'⟩
          exact runTask_expr_callExtern_ok p o fuel st st1 s fid ty args vs v h' hargs hc
      | error err =>
          exact runTask_expr_callExtern_err p o fuel st st1 s fid ty args vs err hargs hc

theorem fused_leanllvm_json_utf8_external_discharge :
    leanllvmJsonUtf8Row.Discharged ∧
    leanllvmJsonUtf8Row.decl = leanllvmJsonUtf8Decl ∧
    leanllvmJsonUtf8Row.decl.params = [.manyPtr true Ty.u8, Ty.u64, Ty.cInt] ∧
    leanllvmJsonUtf8Row.decl.ret = Ty.u64 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  refine ⟨?_, rfl, rfl, ?_, externCallOracleBoundary 1000⟩
  · decide
  · refine ⟨⟨.zigCompilerLLVM,
        "the stock Zig compiler and LLVM lower the pinned source to the executed machine code"⟩,
      ?_, rfl, rfl⟩
    simp [Zjson.MemoryBridge.externalAssumptions]

theorem dumps_malloc_external_discharge :
    dumpsMallocRow.Discharged ∧
    dumpsMallocRow.decl = dumpsMallocDecl ∧
    dumpsMallocDecl.params = [Ty.usize] ∧
    dumpsMallocDecl.ret = .optional (.ptr false .opaque) ∧
    dumpsFreeDecl.wf = true ∧
    dumpsFreeDecl.params = [.optional (.ptr false .opaque)] ∧
    dumpsFreeDecl.ret = Ty.unit := by
  refine ⟨?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl, ?_, externCallOracleBoundary 1000⟩
    · decide
    · refine ⟨⟨.platformAllocatorLibc,
          "malloc/free and the platform allocator satisfy the M1 local allocation and free contract"⟩,
        ?_, rfl, rfl⟩
      simp [Zjson.MemoryBridge.externalAssumptions]
  · decide

theorem fused_zigolean_tiny_materialize_external_discharge :
    fusedTinyMaterializeRow.Discharged ∧
    fusedTinyMaterializeRow.decl = tinyMaterializeDecl ∧
    fusedTinyMaterializeRow.decl.params = [.manyPtr true Ty.u8, Ty.u64] ∧
    fusedTinyMaterializeRow.decl.ret = .optional (.ptr false pyObjectTy) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  refine ⟨?_, rfl, rfl, ?_, externCallOracleBoundary 1000⟩
  · decide
  · refine ⟨⟨.cpythonInterpreter,
        "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline"⟩,
      ?_, rfl, rfl⟩
    simp [Zjson.MemoryBridge.externalAssumptions]

theorem dom_PyUnicode_New_external_discharge :
    domPyUnicodeNewRow.Discharged ∧
    domPyUnicodeNewRow.decl = pyUnicodeNewDecl ∧
    pyUnicodeNewDecl.params = [Ty.isize, Ty.u32] ∧
    pyUnicodeNewDecl.ret = .optional (.ptr false layoutPyObjectTy) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  refine ⟨?_, rfl, rfl, ?_, externCallOracleBoundary 1000⟩
  · decide
  · refine ⟨⟨.cpythonInterpreter,
        "CPython 3.12 executes the modeled C-API calls with the pinned layouts and refcount/exception discipline"⟩,
      ?_, rfl, rfl⟩
    simp [Zjson.MemoryBridge.externalAssumptions]

theorem externalBoundaryDischarge_witness :
    (∃ o : ExternOracle,
      o.call 1000 [] Heap.empty = some (.ok (.scalar (.int false 64 7), Heap.empty))) ∧
    dumpsMallocDecl.wf = true ∧ leanllvmJsonUtf8Decl.wf = true ∧
    tinyMaterializeDecl.wf = true ∧ pyUnicodeNewDecl.wf = true := by
  refine ⟨⟨⟨fun _ _ _ => some (.ok (.scalar (.int false 64 7), Heap.empty))⟩, rfl⟩,
    ?_, ?_, ?_, ?_⟩ <;> decide

end Zjson.Theory.ZigSubset.SourceClosure
