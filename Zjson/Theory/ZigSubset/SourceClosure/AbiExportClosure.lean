/-
Source closure of the `callconv(.c)` and `@export` ABI metadata rows.

This module pins the exact `comptime` export block
(`python/src/zigolean_fused_ext.zig:1590-1598`), source-encodes it together
with the fused `materialize` adapter, proves the exported function's C-ABI
export declaration and program well-formedness, and witnesses value-level
export dispatch through the declared symbol name. The machine C ABI and linker
lowering remain external boundaries.
-/
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

/-! ## Exact source pin -/

def abiExportBlockSourceText : String :=
  "comptime {\n" ++
  "    // Hidden: the extension links the call statically, and the symbol stays out\n" ++
  "    // of the dynamic table so the retained module's PLT layout is unchanged.\n" ++
  "    @export(&materialize, .{\n" ++
  "        .name = \"zigolean_fused_materialize\",\n" ++
  "        .linkage = .strong,\n" ++
  "        .visibility = .hidden,\n" ++
  "    });\n" ++
  "}\n"

def abiExportSha256 : String :=
  "72bd95eb777e1a8126e8035ae02df9f30fcad5cbcc90c58fcb6c02fce3f43a28"

def abiExportPins : List SourcePin :=
  [ ⟨"materialize_export", "python/src/zigolean_fused_ext.zig", 1590, 1598,
      abiExportBlockSourceText, abiExportSha256⟩ ]

private def abiExportDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem abiExportPins_count : abiExportPins.length = 1 := by
  decide

theorem abiExportPins_digests :
    abiExportPins.all (fun p => abiExportDigestShape p.sha256) = true := by
  decide

#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  for p in abiExportPins do
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"AbiExportClosure source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"AbiExportClosure source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"AbiExportClosure source pins: {abiExportPins.length} slices, all occur verbatim at their recorded line ranges"

/-! ## Encoded export declaration and program -/

def materializeExportDecl : ExportDecl :=
  { name := "zigolean_fused_materialize",
    target := 0,
    linkage := .strong,
    visibility := .hidden }

def materializeExportProgram : Program :=
  { materializeProgram with exports := [materializeExportDecl] }

private def abiExportCtx : EncCtx := materializeCtx

theorem materializeFunc_callconv_c : materializeFunc.callconv = .c := by
  rfl

theorem materializeExport_abiOK :
    materializeFunc.params.all (fun x => x.ty.cAbiOK) = true ∧
      materializeFunc.ret.cAbiOK = true := by
  decide

theorem materializeExport_target :
    materializeExportProgram.export? "zigolean_fused_materialize" =
      some materializeExportDecl := by
  simp [Program.export?, materializeExportProgram, materializeExportDecl]

theorem materializeExport_exportDecl_wf :
    ExportDecl.wf materializeExportProgram materializeExportDecl = true := by
  decide

theorem materializeExport_program_wf :
    materializeExportProgram.wf = true := by
  decide

#guard (match encodeSourceExt? abiExportCtx
    (materializeSourceText ++ "\n" ++ abiExportBlockSourceText) with
  | some p =>
      p.funcs == [materializeFunc] &&
        p.exports == [materializeExportDecl] &&
        p.externs == [materializeInnerDecl] &&
        p.asserts.isEmpty &&
        p.entry == materializeExportProgram.entry &&
        p.layout == materializeExportProgram.layout &&
        p.globals == materializeExportProgram.globals &&
        p.tables.isEmpty
  | none => false)

private def noCallconvSourceText : String :=
  "fn f() void {\n}\n"

#guard (match encodeSourceExt? abiExportCtx noCallconvSourceText with
  | some p => p.funcs.map (fun f => f.callconv) == [.zig]
  | none => false)

private def unknownTargetExportSource : String :=
  "fn f() void {\n}\ncomptime {\n    @export(&missing, .{\n" ++
  "        .name = \"x\",\n        .linkage = .strong,\n" ++
  "        .visibility = .hidden,\n    });\n}\n"

private def missingNameExportSource : String :=
  "fn f() void {\n}\ncomptime {\n    @export(&f, .{\n" ++
  "        .linkage = .strong,\n        .visibility = .hidden,\n" ++
  "    });\n}\n"

private def weakLinkageExportSource : String :=
  "fn f() void {\n}\ncomptime {\n    @export(&f, .{\n" ++
  "        .name = \"x\",\n        .linkage = .weak,\n" ++
  "        .visibility = .hidden,\n    });\n}\n"

#guard (match encodeSourceExt? abiExportCtx unknownTargetExportSource with
  | none => true
  | some _ => false)

#guard (match encodeSourceExt? abiExportCtx missingNameExportSource with
  | none => true
  | some _ => false)

#guard (match encodeSourceExt? abiExportCtx weakLinkageExportSource with
  | none => true
  | some _ => false)

/-! ## General well-formedness and export semantics -/

theorem program_wf_exports {p : Program} (h : p.wf = true) :
    p.exportsUnique = true ∧ p.exports.all (ExportDecl.wf p) = true := by
  unfold Program.wf at h
  constructor <;> simp_all only [Bool.and_eq_true]

theorem exportDecl_wf_spec {p : Program} {e : ExportDecl}
    (h : ExportDecl.wf p e = true) :
    decide (e.name.length > 0) = true ∧
      ∃ f, p.func? e.target = some f ∧ f.callconv = .c ∧
        f.params.all (fun x => x.ty.cAbiOK) = true ∧ f.ret.cAbiOK = true := by
  unfold ExportDecl.wf at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hname, hrest⟩
  refine ⟨hname, ?_⟩
  cases hlook : p.func? e.target with
  | none =>
      rw [hlook] at hrest
      dsimp only at hrest
      exact absurd hrest (by decide)
  | some f =>
      rw [hlook] at hrest
      dsimp only at hrest
      rw [Bool.and_eq_true] at hrest
      rcases hrest with ⟨hcc, hrem⟩
      rw [Bool.and_eq_true] at hrem
      rcases hrem with ⟨hparams, hret⟩
      refine ⟨f, rfl, ?_, hparams, hret⟩
      cases hcv : f.callconv with
      | c => rfl
      | zig =>
          rw [hcv] at hcc
          dsimp only at hcc
          exact absurd hcc (by decide)

theorem runExportFrom_eq_call {p : Program} {o : ExternOracle} {fuel : Nat}
    {name : String} {e : ExportDecl} {args : List Val} {st : State}
    (h : p.export? name = some e) :
    runExportFrom p o fuel name args st =
      call p.withoutExports o fuel e.target args st := by
  simp [runExportFrom, h]

theorem runExportFrom_missing {p : Program} {o : ExternOracle} {fuel : Nat}
    {name : String} {args : List Val} {st : State}
    (h : p.export? name = none) :
    runExportFrom p o fuel name args st = .fault (.missingExport name) := by
  simp [runExportFrom, h]

/-! ## Concrete exported witnesses -/

theorem materializeExportProgram_withoutExports :
    materializeExportProgram.withoutExports = materializeProgram := by
  rfl

theorem materializeExport_success_witness :
    runExportFrom materializeExportProgram materializeSuccessOracle 100
        "zigolean_fused_materialize"
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok materializeSuccessPayload materializeStartState := by
  have hExport :
      materializeExportProgram.export? "zigolean_fused_materialize" =
        some materializeExportDecl := by
    simp [Program.export?, materializeExportProgram, materializeExportDecl]
  rw [runExportFrom_eq_call hExport]
  rw [materializeExportProgram_withoutExports]
  exact materialize_success_witness

theorem materializeExport_error_witness_code_zero :
    runExportFrom materializeExportProgram (materializeErrorOracle 0) 100
        "zigolean_fused_materialize"
        [materializeDocVal, materializeNVal, materializeOutVal]
        materializeStartState =
      .ok (.opt (.ptr false sinkPyObjectTy) none)
        { materializeStartState with
          heap := materializeOutcomeHeap materializeStartState.heap
            materializeOutPtr 102 0 0 } := by
  have hExport :
      materializeExportProgram.export? "zigolean_fused_materialize" =
        some materializeExportDecl := by
    simp [Program.export?, materializeExportProgram, materializeExportDecl]
  rw [runExportFrom_eq_call hExport]
  rw [materializeExportProgram_withoutExports]
  exact materialize_error_witness_code_zero

/-! ## Negative controls -/

def abiExportFunc : Func :=
  { span := materializeFunc.span,
    id := 0,
    params := [⟨materializeFunc.span, 0, Ty.u64⟩],
    ret := .unit,
    body := .ret materializeFunc.span (.unitLit materializeFunc.span),
    callconv := .c }

def tinyExportProgram : Program :=
  { funcs := [abiExportFunc],
    externs := [],
    asserts := [],
    entry := 0,
    layout := [],
    globals := [],
    tables := [],
    exports := [materializeExportDecl] }

def nonCExportProgram : Program :=
  { tinyExportProgram with
      funcs := [{ abiExportFunc with callconv := .zig }] }

def missingTargetExportProgram : Program :=
  { tinyExportProgram with
      exports := [{ materializeExportDecl with target := 7 }] }

def duplicateExportProgram : Program :=
  { tinyExportProgram with
      exports := [materializeExportDecl, materializeExportDecl] }

def nonAbiExportProgram : Program :=
  { tinyExportProgram with
      funcs := [{ abiExportFunc with
        params := [⟨materializeFunc.span, 0, .slice true Ty.u8⟩] }] }

theorem witness_runExport_missing_fault :
    runExportFrom materializeExportProgram materializeSuccessOracle 100
        "not_exported" [] materializeStartState =
      .fault (.missingExport "not_exported") := by
  apply runExportFrom_missing
  simp [Program.export?, materializeExportProgram, materializeExportDecl]

theorem witness_nonCExport_wf_false :
    nonCExportProgram.wf = false := by
  decide

theorem witness_missingTargetExport_wf_false :
    missingTargetExportProgram.wf = false := by
  decide

theorem witness_duplicateExport_wf_false :
    duplicateExportProgram.wf = false := by
  decide

theorem witness_nonAbiExport_wf_false :
    nonAbiExportProgram.wf = false := by
  decide

#print axioms abiExportPins_count
#print axioms abiExportPins_digests
#print axioms materializeFunc_callconv_c
#print axioms materializeExport_abiOK
#print axioms materializeExport_target
#print axioms materializeExport_exportDecl_wf
#print axioms materializeExport_program_wf
#print axioms program_wf_exports
#print axioms exportDecl_wf_spec
#print axioms runExportFrom_eq_call
#print axioms runExportFrom_missing
#print axioms materializeExportProgram_withoutExports
#print axioms materializeExport_success_witness
#print axioms materializeExport_error_witness_code_zero
#print axioms witness_runExport_missing_fault
#print axioms witness_nonCExport_wf_false
#print axioms witness_missingTargetExport_wf_false
#print axioms witness_duplicateExport_wf_false
#print axioms witness_nonAbiExport_wf_false

end Zjson.Theory.ZigSubset.SourceClosure
