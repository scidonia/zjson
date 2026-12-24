/-
Source-anchor preflight and axiom census for the source-closure modules. The
`#eval` checks verify that every pinned source snippet and every current
`WallRow` anchor occurs verbatim in the working Zig files; the wall manifest is
empty after the Z0 discharge, and the three retired Z0 anchors are checked in
`FloatExternalDischarges.lean`. A missing anchor fails elaboration. This is a
source-text preflight, not a Zig parser or semantics.
-/
import Zjson.Theory.ZigSubset.SourceClosure.OptionBits
import Zjson.Theory.ZigSubset.SourceClosure.Noncharacter
import Zjson.Theory.ZigSubset.SourceClosure.Walls
import Zjson.Theory.ZigSubset.SourceClosure.ParserRunCatchSwitchClosure
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.ComptimeTables
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures
import Zjson.Theory.ZigSubset.SourceClosure.DigitOps
import Zjson.Theory.ZigSubset.SourceClosure.Hex4
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields
import Zjson.Theory.ZigSubset.SourceClosure.ErrorFlow
import Zjson.Theory.ZigSubset.SourceClosure.PolicyCheck
import Zjson.Theory.ZigSubset.SourceClosure.NeLit
import Zjson.Theory.ZigSubset.SourceClosure.SpecialMask
import Zjson.Theory.ZigSubset.SourceClosure.HasNonchar
import Zjson.Theory.ZigSubset.SourceClosure.NumGrammar
import Zjson.Theory.ZigSubset.SourceClosure.ReduceOr
import Zjson.Theory.ZigSubset.SourceClosure.RejectOf
import Zjson.Theory.ZigSubset.SourceClosure.Utf8Tail
import Zjson.Theory.ZigSubset.SourceClosure.AsciiScan
import Zjson.Theory.ZigSubset.SourceClosure.ShortUtf8
import Zjson.Theory.ZigSubset.SourceClosure.WalkLeaves
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.SkipWs
import Zjson.Theory.ZigSubset.SourceClosure.TailClose
import Zjson.Theory.ZigSubset.SourceClosure.FindClose
import Zjson.Theory.ZigSubset.SourceClosure.DecimalDigitCount
import Zjson.Theory.ZigSubset.SourceClosure.TinyParser
import Zjson.Theory.ZigSubset.SourceClosure.Features
import Zjson.Theory.ZigSubset.SourceClosure.FeatureForms
import Zjson.Theory.ZigSubset.SourceClosure.BuilderScalars
import Zjson.Theory.ZigSubset.SourceClosure.ExternDecls
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.LayoutClosure
import Zjson.Theory.ZigSubset.SourceClosure.IntFromBoolClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.Theory.ZigSubset.SourceClosure.StdPointerClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdMemOrderClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdFmtParseIntClosure
import Zjson.Theory.ZigSubset.SourceClosure.BufferBaseClosure
import Zjson.Theory.ZigSubset.SourceClosure.BufferAppendClosure
import Zjson.Theory.ZigSubset.SourceClosure.BufferShortFloatClosure
import Zjson.Theory.ZigSubset.SourceClosure.MaterializeClosure
import Zjson.Theory.ZigSubset.SourceClosure.AbiExportClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdAlignStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.StdMathClosure
import Zjson.Theory.ZigSubset.SourceClosure.CompoundAssignClosure
import Zjson.Theory.ZigSubset.SourceClosure.SliceForClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8CleanupClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkStatusStoreClosure
import Zjson.Theory.ZigSubset.SourceClosure.JsonSurfaceErrorFlowClosure
import Zjson.Theory.ZigSubset.SourceClosure.OwnerGrowClosure
import Zjson.Theory.ZigSubset.SourceClosure.SinkKeyCatchPointerClosure
import Zjson.Theory.ZigSubset.SourceClosure.InlineForClosure
import Zjson.Theory.ZigSubset.SourceClosure.ValidUtf8FailSigClosure

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.Encoder

private def anchorsPresent (source : String) (anchors : List String) : Bool :=
  anchors.all (fun (a : String) => a.length > 0 && (source.splitOn a).length > 1)

/-- Exact anchors for `Options.fromBits` in `python/src/zigolean_dumps.zig`. -/
private def optionSourceAnchors : List String :=
  [ "pub const opt_indent_2: u64 = 1;",
    "pub const opt_non_str_keys: u64 = 4;",
    "pub const opt_sort_keys: u64 = 32;",
    "pub const opt_strict_integer: u64 = 64;",
    "pub const opt_append_newline: u64 = 1024;",
    "pub fn fromBits(bits: u64) Options {",
    ".indent_2 = bits & opt_indent_2 != 0,",
    ".non_str_keys = bits & opt_non_str_keys != 0,",
    ".sort_keys = bits & opt_sort_keys != 0,",
    ".strict_integer = bits & opt_strict_integer != 0,",
    ".append_newline = bits & opt_append_newline != 0,",
    optionsFromBitsSourceText ]

/-- Exact anchors for `isNoncharacter` in
`python/src/zigolean_fused_ext.zig`. -/
private def noncharacterSourceAnchors : List String :=
  [ "fn isNoncharacter(cp: u32) bool {",
    "return (cp >= 0xFDD0 and cp <= 0xFDEF) or (cp & 0xFFFE) == 0xFFFE;",
    isNoncharacterSourceText ]

/-- Additional anchor expectations named by the source-gap inventory, file by
file. -/
private def dumpsInventoryAnchors : List String :=
  [ "opt_indent_2", "@intFromPtr", "std.fmt", "@memset", "fromBits" ]

private def fusedInventoryAnchors : List String :=
  [ "@Vector", "const token_end", "defer", "@memset", "isNoncharacter" ]

#eval do
  let dumps ← IO.FS.readFile "python/src/zigolean_dumps.zig"
  if anchorsPresent dumps optionSourceAnchors then
    IO.println s!"SourceClosure option anchors: all {optionSourceAnchors.length} occur in python/src/zigolean_dumps.zig"
  else
    let missing := optionSourceAnchors.filter
      (fun (a : String) => a.length == 0 || (dumps.splitOn a).length == 1)
    throw (IO.userError s!"SourceClosure option anchors missing: {missing}")
  let ext ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  if anchorsPresent ext noncharacterSourceAnchors then
    IO.println s!"SourceClosure noncharacter anchors: all {noncharacterSourceAnchors.length} occur in python/src/zigolean_fused_ext.zig"
  else
    let missing := noncharacterSourceAnchors.filter
      (fun (a : String) => a.length == 0 || (ext.splitOn a).length == 1)
    throw (IO.userError s!"SourceClosure noncharacter anchors missing: {missing}")
  if anchorsPresent dumps dumpsInventoryAnchors then
    IO.println s!"SourceClosure inventory anchors (dumps): all {dumpsInventoryAnchors.length} occur"
  else
    let missing := dumpsInventoryAnchors.filter
      (fun (a : String) => a.length == 0 || (dumps.splitOn a).length == 1)
    throw (IO.userError s!"SourceClosure inventory anchors missing in dumps: {missing}")
  if anchorsPresent ext fusedInventoryAnchors then
    IO.println s!"SourceClosure inventory anchors (fused): all {fusedInventoryAnchors.length} occur"
  else
    let missing := fusedInventoryAnchors.filter
      (fun (a : String) => a.length == 0 || (ext.splitOn a).length == 1)
    throw (IO.userError s!"SourceClosure inventory anchors missing in fused_ext: {missing}")
  if !wallRows.isEmpty then
    throw (IO.userError s!"SourceClosure wallRows is nonempty: {wallRows.length} rows; expected empty manifest")
  if !z0WallRowSpans.isEmpty then
    throw (IO.userError s!"SourceClosure z0WallRowSpans is nonempty: {z0WallRowSpans.length} rows; expected empty manifest")
  for r in wallRows do
    let src ← IO.FS.readFile r.source
    if r.lineAnchor.length == 0 || (src.splitOn r.lineAnchor).length ≤ 1 then
      throw (IO.userError s!"SourceClosure wall anchor missing: {r.source} :: {r.lineAnchor}")
  IO.println s!"SourceClosure wall rows: {wallRows.length} rows (empty manifest; retired Z0 anchors are checked by FloatExternalDischarges.lean)"
  for p in sourcePins ++ stdPointerClosurePins ++ stdMemOrderPins ++
      parseIntPins ++
      bufferBasePins ++ stdAlignStorePins ++ stdMathClosurePins ++
      compoundAssignPins ++ materializePins ++ abiExportPins ++
      appendBytePins ++ appendShortFloatPins ++
      sliceForPins ++ validUtf8CleanupPins ++ sinkStatusStorePins ++
      jsonSurfaceErrorFlowPins ++ ownerGrowPins ++ sinkKeyPointerPins ++
      inlineForPins ++ validUtf8FailSigPins ++ parserRunCatchSwitchPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"SourceClosure source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"SourceClosure source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"SourceClosure source pins: {(sourcePins ++ stdPointerClosurePins ++ stdMemOrderPins ++ parseIntPins ++ bufferBasePins ++ stdAlignStorePins ++ stdMathClosurePins ++ compoundAssignPins ++ materializePins ++ abiExportPins ++ appendBytePins ++ appendShortFloatPins ++ sliceForPins ++ validUtf8CleanupPins ++ sinkStatusStorePins ++ jsonSurfaceErrorFlowPins ++ ownerGrowPins ++ sinkKeyPointerPins ++ inlineForPins ++ validUtf8FailSigPins ++ parserRunCatchSwitchPins).length} slices, all occur verbatim at their recorded line ranges"
  for p in fusedBoundaryPins do
    let src ← IO.FS.readFile p.path
    if p.sourceText.length == 0 || (src.splitOn p.sourceText).length ≤ 1 then
      throw (IO.userError s!"fused boundary source pin missing: {p.symbol} in {p.path}")
    let before := (src.splitOn p.sourceText).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (p.sourceText.toList.filter (fun c => c = '\n')).length
    if p.startLine = 0 || p.endLine < p.startLine ||
        nlBefore + 1 ≠ p.startLine || p.startLine + nlIn - 1 ≠ p.endLine then
      throw (IO.userError s!"fused boundary source pin line mismatch: {p.symbol} in {p.path}: expected {p.startLine}-{p.endLine}")
  IO.println s!"Fused boundary source pins: {fusedBoundaryPins.length} slices, all occur verbatim at their recorded line ranges"

/-- A missing-global negative control for the C5 well-formedness contract. -/
def optionsFromBitsProgramNoGlobals : Program :=
  { optionsFromBitsProgram with globals := [] }

theorem witness_optionsFromBits_missing_globals_wf_false :
    optionsFromBitsProgramNoGlobals.wf = false := by
  decide

/-- A non-square scalar global rejected by the C2 well-formedness contract. -/
theorem witness_globalDecl_bool2_wf_false :
    (GlobalDecl.mk "g" .bool 2).wf = false := by
  decide

/-- C1 concrete bitwise-and witness: 0x41 & 0x0F = 1. -/
theorem witness_evalBin_bitAnd_8 :
    evalBin .bitAnd (Val.scalar (.int false 8 0x41))
      (Val.scalar (.int false 8 0x0F)) =
      .ok (.scalar (.int false 8 1)) := by
  have h := (evalBin_unsigned_bit_spec 8 0x41 0x0F
    (by decide) (by decide) (by decide)).1
  have hland : (0x41 &&& 0x0F : Nat) = 1 := by decide
  simpa [hland] using h

/-- C1 shift boundary witness: shift count 8 at width 8 faults overflow. -/
theorem witness_evalBin_shl_overflow_8 :
    evalBin .shl (Val.scalar (.int false 8 1))
      (Val.scalar (.int false 8 8)) = .error .overflow := by
  have h := evalBin_unsigned_bit_spec 8 1 8
    (by decide) (by decide) (by decide)
  exact h.2.2.2.2.1 (by decide)

/-- C1 bitwise-not witness: ~0 at width 8 is 255. -/
theorem witness_evalUn_bitNot_0 :
    evalUn .bitNot (Val.scalar (.int false 8 0)) =
      .ok (.scalar (.int false 8 255)) := by
  simpa using evalUn_bitNot_spec 8 0 (by decide) (by decide)

/-- C2 positive global lookup witness. -/
private def witnessGlobalProgram : Program :=
  { funcs := [], externs := [], asserts := [], entry := 0, layout := [],
    globals := [⟨"g", Ty.u64, 7⟩] }

theorem witness_comptimeConst_g7 :
    runTask witnessGlobalProgram ExternOracle.never 1
        (.expr initialState
          (.comptimeConst (Zjson.Core.Span.mk 0 1) Ty.u64 "g")) =
      .ev (.ok (.scalar (.int false 64 7)) initialState) := by
  have hfind : witnessGlobalProgram.globals.find? (fun d => d.name == "g") =
      some ⟨"g", Ty.u64, 7⟩ := by
    simp [witnessGlobalProgram]
  refine comptimeConst_eval_global witnessGlobalProgram ExternOracle.never 0
    initialState (Zjson.Core.Span.mk 0 1) Ty.u64 "g"
    ⟨"g", Ty.u64, 7⟩ (.scalar (.int false 64 7)) hfind rfl ?_
  simp [Val.ofIntAt?, SVal.ofIntAt?]

/-- C2 negative unbound-global witness: empty table faults unmodeledComptime. -/
theorem witness_comptimeConst_missing_fault :
    runTask optionsFromBitsProgramNoGlobals ExternOracle.never 1
        (.expr initialState
          (.comptimeConst (Zjson.Core.Span.mk 0 1) Ty.u64 "missing")) =
      .ev (.fault (.unmodeledComptime "missing")) := by
  rw [runTask.eq_def]
  simp [optionsFromBitsProgramNoGlobals, optionsFromBitsProgram]

/-- C3 concrete mask-equivalence cases (positive and negative). -/
theorem witness_and_fffe_cases :
    (0xFFFE &&& 0xFFFE = 0xFFFE) ∧
    (0xFFFF &&& 0xFFFE = 0xFFFE) ∧
    (0x1FFFE &&& 0xFFFE = 0xFFFE) ∧
    (0 &&& 0xFFFE ≠ 0xFFFE) ∧
    (0xFDD0 &&& 0xFFFE ≠ 0xFFFE) ∧
    (0xFFFD &&& 0xFFFE ≠ 0xFFFE) ∧
    (0x10000 &&& 0xFFFE ≠ 0xFFFE) := by decide

/-- C4 concrete IsNoncharacter truth-table witnesses. -/
theorem witness_isNoncharacter_values :
    LeanLLVM.JSON.IsNoncharacter 0xFDD0 = true ∧
    LeanLLVM.JSON.IsNoncharacter 0xFDEF = true ∧
    LeanLLVM.JSON.IsNoncharacter 0xFDF0 = false ∧
    LeanLLVM.JSON.IsNoncharacter 0xFFFE = true ∧
    LeanLLVM.JSON.IsNoncharacter 0xFFFF = true ∧
    LeanLLVM.JSON.IsNoncharacter 0x10000 = false := by decide

/-- Concrete C6 witness at bits 65 (indent_2 and strict_integer set). -/
theorem witness_optionsFromBits_bits65 :
    ∃ v st, runRaw optionsFromBitsProgram ExternOracle.never 32
        [Val.scalar (.int false 64 65)] = .ok v st ∧
      decodeSourceOptions v = some (SourceOptions.fromBits 65) ∧
      (decodeSourceOptions v).map SourceOptions.toModel =
        some (Zjson.Python.Dumps.Options.ofBits 65) :=
  optionsFromBits_program_denotation 65 (by decide)

/-- Concrete C8 witness at the first noncharacter U+FDD0. -/
theorem witness_isNoncharacter_0xFDD0 :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0xFDD0)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0xFDD0)) :=
  isNoncharacter_program_denotation 0xFDD0 (by decide)

/-- C6 concrete witnesses at the remaining ledger bit words. -/
theorem witness_optionsFromBits_bits0 :
    ∃ v st, runRaw optionsFromBitsProgram ExternOracle.never 32
        [Val.scalar (.int false 64 0)] = .ok v st ∧
      decodeSourceOptions v = some (SourceOptions.fromBits 0) ∧
      (decodeSourceOptions v).map SourceOptions.toModel =
        some (Zjson.Python.Dumps.Options.ofBits 0) :=
  optionsFromBits_program_denotation 0 (by decide)

theorem witness_optionsFromBits_bits16 :
    ∃ v st, runRaw optionsFromBitsProgram ExternOracle.never 32
        [Val.scalar (.int false 64 16)] = .ok v st ∧
      decodeSourceOptions v = some (SourceOptions.fromBits 16) ∧
      (decodeSourceOptions v).map SourceOptions.toModel =
        some (Zjson.Python.Dumps.Options.ofBits 16) :=
  optionsFromBits_program_denotation 16 (by decide)

theorem witness_optionsFromBits_bits1024 :
    ∃ v st, runRaw optionsFromBitsProgram ExternOracle.never 32
        [Val.scalar (.int false 64 1024)] = .ok v st ∧
      decodeSourceOptions v = some (SourceOptions.fromBits 1024) ∧
      (decodeSourceOptions v).map SourceOptions.toModel =
        some (Zjson.Python.Dumps.Options.ofBits 1024) :=
  optionsFromBits_program_denotation 1024 (by decide)

/-- C6 negative decode witnesses: a non-struct value and a malformed struct yield none. -/
theorem witness_decodeSourceOptions_wrong_shape :
    decodeSourceOptions (.scalar (.bool true)) = none := by
  rfl

theorem witness_decodeSourceOptions_malformed_struct :
    decodeSourceOptions
      (.strct .unit [("indent_2", .scalar (.bool true))]) = none := by
  simp [decodeSourceOptions, lookupPair?]

/-- C7 negative control: a signed i32 parameter is rejected by Program.wf. -/
private def signedIsNoncharacterProgram : Program :=
  { isNoncharacterProgram with
      funcs := [{ isNoncharacterFunc with
        params := [⟨Zjson.Core.Span.mk 0 8, 0, Ty.int true 32⟩] }] }

theorem witness_isNoncharacter_signed_param_wf_false :
    signedIsNoncharacterProgram.wf = false := by
  decide

/-- C8 concrete truth/false/mask-boundary witnesses. -/
theorem witness_isNoncharacter_0x41 :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0x41)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0x41)) :=
  isNoncharacter_program_denotation 0x41 (by decide)

theorem witness_isNoncharacter_0xFDEF :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0xFDEF)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0xFDEF)) :=
  isNoncharacter_program_denotation 0xFDEF (by decide)

theorem witness_isNoncharacter_0xFDF0 :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0xFDF0)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0xFDF0)) :=
  isNoncharacter_program_denotation 0xFDF0 (by decide)

theorem witness_isNoncharacter_0xFFFE :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0xFFFE)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0xFFFE)) :=
  isNoncharacter_program_denotation 0xFFFE (by decide)

theorem witness_isNoncharacter_0xFFFF :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0xFFFF)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0xFFFF)) :=
  isNoncharacter_program_denotation 0xFFFF (by decide)

theorem witness_isNoncharacter_0x10000 :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0x10000)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0x10000)) :=
  isNoncharacter_program_denotation 0x10000 (by decide)

theorem witness_isNoncharacter_0x1FFFE :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0x1FFFE)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0x1FFFE)) :=
  isNoncharacter_program_denotation 0x1FFFE (by decide)

theorem witness_isNoncharacter_0x10FFFF :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0x10FFFF)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0x10FFFF)) :=
  isNoncharacter_program_denotation 0x10FFFF (by decide)

theorem witness_isNoncharacter_0x110000 :
    ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
        [Val.scalar (.int false 32 0x110000)] = .ok v st ∧
      v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter 0x110000)) :=
  isNoncharacter_program_denotation 0x110000 (by decide)

#print axioms and_lt_two_pow
#print axioms ty_beq_self
#print axioms evalBin_unsigned_bit_spec
#print axioms evalUn_bitNot_spec
#print axioms comptimeConst_eval_global
#print axioms Expr.wf_comptimeConst
#print axioms and_fffe_eq_iff
#print axioms isNoncharacter_bridge
#print axioms optionsFromBits_program_wf
#print axioms optionsFromBits_program_denotation
#print axioms isNoncharacter_program_wf
#print axioms isNoncharacter_program_denotation
#print axioms wallRows_empty
#print axioms z0WallRowSpans_empty
#print axioms wallRowZ0Features_empty
#print axioms Ty.eq_sound
#print axioms Ty.eq_refl
#print axioms Ty.eq_iff
#print axioms Val.eq_sound
#print axioms Val.eq_refl
#print axioms Val.eq_iff
#print axioms runTask_expr_local
#print axioms runTask_expr_intLit
#print axioms runTask_expr_binop
#print axioms runTask_args_nil
#print axioms runTask_args_cons
#print axioms runTask_expr_structLit
#print axioms runTask_stmt_ret
#print axioms runTask_defers_nil_succ
#print axioms runTask_stmt_block_returned
#print axioms runTask_call_returned
#print axioms witness_optionsFromBits_missing_globals_wf_false
#print axioms witness_globalDecl_bool2_wf_false
#print axioms witness_evalBin_bitAnd_8
#print axioms witness_evalBin_shl_overflow_8
#print axioms witness_evalUn_bitNot_0
#print axioms witness_comptimeConst_g7
#print axioms witness_comptimeConst_missing_fault
#print axioms witness_and_fffe_cases
#print axioms witness_isNoncharacter_values
#print axioms witness_optionsFromBits_bits65
#print axioms witness_optionsFromBits_bits0
#print axioms witness_optionsFromBits_bits16
#print axioms witness_optionsFromBits_bits1024
#print axioms witness_decodeSourceOptions_wrong_shape
#print axioms witness_decodeSourceOptions_malformed_struct
#print axioms witness_isNoncharacter_signed_param_wf_false
#print axioms witness_isNoncharacter_0xFDD0
#print axioms witness_isNoncharacter_0x41
#print axioms witness_isNoncharacter_0xFDEF
#print axioms witness_isNoncharacter_0xFDF0
#print axioms witness_isNoncharacter_0xFFFE
#print axioms witness_isNoncharacter_0xFFFF
#print axioms witness_isNoncharacter_0x10000
#print axioms witness_isNoncharacter_0x1FFFE
#print axioms witness_isNoncharacter_0x10FFFF
#print axioms witness_isNoncharacter_0x110000
#print axioms wallRows_length
#print axioms hexConst_source_init_denotation
#print axioms tokenEnd_source_init_denotation
#print axioms hexNibble_source_init_denotation
#print axioms escapeTable_source_init_denotation
#print axioms pow10Fused_source_init_denotation
#print axioms pow10Fused_bits_are_ieee
#print axioms witness_pow10Fused_table
#print axioms Zjson.Theory.ZigSubset.SourceClosure.leanllvmJsonUtf8Decl_wf
#print axioms Zjson.Theory.ZigSubset.SourceClosure.llzigBodyScanDecl_wf
#print axioms Zjson.Theory.ZigSubset.SourceClosure.tinyMaterializeDecl_wf
#print axioms Zjson.Theory.ZigSubset.SourceClosure.fusedBoundaryPins_count
#print axioms Zjson.Theory.ZigSubset.SourceClosure.fusedBoundaryPins_digests
#print axioms Zjson.Theory.ZigSubset.SourceClosure.policyCheckGlobals_wf
#print axioms Zjson.Theory.ZigSubset.SourceClosure.policyCheck_program_wf
#print axioms Zjson.Theory.ZigSubset.SourceClosure.policyCheck_program_denotation
#print axioms Zjson.Theory.ZigSubset.SourceClosure.witness_policyCheck_early
#print axioms Zjson.Theory.ZigSubset.SourceClosure.witness_policyCheck_clean_scan
#print axioms Zjson.Theory.ZigSubset.SourceClosure.witness_policyCheck_noncharacter
#print axioms Zjson.Theory.ZigSubset.SourceClosure.failDom_resolve
#print axioms Zjson.Theory.ZigSubset.SourceClosure.scanError_resolve
#print axioms Zjson.Theory.ZigSubset.SourceClosure.scanError_denotation
#print axioms Zjson.Theory.ZigSubset.SourceClosure.encodeError_resolve
#print axioms Zjson.Theory.ZigSubset.SourceClosure.encodeError_denotation
#print axioms Zjson.Theory.ZigSubset.SourceClosure.witness_errorSet_union_order
#print axioms pyObject_layout_derived
#print axioms s1Carry_layout_derived
#print axioms s1Masks_layout_derived
#print axioms loadsLimits_layout_derived
#print axioms loadsError_layout_derived
#print axioms sinkComptimeAssertions_hold
#print axioms sink_sizeOf_S1Carry_holds
#print axioms sink_offsetOf_LoadsError_holds
#print axioms digitCount_program_wf
#print axioms digitCount_program_denotation
#print axioms Zjson.Theory.ZigSubset.SourceClosure.witness_scanError_members
#print axioms Zjson.Theory.ZigSubset.SourceClosure.witness_encodeError_members
#print axioms remainingUnsupported_nonempty
#print axioms sourcePins_count
#print axioms sourcePins_digests
#print axioms isWs_program_wf
#print axioms isWs_program_denotation
#print axioms isDigit_program_wf
#print axioms isDigit_program_denotation
#print axioms isRunEnd_program_wf
#print axioms isRunEnd_program_denotation
#print axioms needsEscape_program_wf
#print axioms needsEscape_program_denotation
#print axioms witness_sval_ofIntAt_f64_zero
#print axioms witness_sval_ofIntAt_f64_max
#print axioms witness_sval_ofIntAt_f64_out_of_range
#print axioms witness_globalDecl_f64_wf
#print axioms witness_tokenEndTable_wf
#print axioms witness_escapeTable_wf
#print axioms witness_isWs_true
#print axioms witness_isWs_false
#print axioms witness_isDigit_true
#print axioms witness_isDigit_false
#print axioms witness_isRunEnd_true
#print axioms witness_isRunEnd_false
#print axioms witness_needsEscape_true
#print axioms witness_needsEscape_false
#print axioms hex4At_program_wf
#print axioms hex4At_program_denotation
#print axioms sinkWalk_program_wf
#print axioms walkInvalid_program_denotation
#print axioms walkLimit_program_denotation
#print axioms fusedError_program_wf
#print axioms parserFail_program_denotation
#print axioms parserFailDepth_program_denotation
#print axioms neLit_program_wf
#print axioms neLit_program_denotation
#print axioms Ty.vector_wf_iff
#print axioms Ty.vector_eq_iff
#print axioms Val.vector_ty
#print axioms Val.vector_eq_iff
#print axioms vectorBoolNat_lt
#print axioms evalBin_vector_eq
#print axioms evalBin_vector_ne
#print axioms evalBin_vector_cmp
#print axioms evalBin_vector_bitwise
#print axioms evalCast_bitCast_vector_bool
#print axioms runTask_expr_splat
#print axioms specialMaskModel_lt
#print axioms specialMask_program_wf
#print axioms specialMask_program_denotation
#print axioms witness_specialMask_clean
#print axioms witness_specialMask_allControl
#print axioms witness_specialMask_quote0
#print axioms witness_specialMask_backslash31
#print axioms witness_specialMask_mixed
#print axioms witness_specialMask_clean_run
#print axioms witness_ty_vector_zero_lanes_wf_false
#print axioms witness_castOK_bitCast_vector32bool_u32
#print axioms witness_castOK_bitCast_vector32u8_u32_false
#print axioms hasNoncharByte_program_wf
#print axioms hasNoncharByte_program_denotation
#print axioms witness_hasNoncharByte_clean
#print axioms witness_hasNoncharByte_tail
#print axioms witness_hasNoncharByte_block
#print axioms numGrammar_program_wf
#print axioms numGrammar_program_denotation
#print axioms witness_numGrammar_accept_zero
#print axioms witness_numGrammar_accept_minus_zero
#print axioms witness_numGrammar_accept_three_digits
#print axioms witness_numGrammar_accept_fraction_exponent
#print axioms witness_numGrammar_accept_sixteen_digits
#print axioms witness_numGrammar_reject_leading_zero
#print axioms witness_numGrammar_reject_sign_only
#print axioms witness_numGrammar_reject_exponent_marker
#print axioms witness_ctz_zero_fuel
#print axioms witness_ctz_nonzero
#print axioms evalBin_wrap_spec
#print axioms ctzNatAux_lt_of_pos_width
#print axioms digitRun_program_wf
#print axioms digitRun_program_denotation
#print axioms digitValue_program_wf
#print axioms digitValue_program_denotation
#print axioms witness_digitRun_all_digits
#print axioms witness_digitRun_nondigit
#print axioms witness_digitValue_zero
#print axioms witness_digitValue_one
#print axioms witness_digitValue_len8
#print axioms vectorOrNat_lt
#print axioms runTask_expr_reduceOr
#print axioms witness_vectorOrNat_u8
#print axioms rejectOf_program_wf
#print axioms rejectOf_program_denotation
#print axioms witness_rejectOf_16
#print axioms witness_rejectOf_9
#print axioms witness_rejectOf_2
#print axioms witness_rejectOf_negative
#print axioms witness_rejectOf_program_16
#print axioms utf8TailComplete_program_wf
#print axioms utf8TailComplete_program_denotation
#print axioms witness_utf8TailComplete_empty
#print axioms witness_utf8TailComplete_ascii
#print axioms witness_utf8TailComplete_three_byte
#print axioms witness_utf8TailComplete_stray
#print axioms witness_utf8TailComplete_overlong_lead
#print axioms witness_utf8TailComplete_program_ascii
#print axioms isAscii_program_wf
#print axioms isAscii_program_denotation
#print axioms witness_isAscii_empty
#print axioms witness_isAscii_ascii
#print axioms witness_isAscii_high_block
#print axioms witness_isAscii_high_tail
#print axioms witness_isAscii_program_ascii
#print axioms utf8SeqLen_program_wf
#print axioms utf8SeqLen_program_denotation
#print axioms witness_utf8SeqLen_ascii
#print axioms witness_utf8SeqLen_four
#print axioms utf8SeqCp_program_wf
#print axioms utf8SeqCp_program_denotation
#print axioms witness_utf8SeqCp_ascii
#print axioms witness_utf8SeqCp_three
#print axioms unicodeWidth_program_wf
#print axioms unicodeWidth_program_denotation
#print axioms witness_unicodeWidth_clamp
#print axioms witness_unicodeWidth_ascii
#print axioms shortUtf8_program_wf
#print axioms shortUtf8_program_denotation
#print axioms witness_shortUtf8_model_empty
#print axioms witness_shortUtf8_model_ascii
#print axioms witness_shortUtf8_model_valid2
#print axioms witness_shortUtf8_model_valid3
#print axioms witness_shortUtf8_model_valid4
#print axioms witness_shortUtf8_model_bad_lead
#print axioms witness_shortUtf8_model_truncated
#print axioms witness_shortUtf8_model_e0_low
#print axioms witness_shortUtf8_model_ed_high
#print axioms witness_shortUtf8_model_bad_cont
#print axioms witness_shortUtf8_model_overmax
#print axioms witness_shortUtf8_program_ascii
#print axioms witness_shortUtf8_program_bad_lead
#print axioms walkFile_program_wf
#print axioms walkInvalidFile_program_denotation
#print axioms walkLimitFile_program_denotation
#print axioms runTask_expr_splatArray
#print axioms witness_arraySplat_eval
#print axioms fieldReadPtr_return
#print axioms witness_fieldRead_compoundAssign
#print axioms fieldInc_program_wf
#print axioms witness_fieldRead_offset8
#print axioms witness_fieldRead_pointerField_zero
#print axioms skipWs_program_wf
#print axioms skipWs_program_denotation
#print axioms tailClose_program_wf
#print axioms tailClose_program_denotation
#print axioms findCloseFunc_call_denotation
#print axioms findClose_program_wf
#print axioms findClose_program_denotation
#print axioms witness_findClose_immediate_quote
#print axioms witness_findClose_escaped_quote
#print axioms witness_findClose_block_crossing
#print axioms witness_findClose_tail_refusal
#print axioms decimalDigitCount_program_wf
#print axioms decimalDigitCount_program_denotation
#print axioms witness_decimalDigitCount_zero
#print axioms witness_decimalDigitCount_nine
#print axioms witness_decimalDigitCount_ten
#print axioms witness_decimalDigitCount_u64max
#print axioms tinyIsRunEnd_program_denotation
#print axioms tinySkipWs_program_wf
#print axioms tinySkipWs_program_denotation
#print axioms sinkCtx_source_refinement
#print axioms sinkFail_program_wf
#print axioms sinkFail_program_denotation
#print axioms sinkMaterialize_program_delegation
#print axioms sinkMaterialize_program_wf
#print axioms stdPointerClosurePins_count
#print axioms stdPointerClosurePins_digests
#print axioms cursorRoom_program_wf
#print axioms cursorRoom_program_denotation
#print axioms witness_cursorRoom_16
#print axioms longDigits_program_wf
#print axioms longDigits_program_denotation
#print axioms witness_longDigits_base0
#print axioms stdMemOrderPins_count
#print axioms stdMemOrderPins_digests
#print axioms byteOrderCode_byteLe
#print axioms memOrderLe_byteLe
#print axioms decimalWithin53_program_wf
#print axioms decimalWithin53_program_denotation
#print axioms decimalWithin64_program_wf
#print axioms decimalWithin64_program_denotation
#print axioms decimalWithin53_source_refines_intValueInRange
#print axioms decimalWithin64_source_refines_intKeyInRange
#print axioms witness_decimalWithin53_program_bounds
#print axioms witness_decimalWithin53_program_reject
#print axioms witness_decimalWithin53_program_minus
#print axioms witness_decimalWithin64_program_limits
#print axioms witness_stringLitAlloc_9007199254740991
#print axioms bufferBasePins_count
#print axioms bufferBasePins_digests
#print axioms bufferBase_program_wf
#print axioms addrOfField_ok_spec
#print axioms addrOfField_eval_ok
#print axioms addrOfField_wf_iff
#print axioms bufferBase_program_denotation
#print axioms bufferBase_storage_within_alloc
#print axioms witness_addrOfField_usize
#print axioms witness_bufferBase_heapNull
#print axioms witness_bufferBase_heapPresent
#print axioms stdAlignStorePins_count
#print axioms stdAlignStorePins_digests
#print axioms storeWord_program_wf
#print axioms storeWord_program_denotation
#print axioms parserHeapWrite_lookup_other
#print axioms parserHeapWrite_byte_other
#print axioms parserHeapWrite_byte_outside
#print axioms parserHeapWrite_initialized_inside
#print axioms parserHeapWrite_preserves_live_other
#print axioms witness_storeWord_little_endian
#print axioms stdMathClosurePins_count
#print axioms stdMathClosurePins_digests
#print axioms noParentGlobal_wf
#print axioms noParentProgram_globals_wf
#print axioms witness_no_parent_global_value
#print axioms sinkMaxInt_valueExpr_eval
#print axioms sinkMaxInt_stmt_denotation
#print axioms witness_maxInt_i64_coerces_u64
#print axioms witness_sinkMaxInt_guard_false_zero
#print axioms compoundAssignPins_count
#print axioms compoundAssignPins_digests
#print axioms bufferLenAdd_program_wf
#print axioms parserInc_program_wf
#print axioms bufferLenAdd_program_denotation
#print axioms bufferLenAdd_program_overflow
#print axioms parserInc_program_denotation
#print axioms parserInc_program_overflow
#print axioms witness_bufferLenAdd_success
#print axioms witness_bufferLenAdd_overflow
#print axioms witness_parserInc_success
#print axioms witness_parserInc_overflow
#print axioms materializeOutcomeLayout_derived
#print axioms materialize_program_wf
#print axioms materializeStatusSwitch_eval
#print axioms materializeStatusSwitch_values
#print axioms materializeStatusSwitch_noMatch
#print axioms materialize_program_unmodeled
#print axioms materialize_program_success
#print axioms materialize_program_error
#print axioms materializeOutcomeHeap_readout
#print axioms materialize_success_witness
#print axioms materialize_error_witness
#print axioms materialize_error_witness_code_zero
#print axioms materialize_error_witness_code_one
#print axioms materialize_error_witness_code_two
#print axioms materializeOutcomeHeap_witness_readout
#print axioms appendByte_room_denotation
#print axioms appendByte_ensure_error
#print axioms appendByte_ensure_success
#print axioms appendByte_program_wf
#print axioms appendByte_room_witness
#print axioms appendByte_room_witness_readout
#print axioms appendByte_ensure_error_witness
#print axioms appendByte_ensure_success_witness
#print axioms appendShortFloat_program_wf
#print axioms appendShortFloat_ensure_error
#print axioms appendShortFloat_ensure_error_value
#print axioms appendShortFloat_success_false
#print axioms appendShortFloat_success_true
#print axioms witness_appendShortFloat_success_true
#print axioms witness_appendShortFloat_success_false
#print axioms witness_appendShortFloat_ensure_error
#print axioms witness_appendShortFloat_bounds_ownership
#print axioms materializePins_count
#print axioms materializePins_digests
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
#print axioms appendBytePins_count
#print axioms appendBytePins_digests
#print axioms appendShortFloatPins_count
#print axioms appendShortFloatPins_digests

#print axioms parserRunCatchSwitchPins_count
#print axioms parserRunCatchSwitchPins_digests
#print axioms parserRunCatchSwitch_program_wf
#print axioms parserRunCatchSwitch_run_unmodeled
#print axioms parserRunCatchSwitch_run_success
#print axioms parserRunCatchSwitch_run_error_other
#print axioms parserRunCatchSwitch_refused_utf8_invalid
#print axioms parserRunCatchSwitch_refused_validUtf8_error
#print axioms parserRunCatchSwitch_validUtf8_unmodeled
#print axioms parserRunCatchSwitch_isAscii_unmodeled
#print axioms parserRunCatchSwitch_refused_depth_true
#print axioms parserRunCatchSwitch_refused_depth_false
#print axioms parserRunCatchSwitch_refused_rejectOf_unmodeled
#print axioms witness_parserRunCatchSwitch_run_success
#print axioms witness_parserRunCatchSwitch_run_error
#print axioms witness_parserRunCatchSwitch_refused_utf8_invalid
#print axioms witness_parserRunCatchSwitch_refused_validUtf8_error
#print axioms witness_parserRunCatchSwitch_refused_ascii_false_depth_true
#print axioms witness_parserRunCatchSwitch_refused_ascii_true_depth_true
#print axioms witness_parserRunCatchSwitch_refused_depth_false_reject
#print axioms witness_parserRunCatchSwitch_validUtf8_unmodeled
#print axioms witness_parserRunCatchSwitch_isAscii_unmodeled
#print axioms witness_parserRunCatchSwitch_rejectOf_unmodeled

end Zjson.Theory.ZigSubset.SourceClosure
