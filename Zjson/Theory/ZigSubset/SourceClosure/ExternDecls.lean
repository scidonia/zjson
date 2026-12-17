/-
Source-encoded extern declarations for the shipped fused parser boundary.

`leanllvm_json_utf8`, `llzig_body_scan`, and `zigolean_tiny_materialize`
(`python/src/zigolean_fused_ext.zig:56-64`) are parsed by the repository's
JSON-fragment parser and encoded to Z0 `ExternDecl`s. Their call semantics are
the explicit `ExternOracle` boundary rather than a proved body.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

private abbrev s100 : Span := ⟨0, 100⟩

/-- The opaque CPython `PyObject` target placeholder used by the
tiny-materialize extern signature. The field-carrying `PyObject` declaration
and its source-derived C layout live in `LayoutClosure.lean`. -/
def pyObjectTy : Ty := .strct "PyObject" true []

def leanllvmJsonUtf8Decl : ExternDecl :=
  { id := 1000,
    params := [.manyPtr true Ty.u8, Ty.u64, Ty.cInt],
    ret := Ty.u64, variadic := false, cCall := true }

def llzigBodyScanDecl : ExternDecl := bodyScanExternDecl

def tinyMaterializeDecl : ExternDecl :=
  { id := 1000,
    params := [.manyPtr true Ty.u8, Ty.u64],
    ret := .optional (.ptr false pyObjectTy),
    variadic := false, cCall := true }

def fusedBoundaryPins : List SourcePin :=
  [ ⟨"Parser.policyCheck", "python/src/zigolean_fused_ext.zig", 446, 461,
      policyCheckFusedSourceText, policyCheckFusedSha256⟩,
    ⟨"extern leanllvm_json_utf8", "python/src/zigolean_fused_ext.zig", 56, 56,
      leanllvmJsonUtf8ExternSourceText, leanllvmJsonUtf8ExternSha256⟩,
    ⟨"extern llzig_body_scan", "python/src/zigolean_fused_ext.zig", 57, 57,
      llzigBodyScanExternSourceText, llzigBodyScanExternSha256⟩,
    ⟨"extern zigolean_tiny_materialize", "python/src/zigolean_fused_ext.zig", 64, 64,
      tinyMaterializeExternSourceText, tinyMaterializeExternSha256⟩,
    ⟨"body_noncharacter", "python/src/zigolean_fused_ext.zig", 70, 70,
      bodyNoncharacterSourceText, bodyNoncharacterSha256⟩,
    ⟨"reason_noncharacter", "python/src/zigolean_sink.zig", 102, 102,
      reasonNoncharacterSourceText, reasonNoncharacterSha256⟩ ]

theorem fusedBoundaryPins_count : fusedBoundaryPins.length = 6 := by
  decide

private def fusedIsLowerHexDigest (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

set_option maxHeartbeats 400000 in
theorem fusedBoundaryPins_digests :
    fusedBoundaryPins.all (fun p => fusedIsLowerHexDigest p.sha256) = true := by
  decide

private def externSpans : EncSpans :=
  { fnSpan := s100, paramSpan := s100, exprSpan := s100,
    topExprSpan := s100, stmtSpan := s100, blockSpan := s100 }

private def externDeclCtx : EncCtx :=
  { types := [("PyObject", pyObjectTy)], spans := externSpans }

#guard (match encodeSourceCtx? externDeclCtx leanllvmJsonUtf8ExternSourceText with
  | some c => c.externs == [leanllvmJsonUtf8Decl] &&
      c.externSigs ==
        [("leanllvm_json_utf8", 1000,
          [.manyPtr true Ty.u8, Ty.u64, Ty.cInt], Ty.u64)]
  | none => false)

#guard (match encodeSourceCtx? externDeclCtx llzigBodyScanExternSourceText with
  | some c => c.externs == [llzigBodyScanDecl] &&
      c.externSigs ==
        [("llzig_body_scan", 1000,
          [.manyPtr true Ty.u8, Ty.u64, .ptr false Ty.u64, .ptr false Ty.u64],
          Ty.cUint)]
  | none => false)

#guard (match encodeSourceExtCtx? externDeclCtx tinyMaterializeExternSourceText with
  | some c => c.externs == [tinyMaterializeDecl] &&
      c.externSigs ==
        [("zigolean_tiny_materialize", 1000,
          [.manyPtr true Ty.u8, Ty.u64], .optional (.ptr false pyObjectTy))]
  | none => false)

#guard (match encodeSourceCtx? externDeclCtx bodyNoncharacterSourceText with
  | some c => c.globals == [bodyNoncharacterGlobal]
  | none => false)

#guard (match encodeSourceCtx? externDeclCtx reasonNoncharacterSourceText with
  | some c => c.globals == [reasonNoncharacterGlobal]
  | none => false)

theorem leanllvmJsonUtf8Decl_wf :
    leanllvmJsonUtf8Decl.params.all Ty.wf = true ∧
      leanllvmJsonUtf8Decl.ret.wf = true := by
  decide

theorem llzigBodyScanDecl_wf :
    llzigBodyScanDecl.params.all Ty.wf = true ∧
      llzigBodyScanDecl.ret.wf = true := by
  decide

theorem tinyMaterializeDecl_wf :
    tinyMaterializeDecl.params.all Ty.wf = true ∧
      tinyMaterializeDecl.ret.wf = true := by
  decide

theorem policyCheckGlobals_wf :
    policyCheckGlobals.all GlobalDecl.wf = true := by
  decide

end Zjson.Theory.ZigSubset.SourceClosure
