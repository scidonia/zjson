/-
# Fused source inventory

Immutable anchors for the shipped fused parser, sink, DOM builder, tiny
builder, and loader boundary.  The hashes identify the inspected snapshot; the
library does not contain a Z0 translation of these files.  The closed
source-level parser carrier over these pinned slices is in
`ShippedParserCarrier.lean`; it does not instantiate `RefinesSource` because
the Z0 `Program` translation remains absent.
-/
set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

structure SourceFile where
  path : String
  blob : String
  sha256 : String
  lines : Nat
deriving Repr, DecidableEq

structure SourceAnchor where
  file : String
  startLine : Nat
  endLine : Nat
  symbol : String
deriving Repr, DecidableEq

def fusedExtFile : SourceFile :=
  { path := "python/src/zigolean_fused_ext.zig",
    blob := "e1a19bde3cdeeeb8989f86cb9f268977d75de35b",
    sha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
    lines := 1749 }

def sinkFile : SourceFile :=
  { path := "python/src/zigolean_sink.zig",
    blob := "537ddec4fab1756635230bfcb9ab81e7fcd3f8bf",
    sha256 := "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a",
    lines := 945 }

def domFile : SourceFile :=
  { path := "python/src/zigolean_dom.zig",
    blob := "0c63e229576a897e8125920918f19b3522556690",
    sha256 := "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78",
    lines := 1812 }

def tinyExtFile : SourceFile :=
  { path := "python/src/zigolean_tiny_ext.zig",
    blob := "bc885c11aa6bcb5a1573cbdf54215f17276a0550",
    sha256 := "4dd08e78fc2d7fa15baba63e8248674d65d9eb057b111c031d208a9eb4a45926",
    lines := 545 }

def jsonExtFile : SourceFile :=
  { path := "python/src/zigolean_json_ext.zig",
    blob := "ac08be58ad0e53d1fc9cec5ac9730c419783f9f0",
    sha256 := "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11",
    lines := 4833 }

def sourceFiles : List SourceFile :=
  [fusedExtFile, sinkFile, domFile, tinyExtFile, jsonExtFile]

def sourceFile? (path : String) : Option SourceFile :=
  sourceFiles.find? (fun f => f.path = path)

def shortUtf8Anchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1411, endLine := 1461, symbol := "shortUtf8" }

def validUtf8Anchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1463, endLine := 1489, symbol := "validUtf8" }

def materializeInnerAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1490, endLine := 1575, symbol := "materializeInner" }

def materializeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1577, endLine := 1588, symbol := "materialize" }

def tinyMaterializeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_tiny_ext.zig",
    startLine := 527, endLine := 537, symbol := "materializeTiny" }

def fusedLoadsAnchor : SourceAnchor :=
  { file := "python/src/zigolean_json_ext.zig",
    startLine := 1028, endLine := 1052, symbol := "fusedLoads" }

def docViewAnchor : SourceAnchor :=
  { file := "python/src/zigolean_json_ext.zig",
    startLine := 945, endLine := 1020, symbol := "docView" }

def bitwiseAndAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 103, endLine := 1749, symbol := "bitwise-and" }

def simdAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 108, endLine := 113, symbol := "specialMask" }

def floatAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1346, endLine := 1360, symbol := "parseNumber-float" }

def stdAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 1266, endLine := 1271, symbol := "parseNumber-std-math" }

def importAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 48, endLine := 50, symbol := "imports" }

def intFromPtrAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 786, endLine := 801, symbol := "intFromPtr-staging" }

def atomicAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 177, endLine := 182, symbol := "ensureEntryTable" }

def comptimeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 263, endLine := 266, symbol := "Ctx" }

def anytypeAnchor : SourceAnchor :=
  { file := "python/src/zigolean_sink.zig",
    startLine := 297, endLine := 300, symbol := "sinkFail" }

def externAnchor : SourceAnchor :=
  { file := "python/src/zigolean_fused_ext.zig",
    startLine := 56, endLine := 64, symbol := "externs" }

def aggregateAnchor : SourceAnchor :=
  { file := "python/src/zigolean_dom.zig",
    startLine := 40, endLine := 56, symbol := "PyUnicode-layouts" }

def SourceManifest : Prop :=
  fusedExtFile.path = "python/src/zigolean_fused_ext.zig" ∧
  fusedExtFile.blob = "e1a19bde3cdeeeb8989f86cb9f268977d75de35b" ∧
  fusedExtFile.sha256 =
    "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae" ∧
  fusedExtFile.lines = 1749 ∧
  sinkFile.path = "python/src/zigolean_sink.zig" ∧
  sinkFile.blob = "537ddec4fab1756635230bfcb9ab81e7fcd3f8bf" ∧
  sinkFile.sha256 =
    "496b6605ad65decbc40d9fb35c7414502ee6f94ecbf62124d155f2d562ac2e2a" ∧
  sinkFile.lines = 945 ∧
  domFile.path = "python/src/zigolean_dom.zig" ∧
  domFile.blob = "0c63e229576a897e8125920918f19b3522556690" ∧
  domFile.sha256 =
    "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78" ∧
  domFile.lines = 1812 ∧
  tinyExtFile.path = "python/src/zigolean_tiny_ext.zig" ∧
  tinyExtFile.blob = "bc885c11aa6bcb5a1573cbdf54215f17276a0550" ∧
  tinyExtFile.sha256 =
    "4dd08e78fc2d7fa15baba63e8248674d65d9eb057b111c031d208a9eb4a45926" ∧
  tinyExtFile.lines = 545 ∧
  jsonExtFile.path = "python/src/zigolean_json_ext.zig" ∧
  jsonExtFile.blob = "ac08be58ad0e53d1fc9cec5ac9730c419783f9f0" ∧
  jsonExtFile.sha256 =
    "a4531b12a0c49e0e0804ba6a618641e4f33cc0b3c89829d628b4ef36fbc0bb11" ∧
  jsonExtFile.lines = 4833 ∧
  shortUtf8Anchor = ⟨"python/src/zigolean_fused_ext.zig", 1411, 1461, "shortUtf8"⟩

theorem sourceManifest_holds : SourceManifest := by
  unfold SourceManifest
  decide +kernel

def AnchorInFile (a : SourceAnchor) (f : SourceFile) : Prop :=
  a.file = f.path ∧ a.startLine ≤ a.endLine ∧ a.endLine ≤ f.lines

theorem w_source_manifest : SourceManifest := sourceManifest_holds

theorem w_shortUtf8_anchor :
    shortUtf8Anchor.startLine = 1411 ∧ shortUtf8Anchor.endLine = 1461 ∧
      shortUtf8Anchor.endLine ≤ fusedExtFile.lines := by
  decide +kernel

theorem w_anchor_bounds_shortUtf8 : AnchorInFile shortUtf8Anchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_validUtf8 : AnchorInFile validUtf8Anchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_materializeInner : AnchorInFile materializeInnerAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_materialize : AnchorInFile materializeAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_tinyMaterialize : AnchorInFile tinyMaterializeAnchor tinyExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_fusedLoads : AnchorInFile fusedLoadsAnchor jsonExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_docView : AnchorInFile docViewAnchor jsonExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_bitwiseAnd : AnchorInFile bitwiseAndAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_simd : AnchorInFile simdAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_float : AnchorInFile floatAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_std : AnchorInFile stdAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_import : AnchorInFile importAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_intFromPtr : AnchorInFile intFromPtrAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_atomic : AnchorInFile atomicAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_comptime : AnchorInFile comptimeAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_anytype : AnchorInFile anytypeAnchor sinkFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_extern : AnchorInFile externAnchor fusedExtFile := by
  unfold AnchorInFile
  decide +kernel

theorem w_anchor_bounds_aggregate : AnchorInFile aggregateAnchor domFile := by
  unfold AnchorInFile
  decide +kernel

end Zjson.ParserProof.FusedRefinement
