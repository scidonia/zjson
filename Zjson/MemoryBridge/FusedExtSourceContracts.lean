/-
Source-level ABI and call contract for `zigolean_tiny_materialize`.

The extern declaration in `python/src/zigolean_fused_ext.zig:64` is matched
against the hidden `callconv(.c)` export `materializeTiny` in
`python/src/zigolean_tiny_ext.zig:527-545`, the `tiny_bound` value
(`python/src/zigolean_fused_ext.zig:67`, `python/src/zigolean_dom.zig:23`),
and the guarded call in `materializeInner`
(`python/src/zigolean_fused_ext.zig:1534-1540`).  The module proves the ABI
match (`tiny_materialize_abi_match`), the unconditional call-site guard
(`zigolean_tiny_materialize_call_guard`), the wider-offer guard
(`zigolean_tiny_materialize_wider_offer`), and the modeled `Option Ptr × Mem`
result (`zigolean_tiny_materialize_contract`): over
`TinyMaterializeOps.Admissible`, assuming `m.WF` and readable input bytes
(`∀ i, i < n → doc.Readable m i`), a nonempty offer of at most 64 bytes has
well-formed post-call memory, preserves the document cell, and any returned
pointer is a model-level live pointer whose allocation ID differs from the
input cell's and has a matching-generation `Cell` in post-call memory.  The
modeled result carries only the optional returned pointer and post-call
memory; error clearing and caller continuation or control flow on `none` are
unmodeled.  The `extern-fn-decl`, `extern-call`, and `abi-boundary` census
features are closed.  The `zigolean_tiny_materialize` wall row is closed and
removed by `BuilderSourceWalls/TinyRunClosure.lean`, leaving the builder/input
manifest and its residual feature census empty, while this module keeps the
extern declaration pin, ABI match, call guard, wider-offer guard, and
guarded-call contract facts beside the key-cache contracts in `TinyCoreClient`
(`tinyMaterializeKeyBegin_contract`, `tinyKeyStore_invariant_nonempty`,
`tinyStringKeyedAsciiStep_contract`).
-/
import Zjson.MemoryBridge.InputBuffer

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source-slice pins -/

def fusedExtSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("zigolean_tiny_materialize_decl", "python/src/zigolean_fused_ext.zig", 61, 67,
      "/// The bounded direct builder for short documents, in its own translation\n/// unit so its code does not shift this parser's hot functions.  It returns\n/// a value, or null after unwinding so this parser decides the document.\nextern fn zigolean_tiny_materialize(doc: [*]const u8, n: u64) ?*PyObject;\n\n/// Documents at most this long are offered to the bounded direct builder.\nconst tiny_bound: u64 = dom.tiny_document_bytes;")
  , ("materializeInner_tiny_call", "python/src/zigolean_fused_ext.zig", 1534, 1540,
      "    // A short document that the exact tiny forms did not cover is built\n    // directly: no value stack, no frames, no per-event dispatch.  The\n    // builder is accept-only, so a document it cannot build is decoded again\n    // by the single pass below, whose refusal is the caller-visible one.\n    if (n > 0 and n <= tiny_bound) {\n        if (zigolean_tiny_materialize(doc, n)) |value| return value;\n    }")
  , ("tiny_document_bytes", "python/src/zigolean_dom.zig", 21, 23,
      "/// The longest document the bounded direct builder is offered, shared by the\n/// trigger in the single pass and the builder's slot bound.\npub const tiny_document_bytes: u64 = 64;")
  , ("tiny_bound_alias", "python/src/zigolean_tiny_ext.zig", 33, 33,
      "const tiny_bound: u64 = dom.tiny_document_bytes;")
  , ("materializeTiny", "python/src/zigolean_tiny_ext.zig", 527, 537,
      "fn materializeTiny(doc: [*]const u8, n: u64) callconv(.c) ?*PyObject {\n    // The exported entry owns its precondition: a wider offer from a future\n    // caller must not index past the fixed slot arrays.\n    if (n > tiny_bound) return null;\n    zigolean_keycache_begin(n);\n    var t = Tiny{ .doc = doc, .n = n };\n    return t.run() catch {\n        dom.clearError();\n        return null;\n    };\n}")
  , ("materializeTiny_export", "python/src/zigolean_tiny_ext.zig", 539, 545,
      "comptime {\n    @export(&materializeTiny, .{\n        .name = \"zigolean_tiny_materialize\",\n        .linkage = .strong,\n        .visibility = .hidden,\n    });\n}")
  ]

private def fusedExtJoinLines : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ fusedExtJoinLines xs

private def fusedExtSliceText? (src : String) (startLine endLine : Nat) : Option String :=
  if startLine = 0 ∨ endLine < startLine then none
  else
    let lines := src.splitOn "\n"
    let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
    if seg.length = endLine - startLine + 1 then some (fusedExtJoinLines seg) else none

#eval do
  for entry in fusedExtSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src ← IO.FS.readFile path
    match fusedExtSliceText? src startLine endLine with
    | none =>
        throw (IO.userError
          s!"Fused ext source slice range missing: {path}:{startLine}-{endLine} ({sym})")
    | some actual =>
        if actual != expected then
          throw (IO.userError
            s!"Fused ext source slice text mismatch: {path}:{startLine}-{endLine} ({sym})\n--- expected ---\n{expected}\n--- actual ---\n{actual}")
  IO.println s!"Fused ext source slice texts: {fusedExtSourceSliceTexts.length} rows, all exact inclusive line texts match"

/-! ## Extern/export ABI match -/

inductive AbiTy where
  | rawPtr (const : Bool)
  | u64
  | optionalPyObjectPtr
deriving DecidableEq, Repr

structure FnAbi where
  symbol : String
  params : List AbiTy
  result : AbiTy
  callConv : String
  linkage : String
  visibility : String
deriving DecidableEq, Repr

/-- The source extern declaration's ABI: C calling convention, `doc: [*]const u8`,
`n: u64`, returning `?*PyObject`. -/
def tinyMaterializeDeclAbi : FnAbi :=
  { symbol := "zigolean_tiny_materialize"
    params := [.rawPtr true, .u64]
    result := .optionalPyObjectPtr
    callConv := "C"
    linkage := "extern"
    visibility := "default" }

/-- The hidden export's ABI: `materializeTiny` is `callconv(.c)`, guarded by
`if (n > tiny_bound) return null`, exported under the same name with strong
linkage and hidden visibility. -/
def tinyMaterializeExportAbi : FnAbi :=
  { symbol := "zigolean_tiny_materialize"
    params := [.rawPtr true, .u64]
    result := .optionalPyObjectPtr
    callConv := "C"
    linkage := "strong"
    visibility := "hidden" }

/-- The declaration and the export agree on symbol, parameter list, return
type and C calling convention; only the declaration/export linkage metadata
differs (external reference versus hidden strong definition). -/
def tinyMaterializeAbiMatch : Prop :=
  tinyMaterializeDeclAbi.symbol = tinyMaterializeExportAbi.symbol ∧
  tinyMaterializeDeclAbi.params = tinyMaterializeExportAbi.params ∧
  tinyMaterializeDeclAbi.result = tinyMaterializeExportAbi.result ∧
  tinyMaterializeDeclAbi.callConv = tinyMaterializeExportAbi.callConv ∧
  tinyMaterializeDeclAbi.params = [.rawPtr true, .u64] ∧
  tinyMaterializeDeclAbi.result = .optionalPyObjectPtr ∧
  tinyMaterializeExportAbi.linkage = "strong" ∧
  tinyMaterializeExportAbi.visibility = "hidden"

theorem tiny_materialize_abi_match : tinyMaterializeAbiMatch := by
  unfold tinyMaterializeAbiMatch
  decide

/-- `dom.tiny_document_bytes` (`zigolean_dom.zig:23`) is the 64-byte bound used
by the `zigolean_tiny_ext.zig:33` `tiny_bound` alias and by `materializeInner`. -/
def tinyDocumentBytes : Nat := 64

/-! ## Source call contract -/

/-- The memory/ownership observation of one `zigolean_tiny_materialize` call. -/
structure TinyMaterializeOps where
  /-- Models an optional returned pointer and the post-call memory only. Error
  clearing and caller continuation are not represented by this result. -/
  call : Mem → Ptr → Nat → Option Ptr × Mem

/-- The conditional model obligations for the exported-entry guard and
post-call memory/ownership observations.  For `n > 64`, `call` returns
`(none, m)`; for `n ≤ 64`, assuming `m.WF` and readable input bytes
(`∀ i, i < n → doc.Readable m i`), the result preserves well-formed memory and
the document cell, and any successful pointer is live and distinct from the
input.  The result type is only `Option Ptr × Mem`; it does not model error
clearing or caller continuation on `none`. -/
def TinyMaterializeOps.Admissible (op : TinyMaterializeOps) : Prop :=
  -- The exported entry guards a wider offer itself and returns null untouched.
  (∀ (m : Mem) (doc : Ptr) (n : Nat), 64 < n → op.call m doc n = (none, m)) ∧
  -- Within the bound, well-formed memory stays well-formed, the caller's
  -- document cell is preserved, and a successful value is a live object
  -- distinct from the input cell.
  (∀ (m : Mem) (doc : Ptr) (n : Nat), m.WF →
    (∀ i, i < n → doc.Readable m i) → n ≤ 64 →
    (op.call m doc n).2.WF ∧
    (∀ c : Cell, m.cells doc.prov.id = some c →
      (op.call m doc n).2.cells doc.prov.id = some c) ∧
    (∀ v, (op.call m doc n).1 = some v →
      v.prov.id ≠ doc.prov.id ∧
        ∃ c : Cell, (op.call m doc n).2.cells v.prov.id = some c ∧
          c.gen = v.prov.gen))

/-- The guarded call in `materializeInner`: offer `zigolean_tiny_materialize`
only for a nonempty document of at most 64 bytes; otherwise fall straight
through with memory unchanged. -/
def materializeInnerTinyCall (op : TinyMaterializeOps) (m : Mem) (doc : Ptr)
    (n : Nat) : Option Ptr × Mem :=
  if n > 0 ∧ n ≤ tinyDocumentBytes then op.call m doc n else (none, m)

/-- The modeled tiny-materialize contract: the export and declaration ABIs
agree; assuming `m.WF` and readable input bytes
(`∀ i, i < n → doc.Readable m i`), for a nonempty offer of at most 64 bytes
the modeled call-site guard enables the abstract operation; admissibility
preserves well-formed post-call memory and the document cell, and any returned
pointer is a model-level live pointer whose allocation ID differs from the
input cell's and has a matching-generation `Cell` in post-call memory. The
`Option Ptr × Mem` result has no error-state or caller-control-flow component,
so error clearing and continuation on `none` are not proved here. -/
theorem zigolean_tiny_materialize_contract
    (op : TinyMaterializeOps) (h : op.Admissible)
    (m : Mem) (doc : Ptr) (n : Nat)
    (hwf : m.WF) (hread : ∀ i, i < n → doc.Readable m i)
    (hnpos : 0 < n) (hnle : n ≤ 64) :
    tinyMaterializeAbiMatch ∧
    tinyDocumentBytes = 64 ∧
    materializeInnerTinyCall op m doc n = op.call m doc n ∧
    (op.call m doc n).2.WF ∧
    (∀ c : Cell, m.cells doc.prov.id = some c →
      (op.call m doc n).2.cells doc.prov.id = some c) ∧
    (∀ v, (op.call m doc n).1 = some v →
      v.prov.id ≠ doc.prov.id ∧
        ∃ c : Cell, (op.call m doc n).2.cells v.prov.id = some c ∧
          c.gen = v.prov.gen) := by
  have hcall := h.2 m doc n hwf hread hnle
  refine ⟨tiny_materialize_abi_match, by decide, ?_, hcall.1, hcall.2.1,
    hcall.2.2⟩
  unfold materializeInnerTinyCall
  have hguard : n > 0 ∧ n ≤ tinyDocumentBytes := by
    exact ⟨hnpos, by simpa [tinyDocumentBytes] using hnle⟩
  simp [hguard]

/-- The call-site guard contract for the fallback path: when `n` is outside
`0 < n ≤ 64`, `materializeInner` does not call the extern and memory is
unchanged. -/
theorem zigolean_tiny_materialize_call_guard
    (op : TinyMaterializeOps) (m : Mem) (doc : Ptr) (n : Nat)
    (hguard : ¬ (n > 0 ∧ n ≤ tinyDocumentBytes)) :
    materializeInnerTinyCall op m doc n = (none, m) := by
  simp [materializeInnerTinyCall, hguard]

/-- The wider-offer guard of the exported `materializeTiny` itself: a future
caller offering more than 64 bytes gets null without any memory mutation. -/
theorem zigolean_tiny_materialize_wider_offer
    (op : TinyMaterializeOps) (h : op.Admissible)
    (m : Mem) (doc : Ptr) (n : Nat) (hn : 64 < n) :
    op.call m doc n = (none, m) :=
  h.1 m doc n hn

/-! ## Non-vacuity witness and axiom census -/

/-- The always-fallback bounded builder: an admissible instance that returns
null (the single pass then decides every document) without touching memory. -/
def witnessesFallbackTinyOps : TinyMaterializeOps :=
  { call := fun m _ _ => (none, m) }

theorem witness_fallbackTinyOps_admissible :
    witnessesFallbackTinyOps.Admissible := by
  refine ⟨?_, ?_⟩
  · intro m doc n hn; rfl
  · intro m doc n hwf hread hn
    refine ⟨hwf, ?_, ?_⟩
    · intro c hc; exact hc
    · intro v hv; simp [witnessesFallbackTinyOps] at hv

theorem witness_tiny_call_accepts_fallback
    (m : Mem) (doc : Ptr) (n : Nat) (hwf : m.WF)
    (hread : ∀ i, i < n → doc.Readable m i)
    (hnpos : 0 < n) (hnle : n ≤ 64) :
    materializeInnerTinyCall witnessesFallbackTinyOps m doc n = (none, m) := by
  unfold materializeInnerTinyCall
  have hguard : n > 0 ∧ n ≤ tinyDocumentBytes :=
    ⟨hnpos, by simpa [tinyDocumentBytes] using hnle⟩
  simp [witnessesFallbackTinyOps, hguard]

#print axioms tiny_materialize_abi_match
#print axioms zigolean_tiny_materialize_contract
#print axioms zigolean_tiny_materialize_call_guard
#print axioms zigolean_tiny_materialize_wider_offer
#print axioms witness_fallbackTinyOps_admissible
#print axioms witness_tiny_call_accepts_fallback

end Zjson.MemoryBridge
