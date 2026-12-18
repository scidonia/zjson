/-
Document-pointer/Mem coupling prerequisite model for the fused parser.

`ParserState` stores the document bytes as a `Bytes` value and keeps an M1
`Mem` for the receiver's stack/scratch/key-cache allocations, but the shipped
source receiver holds `doc: [*]const u8` and `n: u64`.  `parseString`,
`parseStringHigh`, `parseEscapedStaged`, `parseNumber`, `fastNumberAt` and
`parseNumberGeneral` all read document bytes through that pointer, and the
Unicode/lexeme constructors take spans `doc + start` of the same buffer.

This module supplies the missing coupling:

* `ParserDocMem s d` ties a `DocPtr d` to the parser receiver: its length is
  `s.n`, its bytes agree with `s.doc`, it carries the read-only borrowed input
  buffer contract in `s.mem`, and the pointer load and cell byte at every
  in-range index are the exact `parserByte s i`;
* `ParserDocInv S s d` combines that coupling with `ParserInv`;
* `DocPtr.span d off len` and the span contracts give the shifted pointer
  `doc + off` and its readable/agreed byte range for `body`/`start`/`len`
  spans used by `parseString` and `parseNumber`;
* `ParserDocLift s d m` is the conditional bridge that carries the document cell
  into a separate M1 memory image: when that image keeps the document cell
  identical, span reads remain valid there.  Its satisfiability witness is the
  identity image `m = s.mem`.  Composing this bridge with the canonical
  `Mem.ofInvocationPayload`/`unicodePostImage` image is not established here:
  that image uses invocation-local allocation identities and does not carry the
  parser document cell, so a combined payload image is a recorded open gap;
* frame preservation: `ParserDocMem` survives every state update that keeps
  `doc`/`n` and the document allocation cell stable.

Source slices for the receiver fields and the document reads in
`parseString`, `parseStringHigh`, `fastNumberAt`, `parseNumber` and
`parseNumberGeneral` are pinned and checked against the working file at
elaboration time.  Non-vacuity witnesses instantiate the coupling over a
concrete document cell in M1 memory and a concrete body span.  No parser wall
row is discharged here; the full `parseString`/`parseNumber` source
denotations remain open.
-/
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.MemorySafety
import Zjson.MemoryBridge.BuilderLexemeContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Exact source pins -/

structure ParserDocSourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
  fileSha256 : String
  fileLines : Nat
deriving Repr, DecidableEq

def parserDocSourcePins : List ParserDocSourcePin :=
  [ { symbol := "fused.ParserFields", path := "python/src/zigolean_fused_ext.zig",
      startLine := 199, endLine := 210,
      sliceSha256 := "06b81f24eee5054b373b416b07be24bdcb330289623a7863be31c48b84bcb6f0",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseString.document",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 659, endLine := 664,
      sliceSha256 := "d1b966a1e8413fa9172dbb0151e6507aa8da2483211d0040947817d2d3c07c71",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseStringHigh.body",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 776, endLine := 782,
      sliceSha256 := "0bfade37711fa9de7cd0822fc9c7cca449abd2b252523f615ad95ef4d63181c1",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.fastNumberAt.document",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 1104, endLine := 1107,
      sliceSha256 := "1476dce418d6bd2c297a3bba60b0f2720b03c5da3abac750f3ec148e2294e893",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseNumber.document",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 1215, endLine := 1218,
      sliceSha256 := "41970853ef31dedd166559ae20c97ae3775ea192478401cb2a27957aab181700",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseNumberGeneral.document",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 1233, endLine := 1241,
      sliceSha256 := "a00e8e531db2710634e8b30071db85b654ed705871ad4f8f3cdc3dc6c1ec7b41",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  ]

def parserDocSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("fused.ParserFields", "python/src/zigolean_fused_ext.zig", 199, 210, r#"const Parser = struct {
    doc: [*]const u8,
    n: u64,
    i: u64 = 0,
    snk: *Fused,
    /// A string body held a byte with the high bit set; only a string body
    /// can, so this is exactly "the document is not ASCII".
    saw_high: bool = false,
    refusal: Refusal = .{},
    /// Whether object keys take the caching constructor.  The cache can only
    /// become unusable, so the plain path is selected once and never left.
    cache_on: bool = false,
"#)
  , ("Parser.parseString.document", "python/src/zigolean_fused_ext.zig", 659, 664, r#"    inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const q = self.i;
        const body_start = q + 1;
        var i = body_start;
"#)
  , ("Parser.parseStringHigh.body", "python/src/zigolean_fused_ext.zig", 776, 782, r#"    ) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const len: usize = @intCast(close - body_start);
        const body = d + @as(usize, @intCast(body_start));
        self.saw_high = true;
        const m = dom.scanUtf8Body(body, len);
"#)
  , ("Parser.fastNumberAt.document", "python/src/zigolean_fused_ext.zig", 1104, 1107, r#"    inline fn fastNumberAt(d: [*]const u8, n: u64, start: u64) FastNumber {
        var i = start;
        const neg = d[@intCast(i)] == '-';
        if (neg) i += 1;
"#)
  , ("Parser.parseNumber.document", "python/src/zigolean_fused_ext.zig", 1215, 1218, r#"    inline fn parseNumber(self: *Parser) ScanError!void {
        const fnr = fastNumberAt(self.doc, self.n, self.i);
        switch (fnr.kind) {
            .integer => {
"#)
  , ("Parser.parseNumberGeneral.document", "python/src/zigolean_fused_ext.zig", 1233, 1241, r#"    noinline fn parseNumberGeneral(self: *Parser) ScanError!void {
        const d = self.doc;
        const n = self.n;
        const start = self.i;
        var i = start;
        const neg = d[@intCast(start)] == '-';
        if (neg) i += 1;
        var mant: u64 = 0;
        var overflow = false;
"#)
  ]

theorem parserDocSourcePins_shape :
    parserDocSourcePins.length = 6 ∧
    parserDocSourcePins.all (fun p =>
      p.sliceSha256.length = 64 && p.fileSha256.length = 64 &&
      0 < p.startLine && p.startLine ≤ p.endLine &&
      p.endLine ≤ p.fileLines) = true := by
  decide

private def docSliceJoinLines : List String → String
  | [] => ""
  | x :: xs => x ++ "\n" ++ docSliceJoinLines xs

private def docSliceFileLines (src : String) : List String :=
  let parts := src.splitOn "\n"
  parts.take (parts.length - 1)

#eval do
  let src ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  let lines := docSliceFileLines src
  for entry in parserDocSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    match parserDocSourcePins.find? (fun (p : ParserDocSourcePin) => p.symbol == sym) with
    | none => throw (IO.userError s!"no pin metadata for {sym}")
    | some pin =>
        if pin.path != path || pin.startLine != startLine || pin.endLine != endLine then
          throw (IO.userError s!"pin metadata mismatch for {sym}")
        if lines.length != pin.fileLines then
          throw (IO.userError s!"{path} has {lines.length} lines, expected {pin.fileLines}")
        let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
        if seg.length != endLine - startLine + 1 then
          throw (IO.userError s!"short slice for {sym}")
        let actual := docSliceJoinLines seg
        if actual != expected then
          throw (IO.userError s!"slice text mismatch for {sym} ({path}:{startLine}-{endLine})")
  if parserDocSourceSliceTexts.length != parserDocSourcePins.length then
    throw (IO.userError "doc slice pin and text counts differ")
  IO.println s!"parser document source pins: {parserDocSourcePins.length} rows, all slice texts match"

/-! ## Document pointer/Mem coupling -/

/-- The source document pointer `self.doc` (`[*]const u8`) coupled to the
parser receiver's document bytes and M1 memory.

`d` names a live, read-only, borrowed input-buffer cell whose pointer is
readable at every in-range index (the input-buffer contract supplies the
initialization map); the pointer load and cell byte at every in-range index
are the exact `parserByte s i`. -/
structure ParserDocMem (s : ParserState) (d : DocPtr) : Prop where
  len_eq : d.len = s.n
  doc_size : s.n = s.doc.size
  input : d.InputBuffer s.mem
  load_eq : ∀ i, i < s.n → d.ptr.load? s.mem i = .ok (parserByte s i).toNat
  memByte_eq : ∀ i, i < s.n →
    memByte s.mem d.ptr (d.ptr.offset + i * d.ptr.width) = parserByte s i

/-- The parser invariant together with the document-pointer coupling. -/
structure ParserDocInv (S : Singletons) (s : ParserState) (d : DocPtr) : Prop where
  parserInv : ParserInv S s
  docMem : ParserDocMem s d

theorem ParserDocInv.parser_inv {S : Singletons} {s : ParserState} {d : DocPtr}
    (h : ParserDocInv S s d) : ParserInv S s := h.parserInv

theorem ParserDocInv.doc_mem {S : Singletons} {s : ParserState} {d : DocPtr}
    (h : ParserDocInv S s d) : ParserDocMem s d := h.docMem

/-- The source `doc + off` shift as a pointer/span pair. -/
def DocPtr.span (d : DocPtr) (off len : Nat) : DocPtr :=
  { ptr := { d.ptr with offset := d.ptr.offset + off * d.ptr.width },
    len := len }

/-- The document allocation cell is unchanged between two memory states. -/
def DocPtr.CellStable (d : DocPtr) (m m' : Mem) : Prop :=
  m'.cells d.ptr.prov.id = m.cells d.ptr.prov.id

theorem DocPtr.CellStable.refl (d : DocPtr) (m : Mem) :
    d.CellStable m m := rfl

theorem DocPtr.CellStable.trans {d : DocPtr} {m₁ m₂ m₃ : Mem}
    (h₁ : d.CellStable m₁ m₂) (h₂ : d.CellStable m₂ m₃) :
    d.CellStable m₁ m₃ := by
  unfold DocPtr.CellStable at h₁ h₂ ⊢
  rw [h₂, h₁]

/-- A separate M1 memory image carries the document allocation cell unchanged
from the parser's memory (the compact-Unicode pre/post image). -/
def ParserDocLift (s : ParserState) (d : DocPtr) (m : Mem) : Prop :=
  m.cells d.ptr.prov.id = s.mem.cells d.ptr.prov.id

/-- Pointer width from the input-buffer contract. -/
theorem DocPtr.InputBuffer.width {d : DocPtr} {m : Mem}
    (h : d.InputBuffer m) : d.ptr.width = 1 := h.1

/-- Readability of every in-range byte from the input-buffer contract. -/
theorem DocPtr.InputBuffer.readable {d : DocPtr} {m : Mem}
    (h : d.InputBuffer m) {i : Nat} (hi : i < d.len) :
    d.ptr.Readable m i := by
  obtain ⟨_, _, _, _, c, hc, hgen, hext, hbor, hown, hread⟩ := h
  exact hread i hi

/-- The source byte read at `i < s.n` from the document pointer. -/
theorem ParserDocMem.loadByte?_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {i : Nat} (hi : i < s.n) :
    d.loadByte? s.mem i = some (parserByte s i) := by
  have hlen : i < d.len := by rw [h.len_eq]; exact hi
  unfold DocPtr.loadByte?
  rw [if_pos hlen]
  have hload := h.load_eq i hi
  have hlt : (parserByte s i).toNat < 256 := (parserByte s i).toNat_lt
  rw [hload]
  simp [hlt, UInt8.ofNat_toNat]

/-- Every in-range pointer byte equals the corresponding document byte. -/
theorem ParserDocMem.byte_load_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {i : Nat} (hi : i < s.n) :
    d.ptr.load? s.mem i = .ok (parserByte s i).toNat :=
  h.load_eq i hi

/-- Every in-range cell byte equals the corresponding document byte. -/
theorem ParserDocMem.byte_mem_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {i : Nat} (hi : i < s.n) :
    memByte s.mem d.ptr (d.ptr.offset + i * d.ptr.width) = parserByte s i :=
  h.memByte_eq i hi

/-- The stored byte string and the coupled pointer name the same byte. -/
theorem ParserDocMem.doc_getElem?_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {i : Nat} (hi : i < s.n) :
    s.doc[i]? = some (parserByte s i) := by
  have hsize : i < s.doc.size := by rw [← h.doc_size]; exact hi
  rw [parserByte, ByteString.getElem?_eq_getElem hsize]
  simp

/-- The document pointer is readable at every in-range index. -/
theorem ParserDocMem.readable {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {i : Nat} (hi : i < s.n) :
    d.ptr.Readable s.mem i := by
  have hlen : i < d.len := by rw [h.len_eq]; exact hi
  exact h.input.readable hlen

/-- The document cell is live, read-only, borrowed, and has at least `s.n`
initialized bytes. -/
theorem ParserDocMem.input_facts {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) :
    d.ptr.width = 1 ∧ d.ptr.isConst = true ∧ d.ptr.borrowed = true ∧
      d.len < 2 ^ 63 ∧
      (∃ c, s.mem.cells d.ptr.prov.id = some c ∧ c.gen = d.ptr.prov.gen ∧
        d.ptr.offset + d.len ≤ c.extent ∧ c.borrows > 0 ∧ c.owner ≠ .zig ∧
        ∀ i, i < d.len → d.ptr.Readable s.mem i) := by
  rcases h.input with ⟨hw, hconst, hbor, hlen, hrest⟩
  exact ⟨hw, hconst, hbor, hlen, hrest⟩

/-! ## Span contracts (`doc + off`, length `len`) -/

theorem DocPtr.span_len (d : DocPtr) (off len : Nat) :
    (d.span off len).len = len := rfl

theorem DocPtr.span_width {d : DocPtr} (hwidth : d.ptr.width = 1)
    (off len : Nat) : (d.span off len).ptr.width = 1 := by
  simp [DocPtr.span, hwidth]

/-- The shifted pointer loads the document byte at `off + j`. -/
theorem ParserDocMem.span_load_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {off len : Nat} (hbound : off + len ≤ s.n)
    {j : Nat} (hj : j < len) :
    (d.span off len).ptr.load? s.mem j =
      .ok (parserByte s (off + j)).toNat := by
  have hw : d.ptr.width = 1 := h.input.width
  have hidx : off + j < s.n := by omega
  have hload := h.load_eq (off + j) hidx
  unfold DocPtr.span
  -- The shifted pointer load evaluates the same cell at `off + j`.
  have hshift :
      ({ d.ptr with offset := d.ptr.offset + off * d.ptr.width } : Ptr).load? s.mem j =
        d.ptr.load? s.mem (off + j) := by
    unfold Ptr.load?
    simp only [hw, Nat.mul_one]
    have hbase : d.ptr.offset + off + j = d.ptr.offset + (off + j) := by omega
    simp only [hbase]
  rw [hshift]
  exact hload

/-- The shifted pointer is readable at every span index. -/
theorem ParserDocMem.span_readable {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {off len : Nat} (hbound : off + len ≤ s.n)
    {j : Nat} (hj : j < len) :
    (d.span off len).ptr.Readable s.mem j := by
  have hw : d.ptr.width = 1 := h.input.width
  have hidx : off + j < s.n := by omega
  obtain ⟨c, hc, hgen, hbnd, hinit⟩ := h.readable hidx
  have hbase : d.ptr.offset + off * 1 + j * 1 = d.ptr.offset + (off + j) * 1 := by
    omega
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · unfold DocPtr.span
    dsimp only
    exact hc
  · unfold DocPtr.span
    dsimp only
    exact hgen
  · unfold DocPtr.span
    dsimp only
    rw [hw] at hbnd ⊢
    rw [hbase]
    exact hbnd
  · intro k hk
    unfold DocPtr.span at hk
    dsimp only at hk
    rw [hw] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold DocPtr.span
    dsimp only
    rw [hw]
    change c.init (d.ptr.offset + off * 1 + j * 1 + 0) = true
    rw [hbase, Nat.add_zero]
    have hinit' := hinit 0 (by omega)
    rw [hw] at hinit'
    exact hinit'

/-- The shifted pointer's byte option agrees with the stored document. -/
theorem ParserDocMem.span_loadByte?_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {off len : Nat} (hbound : off + len ≤ s.n)
    {j : Nat} (hj : j < len) :
    (d.span off len).loadByte? s.mem j = some (parserByte s (off + j)) := by
  have hload := h.span_load_eq hbound hj
  unfold DocPtr.loadByte?
  have hjlen : j < (d.span off len).len := by simpa [DocPtr.span_len] using hj
  rw [if_pos hjlen, hload]
  have hlt : (parserByte s (off + j)).toNat < 256 :=
    (parserByte s (off + j)).toNat_lt
  simp [hlt, UInt8.ofNat_toNat]

/-- The document bytes in a span equal the stored document's byte list. -/
theorem ParserDocMem.span_bytes_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {off len : Nat} (hbound : off + len ≤ s.n) :
    (List.range len).map (fun j => parserByte s (off + j)) =
      (List.range len).map (fun j => (s.doc[off + j]?).getD 0) := by
  apply List.map_congr_left
  intro j hj
  have hjlt : j < len := List.mem_range.mp hj
  have hidx : off + j < s.n := by omega
  rw [h.doc_getElem?_eq hidx]
  rfl

/-! ## Frame preservation -/

/-- A state update that preserves the document bytes/length and the document
allocation cell preserves the coupling. -/
theorem ParserDocMem.of_cell_stable {s s' : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) (hdoc : s'.doc = s.doc) (hn : s'.n = s.n)
    (hstable : d.CellStable s.mem s'.mem) : ParserDocMem s' d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.len_eq, hn]
  · rw [hdoc, hn, h.doc_size]
  · obtain ⟨hwidth, hconst, hbor, hlen, c, hc, hgen, hext, hborrows, hown,
      hread⟩ := h.input
    refine ⟨hwidth, hconst, hbor, hlen, c, ?_, hgen, hext, hborrows, hown, ?_⟩
    · rw [DocPtr.CellStable] at hstable
      rw [hstable]; exact hc
    · intro i hi
      obtain ⟨c', hc', hgen', hbnd, hinit⟩ := hread i hi
      refine ⟨c', ?_, hgen', hbnd, hinit⟩
      rw [DocPtr.CellStable] at hstable
      rw [hstable]; exact hc'
  · intro i hi
    have hi' : i < s.n := by rw [← hn]; exact hi
    have hbyte : parserByte s' i = parserByte s i := by
      simp [parserByte, hdoc]
    have hload := h.load_eq i hi'
    unfold Ptr.load? at hload ⊢
    rw [DocPtr.CellStable] at hstable
    rw [hstable, hbyte]
    exact hload
  · intro i hi
    have hi' : i < s.n := by rw [← hn]; exact hi
    have hbyte : parserByte s' i = parserByte s i := by
      simp [parserByte, hdoc]
    have hmembyte := h.memByte_eq i hi'
    unfold memByte at hmembyte ⊢
    rw [DocPtr.CellStable] at hstable
    rw [hstable, hbyte]
    exact hmembyte

/-- The document coupling survives parser-state updates with an unchanged
memory and document/n. -/
theorem ParserDocMem.of_mem_same {s s' : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) (hdoc : s'.doc = s.doc) (hn : s'.n = s.n)
    (hmem : s'.mem = s.mem) : ParserDocMem s' d := by
  apply h.of_cell_stable hdoc hn
  unfold DocPtr.CellStable
  rw [hmem]

theorem ParserDocInv.of_cell_stable {S : Singletons} {s s' : ParserState}
    {d : DocPtr} (h : ParserDocInv S s d) (hinv : ParserInv S s')
    (hdoc : s'.doc = s.doc) (hn : s'.n = s.n)
    (hstable : d.CellStable s.mem s'.mem) : ParserDocInv S s' d :=
  ⟨hinv, h.docMem.of_cell_stable hdoc hn hstable⟩

theorem ParserDocInv.of_mem_same {S : Singletons} {s s' : ParserState}
    {d : DocPtr} (h : ParserDocInv S s d) (hinv : ParserInv S s')
    (hdoc : s'.doc = s.doc) (hn : s'.n = s.n)
    (hmem : s'.mem = s.mem) : ParserDocInv S s' d :=
  ⟨hinv, h.docMem.of_mem_same hdoc hn hmem⟩

/-- Carrying the document cell into a separate M1 memory image keeps every
span read valid in that image. -/
theorem ParserDocMem.lift_readable {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {m : Mem} (hlift : ParserDocLift s d m)
    {off len : Nat} (hbound : off + len ≤ s.n) {j : Nat} (hj : j < len) :
    (d.span off len).ptr.Readable m j := by
  obtain ⟨c, hc, hgen, hbnd, hinit⟩ := h.span_readable hbound hj
  refine ⟨c, ?_, hgen, hbnd, hinit⟩
  unfold ParserDocLift at hlift
  change m.cells d.ptr.prov.id = some c
  rw [hlift]
  exact hc

theorem ParserDocMem.lift_span_load_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {m : Mem} (hlift : ParserDocLift s d m)
    {off len : Nat} (hbound : off + len ≤ s.n)
    {j : Nat} (hj : j < len) :
    (d.span off len).ptr.load? m j =
      .ok (parserByte s (off + j)).toNat := by
  have hload := h.span_load_eq hbound hj
  unfold ParserDocLift at hlift
  have hcells : m.cells (d.span off len).ptr.prov.id =
      s.mem.cells (d.span off len).ptr.prov.id := by
    change m.cells d.ptr.prov.id = s.mem.cells d.ptr.prov.id
    exact hlift
  rw [Ptr.load?_cells_eq hcells]
  exact hload

/-- Every parser memory is itself a valid lift image, so `ParserDocLift` is
satisfiable without assuming a separate payload image. -/
theorem ParserDocLift.of_self (s : ParserState) (d : DocPtr) :
    ParserDocLift s d s.mem := rfl

theorem witness_docLift_self {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) :
    ParserDocLift s d s.mem ∧
      ∀ {off len : Nat}, off + len ≤ s.n → ∀ {j : Nat}, j < len →
        (d.span off len).ptr.load? s.mem j =
          .ok (parserByte s (off + j)).toNat := by
  refine ⟨rfl, ?_⟩
  intro off len hbound j hj
  exact h.span_load_eq hbound hj

theorem ParserDocMem.lift_memByte_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {m : Mem} (hlift : ParserDocLift s d m)
    {i : Nat} (hi : i < s.n) :
    memByte m d.ptr (d.ptr.offset + i * d.ptr.width) = parserByte s i := by
  unfold ParserDocLift at hlift
  unfold memByte
  simp only [hlift]
  exact h.memByte_eq i hi

/-! ## Concrete non-vacuity witnesses -/

private theorem docOfBytes_ptr_load_ok (l : List UInt8) {i : Nat}
    (hi : i < l.length) :
    (docOfBytes l).ptr.load? (memOfBytes l) i = .ok (l[i]'hi).toNat := by
  have hil : i < (docOfBytes l).len := by simpa [docOfBytes] using hi
  have hle : i + 1 ≤ l.length := by omega
  unfold Ptr.load?
  simp [docOfBytes, memOfBytes, hi, hle, Cell.bytesNat_one]

theorem docOfBytes_memByte_eq (l : List UInt8) {i : Nat}
    (hi : i < l.length) :
    memByte (memOfBytes l) (docOfBytes l).ptr
        ((docOfBytes l).ptr.offset + i * (docOfBytes l).ptr.width) = l[i]'hi := by
  unfold memByte
  simp [docOfBytes, memOfBytes, hi]

/-- A concrete parser receiver over `memOfBytes l` with no sink activity. -/
def witnessDocState (l : List UInt8) (i : Nat) : ParserState :=
  { witnessState (ByteString.literal l) i witnessRootSink with
      mem := memOfBytes l }

private theorem parserByte_witnessDocState (l : List UInt8) (i j : Nat)
    (hj : j < l.length) :
    parserByte (witnessDocState l i) j = l[j]'hj := by
  have hsize : j < (ByteString.literal l).size := by
    simpa [ByteString.size_literal] using hj
  have hget : (ByteString.literal l)[j]? = some (l[j]'hj) := by
    rw [ByteString.getElem?_literal]
    simp [hj, List.getElem?_eq_getElem hj]
  simp [parserByte, witnessDocState, witnessState, hget]

theorem witness_docMem (l : List UInt8) (i : Nat)
    (hi : i ≤ l.length) (hlen : l.length < 2 ^ 63) :
    ParserDocMem (witnessDocState l i) (docOfBytes l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessDocState, witnessState, docOfBytes, ByteString.length_eq_size]
  · simp [witnessDocState, witnessState, docOfBytes, ByteString.size_literal]
  · exact docOfBytes_input l hlen
  · intro j hj
    have hj' : j < l.length := by
      simpa [witnessDocState, witnessState, ByteString.size_literal] using hj
    have hmem : (witnessDocState l i).mem = memOfBytes l := rfl
    rw [hmem]
    rw [docOfBytes_ptr_load_ok l hj']
    rw [parserByte_witnessDocState l i j hj']
  · intro j hj
    have hj' : j < l.length := by
      simpa [witnessDocState, witnessState, ByteString.size_literal] using hj
    have hmem : (witnessDocState l i).mem = memOfBytes l := rfl
    rw [hmem]
    rw [docOfBytes_memByte_eq l hj']
    rw [parserByte_witnessDocState l i j hj']

/-- Any `Mem` whose cells satisfy the witness receiver's empty requirements
carries the root sink DOM invariant. -/
theorem witnessRootSink_domInv_mem (m : Mem) (hwf : m.WF) :
  FusedDomInv sampleSingletons m witnessRootSink := by
  unfold witnessRootSink
  have hvalid : FusedBuilderValid sampleSingletons m
      (witnessSink [] []).base := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨witness_sampleInvocation_multiSafe, ?_⟩
      intro o
      simp [witnessSink, FusedRefs.stackIds, rootOccurs, Option.toList_none,
        List.occurs]
    · simp [witnessSink]
    · simpa [witnessSink] using (by decide : fusedInlineNodes ≤ maxUsize)
    · simp [witnessSink]
    · intro f hf
      simp [witnessSink] at hf
    · simp [witnessSink, ScratchState.WF, ScratchState.empty]
    · intro kc hkc
      simp [witnessSink] at hkc
  refine ⟨hwf, hvalid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [witnessSink, List.Pairwise]
  · intro hon
    simp [witnessSink] at hon
  · intro _
    exact ⟨rfl, Or.inr rfl⟩
  · refine ⟨?_, ?_⟩
    · simp [witnessSink]
    · intro kc hkc
      simp [witnessSink] at hkc
  · rfl
  · intro o
    rw [parserDom_trackedOccurs_eq_components]
    simp [witnessSink, FusedRefs.stackIds, Option.toList_none, List.occurs]
  · intro sp cp hsp
    simp [witnessSink] at hsp
  · intro sp q hsp
    simp [witnessSink] at hsp
  · intro cp q hcp
    simp [witnessSink] at hcp

/-- The witness state also satisfies `ParserInv`; together with
`witness_docMem` it inhabits `ParserDocInv`. -/
theorem witnessDocState_parserInv (l : List UInt8) (i : Nat)
    (hi : i ≤ l.length) :
    ParserInv sampleSingletons (witnessDocState l i) := by
  have hdom : FusedDomInv sampleSingletons (memOfBytes l) witnessRootSink :=
    witnessRootSink_domInv_mem (memOfBytes l) (memOfBytes_wf l)
  have hids : initialKeyCache.ids = [] := by
    obtain ⟨_, _, _, _, _, hids, _⟩ := witness_keyCache_initial
    exact hids
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [witnessDocState, witnessState, ByteString.length_eq_size] using hi
  · unfold ParserRefusalWellFormed
    refine ⟨?_, ?_⟩
    · simp [witnessDocState, witnessState]
    · intro hd; cases hd
  · have hmem : (witnessDocState l i).mem = memOfBytes l := rfl
    have hsnk : (witnessDocState l i).snk = witnessRootSink := rfl
    simpa [hsnk, hmem] using hdom
  · show KeyCacheValid sampleSingletons initialKeyCache witnessRootSink.base.refs.inv
    exact initialKeyCache_valid (S := sampleSingletons)
      (inv := witnessRootSink.base.refs.inv) hdom.valid.1.1
  · intro o
    have htr := hdom.trackedBound o
    show witnessRootSink.trackedOccurs o + initialKeyCache.ids.occurs o ≤
      witnessRootSink.base.refs.inv.owned.occurs o
    rw [hids]
    simpa [List.occurs] using htr

theorem witness_docInv (l : List UInt8) (i : Nat)
    (hi : i ≤ l.length) (hlen : l.length < 2 ^ 63) :
    ParserDocInv sampleSingletons (witnessDocState l i) (docOfBytes l) :=
  ⟨witnessDocState_parserInv l i hi, witness_docMem l i hi hlen⟩

/-- A concrete body span over the document `"\"abc\""` reads `a`, `b`, `c` via
the shifted pointer, and its length is exactly the span length. -/
theorem witness_docSpan_reads :
    let l : List UInt8 := [0x22, 0x61, 0x62, 0x63, 0x22]
    let s := witnessDocState l 0
    let d := docOfBytes l
    let bodyStart := 1
    let bodyLen := 3
    ParserDocMem s d ∧
    (d.span bodyStart bodyLen).len = 3 ∧
    (d.span bodyStart bodyLen).ptr.width = 1 ∧
    (d.span bodyStart bodyLen).ptr.load? s.mem 0 = .ok (0x61 : Nat) ∧
    (d.span bodyStart bodyLen).ptr.load? s.mem 1 = .ok (0x62 : Nat) ∧
    (d.span bodyStart bodyLen).ptr.load? s.mem 2 = .ok (0x63 : Nat) ∧
    (∀ j, j < bodyLen →
      (d.span bodyStart bodyLen).ptr.Readable s.mem j) := by
  dsimp only
  have hdoc : ParserDocMem (witnessDocState [0x22, 0x61, 0x62, 0x63, 0x22] 0)
      (docOfBytes [0x22, 0x61, 0x62, 0x63, 0x22]) :=
    witness_docMem [0x22, 0x61, 0x62, 0x63, 0x22] 0 (by decide) (by decide)
  refine ⟨hdoc, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdoc.input.width
  · have h0 := hdoc.span_load_eq (off := 1) (len := 3)
      (by decide) (j := 0) (by decide)
    rw [parserByte_witnessDocState [0x22, 0x61, 0x62, 0x63, 0x22] 0 1
      (by decide)] at h0
    exact h0
  · have h1 := hdoc.span_load_eq (off := 1) (len := 3)
      (by decide) (j := 1) (by decide)
    rw [parserByte_witnessDocState [0x22, 0x61, 0x62, 0x63, 0x22] 0 2
      (by decide)] at h1
    exact h1
  · have h2 := hdoc.span_load_eq (off := 1) (len := 3)
      (by decide) (j := 2) (by decide)
    rw [parserByte_witnessDocState [0x22, 0x61, 0x62, 0x63, 0x22] 0 3
      (by decide)] at h2
    exact h2
  · intro j hj
    exact hdoc.span_readable (off := 1) (len := 3) (by decide) hj

end Zjson.ParserProof.FusedRefinement
