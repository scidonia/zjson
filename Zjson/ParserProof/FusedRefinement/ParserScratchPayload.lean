/-
Inline scratch and Unicode payload coupling prerequisite model for the fused
parser's `parseString` and `parseNumber` paths.

`ParserState`/`ParserInv` record the heap `ScratchState` (`ptr`/`cap`) but not
the source receiver's 256-byte inline `Scratch.frame_buf`, its 64-word `u32`
view (`Parser.fastCodes`), or the code-point/byte payload coupling between that
window and the Unicode/lexeme constructors.  This module supplies:

* `ScratchFrame`: the inline 256-byte `frame_buf`, with little-endian `u32`
  `word32` reads/writes proving `fastCodes` is a 64-word slice of the frame and
  `fastEscaped`'s `codes[o] = cp` writes are observed at the written element;
* `fastCodesView`: the `@alignCast`-guarded `[]u32` view of `fastCodes`;
* `codeWordAt` / `codeValues`: one unified inline-frame/heap-pointer code
  buffer reader, with the heap case equal to `unicodeFromCodesValues` and the
  inline case equal to the masked `fastCodes` words;
* `ParserScratchCoupling`: the receiver scratch invariant paired with a live
  M1 `.zig` cell whose 256 bytes and initialization map are the inline
  `frame_buf`; frame writes update that cell and the `ScratchFrame` together;
* `LocalCodeStack` / `EscapedCodeBuffer`: `parseEscapedStaged`'s local
  `stack_codes: [64]u32` is modeled separately from `fastCodes`'s inline frame
  window; the staged decoder selects the local stack for `max_codes ≤ 64` and
  otherwise calls `Parser.codeBuf(max_codes)`;
* `parserCodeBufSource` and its `codeBufSource_ok_spec` contract: inline fit
  returns `slot = none` using `frame_buf` with no allocation, heap growth
  returns the aligned scratch pointer, and the memory/scratch invariants are
  preserved;
* `parserCStringSource` and its contract over a coupled document pointer:
  `cString` copies the exact document span into the inline frame (short lexeme)
  or heap scratch (long lexeme), terminating with NUL, so
  `newBigInt`/`newFloatLexeme` receive the exact lexeme bytes; the parser-level
  contracts for those two constructors are derived from the existing byte
  contracts;
* the compact-Unicode payload coupling: `ParserStringPayload` and
  `ParserUnicodeCodePayload` tie a fresh `.str` invocation object to its M1
  `UnicodeStorageAt` cell, the little-endian storage content of its code
  points (`UnicodeStorageContent`), and `codeValues` from the chosen code
  buffer; `ParserStringPayload` and `ParserUnicodeCodePayload` carry the
  post-write image and `UnicodeStorageContent` derived from the source
  `newUnicodeFromCodesWrite_safe` statement's `unicodeFromCodesContent`
  output over the pre/post images.  `ParserDocMem.docBody_source_contract`
  supplies the pointer width/readability/non-aliasing and byte agreement for a
  body span; instantiating `newAsciiString_contract`/`newUnicodeKnown_contract`
  over a combined document+invocation payload image and the `scanUtf8Body`
  relation remain open gaps (see below).

Source pins for `Scratch`, `cString`, `newUnicodeKnown`,
`newUnicodeFromCodes`, `Parser.fastCodes`, `parseEscapedStaged`'s local code
buffer selection and `parseNumberGeneral`'s scratch-taking calls are checked at
elaboration time.  Non-vacuity witnesses cover aligned `fastCodes` writes,
inline and heap `codeBuf`, inline `cString` copying a concrete document span,
a coupled receiver frame cell, and an empty plus a non-empty inline
`ParserUnicodeCodePayload` carrying concrete storage bytes.  No parser wall
row is discharged here; the remaining `parseString`/`parseNumber` source
denotations are reported as open.
-/
import Zjson.ParserProof.FusedRefinement.ParserDocumentMem
import Zjson.MemoryBridge.BuilderByteSourceContracts
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.Theory.ZigSubset.SourceClosure.ParserCodeBufClosure
import Zjson.Semantics.Model.StoreFacts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Exact source pins -/

structure ParserScratchSourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
  fileSha256 : String
  fileLines : Nat
deriving Repr, DecidableEq

def parserScratchSourcePins : List ParserScratchSourcePin :=
  [ { symbol := "dom.Scratch.layout", path := "python/src/zigolean_dom.zig",
      startLine := 190, endLine := 198,
      sliceSha256 := "bc0f24f08eaa034cb57662c57be35d235c70a66de8710c948671156684ba7ae7",
      fileSha256 := "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78",
      fileLines := 1812 }
  , { symbol := "dom.Scratch.ensure", path := "python/src/zigolean_dom.zig",
      startLine := 199, endLine := 214,
      sliceSha256 := "2623ee9ae7fdca4a59b82069546c8210bf3dffe092efd3a8efbd06e2007caefe",
      fileSha256 := "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78",
      fileLines := 1812 }
  , { symbol := "dom.cString", path := "python/src/zigolean_dom.zig",
      startLine := 956, endLine := 962,
      sliceSha256 := "c2d3dca1ddc7761ed6230002909b5e3fcd5a0472857c84708098183bb3cabb22",
      fileSha256 := "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78",
      fileLines := 1812 }
  , { symbol := "dom.newUnicodeKnown", path := "python/src/zigolean_dom.zig",
      startLine := 1065, endLine := 1101,
      sliceSha256 := "be4df633a1c6f71e709766ac8385b8e1aed8811e499728e5e0ee3cbc0ac47984",
      fileSha256 := "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78",
      fileLines := 1812 }
  , { symbol := "dom.newUnicodeFromCodes", path := "python/src/zigolean_dom.zig",
      startLine := 1114, endLine := 1145,
      sliceSha256 := "bd91ca60c9bac0b2996035743885dd312776934d75599fbcbb612dec9d859ad8",
      fileSha256 := "b8f709fdbeb21944eaa842bbf82d2c666daef51191d9cd21a8ed019341072d78",
      fileLines := 1812 }
  , { symbol := "Parser.fastCodes", path := "python/src/zigolean_fused_ext.zig",
      startLine := 543, endLine := 546,
      sliceSha256 := "c1259e939df9ed05e2798ef0155ce7da0a5242fc03aa1475e4a754b511f400f0",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseEscapedStaged.codes",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 802, endLine := 818,
      sliceSha256 := "0ee4104aa1570bd548721083a85f6dbea12d7b82e52b79f948c9120323e52c2b",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  , { symbol := "Parser.parseNumberGeneral.scratch",
      path := "python/src/zigolean_fused_ext.zig",
      startLine := 1349, endLine := 1384,
      sliceSha256 := "237e255c6fc89db763c2aa377250d595e62a20c056ef58c9faf732c0ebb52953",
      fileSha256 := "5d21c53a533fc9f3fc4e4def79ed9fd5d81dc4feb1fb50001be80dc3a2aac5ae",
      fileLines := 1749 }
  ]

def parserScratchSourceSliceTexts :
    List (String × String × Nat × Nat × String) :=
  [ ("dom.Scratch.layout", "python/src/zigolean_dom.zig", 190, 198, r#"pub const Scratch = struct {
    /// Bodies up to this size are decoded in the object's own frame, so a
    /// short escaped string or lexeme costs no allocation.  Only a longer
    /// body reaches the heap.  `ensure` can return this buffer's address, so
    /// the owning object must not be copied after its first `ensure`.
    frame_buf: [256]u8 align(8) = undefined,
    ptr: ?[*]u8 = null,
    cap: usize = 0,

"#)
  , ("dom.Scratch.ensure", "python/src/zigolean_dom.zig", 199, 214, r#"    pub fn ensure(self: *Scratch, len: usize) Fail![]u8 {
        if (len > self.cap) {
            if (self.ptr == null and len <= self.frame_buf.len) return self.frame_buf[0..len];
            var new_cap: usize = if (self.cap == 0) self.frame_buf.len else self.cap;
            while (new_cap < len) {
                if (new_cap > std.math.maxInt(usize) / 2) return error.NoMemory;
                new_cap *= 2;
            }
            const raw = malloc(new_cap) orelse return error.NoMemory;
            if (self.ptr) |old| free(old);
            self.ptr = @ptrCast(raw);
            self.cap = new_cap;
        }
        if (self.ptr) |p| return p[0..len];
        return self.frame_buf[0..len];
    }
"#)
  , ("dom.cString", "python/src/zigolean_dom.zig", 956, 962, r#"fn cString(doc: [*]const u8, start: u64, len: usize, scratch: *Scratch) Fail![*:0]const u8 {
    const buf = try scratch.ensure(len + 1);
    const p = doc + start;
    @memcpy(buf[0..len], p[0..len]);
    buf[len] = 0;
    return @ptrCast(buf.ptr);
}
"#)
  , ("dom.newUnicodeKnown", "python/src/zigolean_dom.zig", 1065, 1101, r#"pub fn newUnicodeKnown(p: [*]const u8, byte_len: usize, nchars: usize, maxchar: u32) Fail!*PyObject {
    const width = unicodeWidth(maxchar);
    if (width <= 0x7F) return newAsciiString(p, byte_len);
    const u = PyUnicode_New(@intCast(nchars), width) orelse return error.PyError;
    if (nchars == 0) return u;
    const base: [*]u8 = @ptrCast(u);
    const data = base + @sizeOf(PyCompactUnicodeObject);
    var i: usize = 0;
    if (width < 0x100) {
        var o: usize = 0;
        while (i < byte_len) {
            const step = utf8Step(p, i, byte_len);
            i += step.len;
            data[o] = @intCast(step.cp & 0xFF);
            o += 1;
        }
    } else if (width < 0x10000) {
        const units: [*]u16 = @ptrCast(@alignCast(data));
        var o: usize = 0;
        while (i < byte_len) {
            const step = utf8Step(p, i, byte_len);
            i += step.len;
            units[o] = @intCast(step.cp & 0xFFFF);
            o += 1;
        }
    } else {
        const units: [*]u32 = @ptrCast(@alignCast(data));
        var o: usize = 0;
        while (i < byte_len) {
            const step = utf8Step(p, i, byte_len);
            i += step.len;
            units[o] = step.cp;
            o += 1;
        }
    }
    return u;
}
"#)
  , ("dom.newUnicodeFromCodes", "python/src/zigolean_dom.zig", 1114, 1145, r#"pub inline fn newUnicodeFromCodes(codes: [*]const u32, nchars: usize, maxchar: u32) Fail!*PyObject {
    const width = unicodeWidth(maxchar);
    const u = PyUnicode_New(@intCast(nchars), if (width == 0) 0x7F else width) orelse
        return error.PyError;
    if (nchars == 0) return u;
    const base: [*]u8 = @ptrCast(u);
    if (width <= 0x7F) {
        const data = base + @sizeOf(PyASCIIObject);
        var o: usize = 0;
        while (o < nchars) : (o += 1) data[o] = @intCast(codes[o] & 0x7F);
    } else if (width < 0x100) {
        // `PyUnicode_New`'s one-byte kind also covers Latin-1, whose data
        // begins after the compact header.
        const data = base + @sizeOf(PyCompactUnicodeObject);
        var o: usize = 0;
        while (o < nchars) : (o += 1) data[o] = @intCast(codes[o] & 0xFF);
    } else if (width < 0x10000) {
        const units: [*]u16 = @ptrCast(@alignCast(base + @sizeOf(PyCompactUnicodeObject)));
        var o: usize = 0;
        while (o < nchars) : (o += 1) units[o] = @intCast(codes[o] & 0xFFFF);
    } else {
        const units: [*]u32 = @ptrCast(@alignCast(base + @sizeOf(PyCompactUnicodeObject)));
        // The decoded code points already have the target width.
        if (nchars <= 16) {
            var o: usize = 0;
            while (o < nchars) : (o += 1) units[o] = codes[o];
        } else {
            @memcpy(units[0..nchars], codes[0..nchars]);
        }
    }
    return u;
}
"#)
  , ("Parser.fastCodes", "python/src/zigolean_fused_ext.zig", 543, 546, r#"    inline fn fastCodes(self: *Parser) []u32 {
        const p: [*]u32 = @ptrCast(@alignCast(&self.snk.scratch.frame_buf));
        return p[0..64];
    }
"#)
  , ("Parser.parseEscapedStaged.codes",
      "python/src/zigolean_fused_ext.zig", 802, 818, r#"    noinline fn parseEscapedStaged(
        self: *Parser,
        q: u64,
        body_start: u64,
        close: u64,
    ) ScanError!void {
        const d = self.doc;
        const n = self.n;
        var stack_codes: [64]u32 = undefined;
        // An escape or control byte: decode the body into code points.  The
        // escape decoder already knows each code point, so the string is
        // filled from them directly, with no UTF-8 round trip.
        const max_codes: usize = @intCast(close - body_start + 1);
        const codes: []u32 = if (max_codes <= stack_codes.len)
            stack_codes[0..max_codes]
        else
            try self.codeBuf(max_codes);
"#)
  , ("Parser.parseNumberGeneral.scratch",
      "python/src/zigolean_fused_ext.zig", 1349, 1384, r#"                var v: f64 = @floatFromInt(mant);
                if (e10 > 0) {
                    v *= pow10[@intCast(e10)];
                } else if (e10 < 0) {
                    v /= pow10[@intCast(-e10)];
                }
                if (neg) v = -v;
                try self.snk.pushBuilt(dom.newFloat(v));
            } else {
                try self.snk.pushBuilt(dom.newFloatLexeme(d, start, len, &self.snk.scratch));
            }
            return;
        }
        if (overflow) {
            try self.snk.pushBuilt(dom.newBigInt(d, start, len, &self.snk.scratch));
            return;
        }
        if (neg) {
            const limit: u64 = @as(u64, 1) << 63;
            if (mant > limit) {
                try self.snk.pushBuilt(dom.newBigInt(d, start, len, &self.snk.scratch));
            } else if (mant == limit) {
                try self.snk.pushBuilt(dom.newSigned(std.math.minInt(i64)));
            } else {
                try self.snk.pushBuilt(dom.newSigned(-@as(i64, @intCast(mant))));
            }
            return;
        }
        // The interpreter's cached small integers are reached through the
        // signed constructor; the unsigned one is only needed past 2^63.
        if (mant <= std.math.maxInt(i64)) {
            try self.snk.pushBuilt(dom.newSigned(@intCast(mant)));
        } else {
            try self.snk.pushBuilt(dom.newUnsigned(mant));
        }
    }
"#)
  ]

theorem parserScratchSourcePins_shape :
    parserScratchSourcePins.length = 8 ∧
    parserScratchSourcePins.all (fun p =>
      p.sliceSha256.length = 64 && p.fileSha256.length = 64 &&
      0 < p.startLine && p.startLine ≤ p.endLine &&
      p.endLine ≤ p.fileLines) = true := by
  decide

private def scratchSliceJoinLines : List String → String
  | [] => ""
  | x :: xs => x ++ "\n" ++ scratchSliceJoinLines xs

private def scratchSliceFileLines (src : String) : List String :=
  let parts := src.splitOn "\n"
  parts.take (parts.length - 1)

#eval do
  let fusedSrc ← IO.FS.readFile "python/src/zigolean_fused_ext.zig"
  let domSrc ← IO.FS.readFile "python/src/zigolean_dom.zig"
  for entry in parserScratchSourceSliceTexts do
    let (sym, path, startLine, endLine, expected) := entry
    let src := if path == "python/src/zigolean_fused_ext.zig" then fusedSrc else domSrc
    let lines := scratchSliceFileLines src
    match parserScratchSourcePins.find? (fun (p : ParserScratchSourcePin) => p.symbol == sym) with
    | none => throw (IO.userError s!"no pin metadata for {sym}")
    | some pin =>
        if pin.path != path || pin.startLine != startLine || pin.endLine != endLine then
          throw (IO.userError s!"pin metadata mismatch for {sym}")
        if lines.length != pin.fileLines then
          throw (IO.userError s!"{path} has {lines.length} lines, expected {pin.fileLines}")
        let seg := (lines.drop (startLine - 1)).take (endLine - startLine + 1)
        if seg.length != endLine - startLine + 1 then
          throw (IO.userError s!"short slice for {sym}")
        let actual := scratchSliceJoinLines seg
        if actual != expected then
          throw (IO.userError s!"slice text mismatch for {sym} ({path}:{startLine}-{endLine})")
  if parserScratchSourceSliceTexts.length != parserScratchSourcePins.length then
    throw (IO.userError "scratch slice pin and text counts differ")
  IO.println s!"parser scratch source pins: {parserScratchSourcePins.length} rows, all slice texts match"

/-! ## Inline scratch frame and `fastCodes` -/

/-- The number of `u32` words in `Parser.fastCodes`'s slice (`p[0..64]`). -/
def fastCodesLen : Nat := 64

/-- The byte width of one `fastCodes` element (`@sizeOf(u32)`). -/
def fastCodesElemSize : Nat := 4

/-- The source receiver's 256-byte inline `Scratch.frame_buf` contents. -/
structure ScratchFrame where
  bytes : Nat → UInt8

def ScratchFrame.empty : ScratchFrame := ⟨fun _ => 0⟩

/-- The frame viewed as the byte buffer `Scratch.ensure`/`cString` address. -/
def ScratchFrame.toAlloc (f : ScratchFrame) : Zjson.Semantics.Model.Alloc :=
  { extent := scratchInlineCap
    bytes := f.bytes
    init := fun _ => true }

/-- The inline frame as an M1 local `.zig` cell.  This models the receiver's
256-byte `frame_buf` storage so that reads and writes of the frame are tied to
an actual memory cell rather than an unconstrained byte oracle. -/
def ScratchFrame.cell (f : ScratchFrame) : Cell :=
  { gen := 0, extent := scratchInlineCap, bytes := f.bytes,
    init := fun _ => true, refs := 0, borrows := 0, owner := .zig }

/-- The model address of the inline frame cell (identity 1 in the witness
images). -/
def scratchFramePtr : Ptr :=
  { prov := { id := 1, gen := 0 }, offset := 0, width := 1,
    isConst := false, borrowed := false }

/-- A M1 image with the document cell at identity 0 and the inline frame cell
at identity 1. -/
def docFrameMem (l : List UInt8) (f : ScratchFrame) : Mem :=
  ((memOfBytes l).alloc scratchInlineCap .zig).2.setCell 1
    (ScratchFrame.cell f)

theorem docFrameMem_WF (l : List UInt8) (f : ScratchFrame) :
    (docFrameMem l f).WF := by
  have hbase : ((memOfBytes l).alloc scratchInlineCap .zig).2.WF :=
    Mem.alloc_wf (memOfBytes_wf l) scratchInlineCap .zig
  have hcell : ((memOfBytes l).alloc scratchInlineCap .zig).2.cells 1 =
      some (Cell.fresh 0 scratchInlineCap .zig) := by
    simp [Mem.alloc, memOfBytes]
  have hgen : (ScratchFrame.cell f).gen =
      (Cell.fresh 0 scratchInlineCap .zig).gen := by
    simp [ScratchFrame.cell, Cell.fresh]
  unfold docFrameMem
  exact Mem.setCell_wf hbase hcell hgen

theorem docFrameMem_cells_zero (l : List UInt8) (f : ScratchFrame) :
    (docFrameMem l f).cells 0 = (memOfBytes l).cells 0 := by
  unfold docFrameMem
  simp [Mem.setCell, Mem.alloc, memOfBytes]

theorem docFrameMem_cells_one (l : List UInt8) (f : ScratchFrame) :
    (docFrameMem l f).cells 1 = some (ScratchFrame.cell f) := by
  unfold docFrameMem
  simp [Mem.setCell]

/-- One aligned little-endian `u32` read from the frame, as `fastCodes` sees
it (`(*alignCast(&frame_buf))[k]`). -/
def ScratchFrame.word32 (f : ScratchFrame) (k : Nat) : Nat :=
  Zjson.Semantics.Model.Ptr.bytesNat f.toAlloc (4 * k) 4

/-- Write one `u32` into the frame at word `k` (the source `codes[o] = cp`). -/
def ScratchFrame.writeWord32 (f : ScratchFrame) (k v : Nat) : ScratchFrame :=
  ⟨fun i =>
    if 4 * k ≤ i ∧ i < 4 * k + 4 then
      UInt8.ofNat (Nat.shiftRight v (8 * (i - 4 * k)))
    else f.bytes i⟩

theorem fastCodes_frame_window :
    fastCodesLen * fastCodesElemSize = scratchInlineCap := by
  decide

/-- Writing a `u32` word is observed exactly at that word's `fastCodes` index. -/
theorem ScratchFrame.word32_writeWord32 (f : ScratchFrame) {k v : Nat}
    (hk : k < fastCodesLen) (hv : v < 2 ^ 32) :
    (f.writeWord32 k v).word32 k = v := by
  let a' : Zjson.Semantics.Model.Alloc :=
    { extent := scratchInlineCap
      bytes := fun i =>
        if 4 * k ≤ i ∧ i < 4 * k + 4 then
          UInt8.ofNat (Nat.shiftRight v (8 * (i - 4 * k)))
        else f.bytes i
      init := fun _ => true }
  have hb : ∀ j, j < 4 → a'.bytes (4 * k + j) =
      Zjson.Semantics.Model.wordByte v j := by
    intro j hj
    have hcond : 4 * k ≤ 4 * k + j ∧ 4 * k + j < 4 * k + 4 := by omega
    change (if 4 * k ≤ 4 * k + j ∧ 4 * k + j < 4 * k + 4 then
      UInt8.ofNat (Nat.shiftRight v (8 * (4 * k + j - 4 * k))) else f.bytes (4 * k + j)) =
      Zjson.Semantics.Model.wordByte v j
    rw [if_pos hcond]
    have hsub : 4 * k + j - 4 * k = j := by omega
    rw [hsub]
    simp [Zjson.Semantics.Model.wordByte, Nat.shiftRight_eq_div_pow]
  have h := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte a' (4 * k) v 4 hb
  have hEq : (f.writeWord32 k v).toAlloc = a' := rfl
  unfold ScratchFrame.word32
  rw [hEq, h]
  have hpow : 8 * 4 = 32 := by omega
  rw [hpow]
  exact Nat.mod_eq_of_lt hv

/-- Writing one `u32` word leaves every other `fastCodes` word unchanged. -/
theorem ScratchFrame.word32_writeWord32_ne (f : ScratchFrame) {k l v : Nat}
    (hkl : l ≠ k) :
    (f.writeWord32 k v).word32 l = f.word32 l := by
  unfold ScratchFrame.word32
  apply Zjson.Semantics.Model.Ptr.bytesNat_congr f.toAlloc
    (f.writeWord32 k v).toAlloc (4 * l) 4
  intro j hj
  change (f.writeWord32 k v).bytes (4 * l + j) = f.bytes (4 * l + j)
  unfold ScratchFrame.writeWord32
  have hnot : ¬ (4 * k ≤ 4 * l + j ∧ 4 * l + j < 4 * k + 4) := by omega
  change (if 4 * k ≤ 4 * l + j ∧ 4 * l + j < 4 * k + 4 then
    UInt8.ofNat (Nat.shiftRight v (8 * (4 * l + j - 4 * k))) else f.bytes (4 * l + j)) =
    f.bytes (4 * l + j)
  rw [if_neg hnot]

/-- The `fastCodes` slice as a list of its 64 little-endian words. -/
def fastCodesWords (f : ScratchFrame) : List Nat :=
  (List.range fastCodesLen).map (fun k => f.word32 k)

theorem fastCodesWords_length (f : ScratchFrame) :
    (fastCodesWords f).length = fastCodesLen := by
  simp [fastCodesWords]

/-- The source `@alignCast` observation for `fastCodes`: an aligned frame
yields the 64-word slice, an unaligned frame yields the alignment failure. -/
def fastCodesView (f : ScratchFrame) (inlineAligned : Bool) :
    Option (List Nat) :=
  if inlineAligned then some (fastCodesWords f) else none

theorem fastCodesView_aligned (f : ScratchFrame) :
    fastCodesView f true = some (fastCodesWords f) := rfl

theorem fastCodesView_unaligned (f : ScratchFrame) :
    fastCodesView f false = none := rfl

/-- The heap-code-pointer precondition for a readable `u32` code buffer:
four-byte element width and every requested code word readable in the code
memory image. -/
def HeapCodeReadable (m : Mem) (p : Ptr) (nchars : Nat) : Prop :=
  p.width = 4 ∧ ∀ o, o < nchars → p.Readable m o

/-- One word of a code buffer: the inline frame's `fastCodes` window or a heap
`codeBuf` pointer.  As in `unicodeCodeWord`, an out-of-range or faulty heap
load is abstracted as `0`; `HeapCodeReadable` records the source precondition
under which this is the real loaded word. -/
def codeWordAt (m : Mem) : Option Ptr → ScratchFrame → Nat → Nat
  | some p, _, o =>
      match p.load? m o with
      | .ok v => v
      | .error _ => 0
  | none, f, o => f.word32 o

/-- The masked code-point values of a code buffer, unified over the inline
frame and a heap `u32` pointer. -/
def codeValues (m : Mem) (slot : Option Ptr) (f : ScratchFrame)
    (nchars width : Nat) : List Nat :=
  (List.range nchars).map (fun o =>
    Nat.land (codeWordAt m slot f o) (unicodeFromCodesMask width))

theorem codeValues_none (m : Mem) (f : ScratchFrame) (nchars width : Nat) :
    codeValues m none f nchars width =
      (List.range nchars).map (fun o =>
        Nat.land (f.word32 o) (unicodeFromCodesMask width)) := by
  rfl

theorem codeValues_some (m : Mem) (p : Ptr) (f : ScratchFrame)
    (nchars width : Nat) :
    codeValues m (some p) f nchars width =
      unicodeFromCodesValues m p nchars width := by
  unfold codeValues unicodeFromCodesValues unicodeCodeWord codeWordAt
  rfl

/-- The inline scratch/Unicode coupling: the receiver's heap scratch invariant
holds and its inline `frame_buf` is a live 256-byte `.zig` cell in `s.mem`
whose bytes and initialization map are exactly the `ScratchFrame` bytes and
the all-initialized frame. -/
def ParserScratchCoupling (s : ParserState) (f : ScratchFrame) : Prop :=
  s.snk.base.scratch.WF s.mem ∧
    ∃ (framePtr : Ptr) (c : Cell),
      s.mem.cells framePtr.prov.id = some c ∧
      c.gen = framePtr.prov.gen ∧
      framePtr.offset = 0 ∧ framePtr.width = 1 ∧
      framePtr.isConst = false ∧ framePtr.borrowed = false ∧
      c.owner = .zig ∧ c.extent = scratchInlineCap ∧
      c.refs = 0 ∧ c.borrows = 0 ∧
      (∀ i, i < scratchInlineCap → c.bytes i = f.bytes i ∧ c.init i = true)

theorem ParserScratchCoupling.frame_window (s : ParserState) (f : ScratchFrame)
    (_h : ParserScratchCoupling s f) :
    fastCodesLen * fastCodesElemSize = scratchInlineCap :=
  fastCodes_frame_window

theorem ParserScratchCoupling.of_cell (s : ParserState) (f : ScratchFrame)
    (h : s.snk.base.scratch.WF s.mem)
    (hcell : s.mem.cells scratchFramePtr.prov.id =
      some (ScratchFrame.cell f)) :
    ParserScratchCoupling s f := by
  refine ⟨h, scratchFramePtr, ScratchFrame.cell f, hcell, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  exact ⟨rfl, rfl⟩

theorem ParserScratchCoupling.frame_cell_bytes {s : ParserState}
    {f : ScratchFrame} (h : ParserScratchCoupling s f) :
    ∃ (framePtr : Ptr) (c : Cell), s.mem.cells framePtr.prov.id = some c ∧
      ∀ i, i < scratchInlineCap → c.bytes i = f.bytes i ∧ c.init i = true := by
  obtain ⟨_, framePtr, c, hc, _hgen, _hoff, _hwid, _hconst, _hbor, _hown,
    _hext, _hrefs, _hbors, hbytes⟩ := h
  exact ⟨framePtr, c, hc, hbytes⟩

theorem ParserScratchCoupling.framePtr_eq_witness {s : ParserState}
    {f : ScratchFrame} (h : ParserScratchCoupling s f) :
    ∃ framePtr : Ptr, framePtr.offset = 0 ∧ framePtr.width = 1 := by
  obtain ⟨_, framePtr, c, _hc, _hgen, hoff, hwid, _hconst, _hbor, _hown,
    _hext, _hrefs, _hbors, _hbytes⟩ := h
  exact ⟨framePtr, hoff, hwid⟩

/-- Updating the M1 frame cell to `ScratchFrame.cell f'` and preserving the
scratch invariant preserves the coupling with the updated `ScratchFrame`. -/
theorem ParserScratchCoupling.update_frame_cell {s : ParserState}
    {f f' : ScratchFrame} {framePtr : Ptr}
    (_h : ParserScratchCoupling s f)
    (hptr : framePtr.offset = 0 ∧ framePtr.width = 1 ∧
      framePtr.isConst = false ∧ framePtr.borrowed = false ∧
      framePtr.prov.gen = 0)
    (hswf : s.snk.base.scratch.WF
      (s.mem.setCell framePtr.prov.id (ScratchFrame.cell f'))) :
    ParserScratchCoupling
      { s with mem := s.mem.setCell framePtr.prov.id (ScratchFrame.cell f') }
      f' := by
  refine ⟨hswf, framePtr, ScratchFrame.cell f', ?_, hptr.2.2.2.2.symm,
    hptr.1, hptr.2.1, hptr.2.2.1, hptr.2.2.2.1, rfl, rfl, rfl, rfl, ?_⟩
  · show (s.mem.setCell framePtr.prov.id (ScratchFrame.cell f')).cells
        framePtr.prov.id = some (ScratchFrame.cell f')
    simp [Mem.setCell]
  · intro i hi
    exact ⟨rfl, rfl⟩

/-- The bundled source prerequisite for `parseString`/`parseNumber`
denotations: the parser invariant with its document pointer/Mem coupling and
the inline scratch/Unicode frame coupling. -/
structure ParserSourcePrereq (S : Singletons) (s : ParserState) (d : DocPtr)
    (f : ScratchFrame) : Prop where
  doc : ParserDocInv S s d
  scratch : ParserScratchCoupling s f

theorem ParserSourcePrereq.parser_inv {S : Singletons} {s : ParserState}
    {d : DocPtr} {f : ScratchFrame} (h : ParserSourcePrereq S s d f) :
    ParserInv S s := h.doc.parserInv

theorem ParserSourcePrereq.doc_mem {S : Singletons} {s : ParserState}
    {d : DocPtr} {f : ScratchFrame} (h : ParserSourcePrereq S s d f) :
    ParserDocMem s d := h.doc.docMem

theorem ParserSourcePrereq.scratch_coupling {S : Singletons} {s : ParserState}
    {d : DocPtr} {f : ScratchFrame} (h : ParserSourcePrereq S s d f) :
    ParserScratchCoupling s f := h.scratch

theorem ParserSourcePrereq.of_parts {S : Singletons} {s : ParserState}
    {d : DocPtr} {f : ScratchFrame} (hinv : ParserInv S s)
    (hdoc : ParserDocMem s d) (hscratch : ParserScratchCoupling s f) :
    ParserSourcePrereq S s d f :=
  ⟨⟨hinv, hdoc⟩, hscratch⟩

/-! ## Parser scratch state updates and `Parser.codeBuf` -/

/-- Apply a scratch update and its memory image to a parser state. -/
def parserSetScratch (s : ParserState) (scr : ScratchState) (m : Mem) :
    ParserState :=
  { s with
      snk := { s.snk with base := { s.snk.base with scratch := scr } }
      mem := m }

theorem parserSetScratch_frame (s : ParserState) (scr : ScratchState) (m : Mem) :
    (parserSetScratch s scr m).doc = s.doc ∧
    (parserSetScratch s scr m).n = s.n ∧
    (parserSetScratch s scr m).i = s.i ∧
    (parserSetScratch s scr m).refusal = s.refusal ∧
    (parserSetScratch s scr m).sawHigh = s.sawHigh ∧
    (parserSetScratch s scr m).cacheOn = s.cacheOn ∧
    (parserSetScratch s scr m).keyCache = s.keyCache ∧
    (parserSetScratch s scr m).snk.base.scratch = scr ∧
    (parserSetScratch s scr m).mem = m := by
  simp [parserSetScratch]

/-- `Parser.codeBuf` over the receiver's scratch state and memory. -/
def parserCodeBufSource (A : AllocOp) (s : ParserState) (need : Nat)
    (inlineAligned : Bool) (addr : Ptr → Nat) : CodeBufOutcome :=
  codeBufSource A s.mem s.snk.base.scratch need inlineAligned addr

/-- Parser-level `codeBuf` contract: a successful window names
`Scratch.ensure`'s inline or heap result, preserves memory/scratch
well-formedness, and has the exact `need * 4` element window. -/
theorem parserCodeBufSource_ok_spec {A : AllocOp} (hA : A.Admissible)
    {s : ParserState} {need len : Nat} {slot : Option Ptr}
    {scr' : ScratchState} {m' : Mem} {inlineAligned : Bool}
    {addr : Ptr → Nat}
    (hwf : s.mem.WF) (hswf : s.snk.base.scratch.WF s.mem)
    (h : parserCodeBufSource A s need inlineAligned addr =
      .ok slot len scr' m') :
    len = need ∧ m'.WF ∧ scr'.WF m' ∧
      codeBufAligned inlineAligned addr slot = true ∧
      ((slot = none ∧ s.snk.base.scratch.ptr = none ∧
          scr' = s.snk.base.scratch ∧ m' = s.mem ∧
          need * codeBufElemSize ≤ scratchInlineCap) ∨
       (∃ p : Ptr,
          slot = some p ∧ scr' = ⟨some p, scr'.cap⟩ ∧
          need * codeBufElemSize ≤ scr'.cap ∧ scr'.cap ≤ maxUsize ∧
          p.offset = 0 ∧ p.width = 1 ∧ p.isConst = false ∧
          p.borrowed = false ∧
          (∃ c : Cell, m'.cells p.prov.id = some c ∧
            c.gen = p.prov.gen ∧ c.owner = .zig ∧
            c.extent = scr'.cap ∧ c.refs = 0 ∧ c.borrows = 0) ∧
          ((s.snk.base.scratch.ptr = some p ∧
              scr' = s.snk.base.scratch ∧ m' = s.mem) ∨
           (s.snk.base.scratch.ptr ≠ some p ∧
             match s.snk.base.scratch.ptr with
             | none => ∀ id : AllocId, id ≠ p.prov.id →
                 m'.cells id = s.mem.cells id
             | some old =>
                 old.prov.id ≠ p.prov.id ∧
                   m'.cells old.prov.id = none ∧
                   ∀ id : AllocId, id ≠ old.prov.id → id ≠ p.prov.id →
                     m'.cells id = s.mem.cells id)))) := by
  unfold parserCodeBufSource at h
  exact codeBufSource_ok_spec hA hwf hswf h

theorem parserCodeBufSource_fail_unchanged {A : AllocOp} {s : ParserState}
    {need : Nat} {inlineAligned : Bool} {addr : Ptr → Nat} {m' : Mem}
    (h : parserCodeBufSource A s need inlineAligned addr = .fail m') :
    m' = s.mem := by
  unfold parserCodeBufSource at h
  exact codeBufSource_fail_unchanged h

/-! ## Inline/heap `cString` and the number lexeme constructors -/

/-- The source document span's bytes as a list, via the coupled pointer. -/
def parserDocSlice (s : ParserState) (start len : Nat) : List UInt8 :=
  (List.range len).map (fun k => parserByte s (start + k))

theorem ParserDocMem.cStringDocSlice_eq {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {start len : Nat} (hbound : start + len ≤ s.n) :
    cStringDocSlice s.mem d.ptr start len = parserDocSlice s start len := by
  unfold cStringDocSlice parserDocSlice
  apply List.map_congr_left
  intro k hk
  have hklt : k < len := List.mem_range.mp hk
  have hidx : start + k < s.n := by omega
  exact h.memByte_eq (start + k) hidx

theorem ParserDocMem.lift_cStringDocSlice_eq {s : ParserState} {d : DocPtr}
    {m : Mem} (h : ParserDocMem s d) (hlift : ParserDocLift s d m)
    {start len : Nat} (hbound : start + len ≤ s.n) :
    cStringDocSlice m d.ptr start len = parserDocSlice s start len := by
  unfold cStringDocSlice parserDocSlice
  apply List.map_congr_left
  intro k hk
  have hklt : k < len := List.mem_range.mp hk
  have hidx : start + k < s.n := by omega
  exact h.lift_memByte_eq hlift hidx

/-- The scratch heap pointer cannot alias the input document allocation: the
document cell is not `.zig`-owned while a live scratch pointer is `.zig`. -/
theorem ParserDocMem.scratch_noalias {s : ParserState} {d : DocPtr}
    (hdoc : ParserDocMem s d)
    (hswf : s.snk.base.scratch.WF s.mem) :
    ∀ p, s.snk.base.scratch.ptr = some p → d.ptr.prov.id ≠ p.prov.id := by
  intro p hp hEq
  obtain ⟨_, _, _, _, c, hc, _, _, _, hown, _⟩ := hdoc.input
  obtain ⟨_, _, _, _, _, _, c', hc', _, hownz, _, _, _⟩ :=
    ScratchState.WF_some hswf hp
  have hcsame : c' = c := by
    have h1 : s.mem.cells d.ptr.prov.id = some c' := by
      rw [hEq]
      exact hc'
    rw [hc] at h1
    injection h1 with hEq'
    exact hEq'.symm
  rw [hcsame] at hownz
  exact hown hownz

/-- `dom.cString` over a parser receiver, document pointer and inline frame. -/
def parserCStringSource (A : AllocOp) (s : ParserState) (d : DocPtr)
    (f : ScratchFrame) (start len : Nat) : CStringOutcome :=
  cStringSource A s.mem s.snk.base.scratch f.bytes d.ptr start len

/-- Parser-level `cString` contract: no fault, the inline frame or heap scratch
receives exactly `doc[start..start+len)` plus a NUL, the document cell is
stable, and the parser scratch contract is preserved. -/
theorem parserCString_source_contract {A : AllocOp} (hA : A.Admissible)
    {s : ParserState} {d : DocPtr} {f : ScratchFrame} {start len : Nat}
    (hdoc : ParserDocMem s d) (hbound : start + len ≤ s.n)
    (hwf : s.mem.WF) (hswf : s.snk.base.scratch.WF s.mem)
    (hlen : len + 1 ≤ maxUsize) :
    let out := parserCStringSource A s d f start len
    (∀ fault, out ≠ .fault fault) ∧
    (∀ m' scr' inline', out = .fail m' scr' inline' →
      m' = s.mem ∧ scr' = s.snk.base.scratch ∧ inline' = f.bytes) ∧
    (∀ slot scr' m' inline' content, out = .ok slot scr' m' inline' content →
      content = parserDocSlice s start len ++ [0] ∧
      content.length = len + 1 ∧ content.getD len 0 = 0 ∧
      m'.WF ∧ scr'.WF m' ∧
      d.CellStable s.mem m' ∧
      CStringContentAt m' inline' slot d.ptr start len ∧
      (slot = none →
        inline' = cStringInlineWrite f.bytes content ∧
        len + 1 ≤ scratchInlineCap ∧
        scr' = s.snk.base.scratch ∧ m' = s.mem) ∧
      (∀ p, slot = some p → inline' = f.bytes)) := by
  intro out
  have hread : ∀ k, k < len → d.ptr.Readable s.mem (start + k) := by
    intro k hk
    have hidx : start + k < d.len := by rw [hdoc.len_eq]; omega
    exact hdoc.input.readable hidx
  have hnoalias := hdoc.scratch_noalias hswf
  have hc := cStringSource_contract (A := A) (inline := f.bytes) hA hwf hswf
    hdoc.input.width hread hnoalias hlen
  dsimp only at hc
  obtain ⟨hnofault, hfail, hok⟩ := hc
  refine ⟨hnofault, ?_, ?_⟩
  · intro m' scr' inline' h
    obtain ⟨hm', hs', hinl', _, _, _⟩ := hfail m' scr' inline' h
    exact ⟨hm', hs', hinl'⟩
  · intro slot scr' m' inline' content h
    obtain ⟨hcontent, hlen', hnul, hmwf, hscrwf, hcell, _, hCA, _, hnone,
      hsome⟩ := hok slot scr' m' inline' content h
    refine ⟨?_, hlen', hnul, hmwf, hscrwf, ?_, hCA, ?_, ?_⟩
    · rw [hcontent, ParserDocMem.cStringDocSlice_eq hdoc hbound]
    · unfold DocPtr.CellStable
      exact hcell
    · intro hslot
      obtain ⟨m1, hscr, hm', _, hs', hm1m, hcap, hwrite⟩ := hnone hslot
      refine ⟨hwrite, hcap, ?_, ?_⟩
      · rw [hs']
      · rw [hm', hm1m]
    · intro p hp
      obtain ⟨hinl', _⟩ := hsome p hp
      exact hinl'

/-- `newBigInt` over the parser document pointer and inline/heap scratch: the
existing byte contract with the copied content identified as the parser
document span plus NUL. -/
theorem parserNewBigInt_contract {S : Singletons} {E : Env} {A : AllocOp}
    (hA : A.Admissible)
    {s : ParserState} {d : DocPtr} {f : ScratchFrame} {inv t : Invocation}
    {start len : Nat} {m' : Mem} {scr' : ScratchState}
    {inline' : Nat → UInt8} {res : Except Fail ObjId}
    (hdoc : ParserDocMem s d) (hbound : start + len ≤ s.n)
    (hwf : s.mem.WF) (hswf : s.snk.base.scratch.WF s.mem)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S inv)
    (hden : NewBigIntByteDenotes E A inv t s.mem m' s.snk.base.scratch
      scr' f.bytes inline' d.ptr start len res) :
    Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = s.mem ∧
          scr' = s.snk.base.scratch ∧ inline' = f.bytes ∧ t = inv) ∨
       (match parseDecimalLong (parserDocSlice s start len ++ [0]) with
        | .ok v =>
            ∃ slot o, res = .ok o ∧
              t = inv.alloc o (.int (PyLong.ofInt v)) ∧
              CStringContentAt m' inline' slot d.ptr start len
        | .digitLimit =>
            res = .error .pyError ∧
              t = inv.raise ⟨.value, "digit limit", none, none⟩ ∧
              ∃ slot, CStringContentAt m' inline' slot d.ptr start len
        | .invalid =>
            res = .error .pyError ∧
              t = inv.raise ⟨.value, "invalid", none, none⟩ ∧
              ∃ slot, CStringContentAt m' inline' slot d.ptr start len)) := by
  have hread : ∀ k, k < len → d.ptr.Readable s.mem (start + k) := by
    intro k hk
    have hidx : start + k < d.len := by rw [hdoc.len_eq]; omega
    exact hdoc.input.readable hidx
  have hnoalias := hdoc.scratch_noalias hswf
  have hc := newBigInt_byte_contract (S := S) (E := E) (A := A) hA
    hwf hswf hdoc.input.width hread hnoalias hlen hs hden
  have hslice := ParserDocMem.cStringDocSlice_eq hdoc hbound
  obtain ⟨hms, hmwf, hscrwf, hbody⟩ := hc
  refine ⟨hms, hmwf, hscrwf, ?_⟩
  simp [hslice] at hbody ⊢
  exact hbody

/-- `newFloatLexeme` over the parser document pointer and inline/heap scratch:
the existing byte contract with the copied lexeme identified as the parser
document span plus NUL. -/
theorem parserNewFloatLexeme_contract {S : Singletons} {E : Env}
    {A : AllocOp} (hA : A.Admissible)
    {s : ParserState} {d : DocPtr} {f : ScratchFrame} {inv t : Invocation}
    {start len : Nat} {m' : Mem} {scr' : ScratchState}
    {inline' : Nat → UInt8} {res : Except Fail ObjId}
    (hdoc : ParserDocMem s d) (hbound : start + len ≤ s.n)
    (hwf : s.mem.WF) (hswf : s.snk.base.scratch.WF s.mem)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S inv)
    (hden : NewFloatLexemeByteDenotes E A inv t s.mem m' s.snk.base.scratch
      scr' f.bytes inline' d.ptr start len res) :
    Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = s.mem ∧
          scr' = s.snk.base.scratch ∧ inline' = f.bytes ∧ t = inv) ∨
       (∃ slot, CStringContentAt m' inline' slot d.ptr start len ∧
          ((∃ o fl, res = .ok o ∧
              floatOfDecimalBytes (parserDocSlice s start len ++ [0]) = some fl ∧
              t = inv.alloc o (.float fl) ∧ t.owned = o :: inv.owned) ∨
           (res = .error .pyError ∧ t.owned = inv.owned ∧
              ((∃ e, t = inv.raise e ∧
                  e = ⟨.value, "invalid", none, none⟩ ∧
                  floatOfDecimalBytes (parserDocSlice s start len ++ [0]) = none) ∨
               (∃ eD fl, inv.err = some eD ∧
                  floatOfDecimalBytes (parserDocSlice s start len ++ [0]) = some fl ∧
                  t = inv) ∨
               (∃ eF fl, t = inv.raise eF ∧
                  eF = ⟨.memory, "float", none, none⟩ ∧
                  floatOfDecimalBytes (parserDocSlice s start len ++ [0]) = some fl)))))) := by
  have hread : ∀ k, k < len → d.ptr.Readable s.mem (start + k) := by
    intro k hk
    have hidx : start + k < d.len := by rw [hdoc.len_eq]; omega
    exact hdoc.input.readable hidx
  have hnoalias := hdoc.scratch_noalias hswf
  have hc := newFloatLexeme_byte_contract (S := S) (E := E) (A := A) hA
    hwf hswf hdoc.input.width hread hnoalias hlen hs hden
  have hslice := ParserDocMem.cStringDocSlice_eq hdoc hbound
  obtain ⟨hms, hmwf, hscrwf, hbody⟩ := hc
  refine ⟨hms, hmwf, hscrwf, ?_⟩
  simp [hslice] at hbody ⊢
  exact hbody

/-! ## Compact-Unicode payload coupling -/

/-- The little-endian natural assembled from the cell bytes of `p` at `base`. -/
def memNat (m : Mem) (p : Ptr) (base width : Nat) : Nat :=
  match m.cells p.prov.id with
  | some c => c.bytesNat base width
  | none => 0

/-- The M1 storage content of a compact-Unicode payload: for each code point
`i`, the `unitSize` bytes at the layout data offset assemble to the code point
value. -/
def UnicodeStorageContent (L : PyUnicodeLayout) (m : Mem) (o : ObjId)
    (st : PyStr) : Prop :=
  ∀ i, i < st.codePoints.length →
    memNat m (unicodeAllocPtr o)
      ((unicodeAllocPtr o).offset + unicodeDataOffset L st.kind +
        i * unicodeUnitSize st.kind)
      (unicodeUnitSize st.kind) =
      st.codePoints.getD i 0 % 2 ^ (8 * unicodeUnitSize st.kind)

/-- A fresh compact-Unicode string object with its M1 storage cell, code
points, and the stored little-endian code-point content. -/
structure ParserStringPayload (E : Env) (t : Invocation) (o : ObjId)
    (st : PyStr) (m : Mem) : Prop where
  lookup : t.heap.lookup o =
    some { obj := .str st, refcnt := 1, immortal := false }
  wf : m.WF
  storage : UnicodeStorageAt E.layout.unicode m (unicodeAllocPtr o)
    (unicodeDataOffset E.layout.unicode st.kind)
    (unicodeUnitSize st.kind) st.codePoints.length
  content : UnicodeStorageContent E.layout.unicode m o st

/-- Outcome of the `newUnicodeFromCodes` payload bridge when the source
denotation succeeds: the fresh `.str` object, its post-write memory image, its
coupled code values, and the readable heap code-buffer precondition. -/
structure ParserUnicodeCodePayload (E : Env) (t : Invocation) (o : ObjId)
    (st : PyStr) (mCode mPost : Mem) (slot : Option Ptr) (f : ScratchFrame)
    (nchars maxchar : Nat) : Prop where
  string : ParserStringPayload E t o st mPost
  codePoints : st.codePoints = codeValues mCode slot f nchars (unicodeWidthC maxchar)
  codePointsLen : st.codePoints.length = nchars
  kind : st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar)
  heap_pointer : ∀ p, slot = some p → HeapCodeReadable mCode p nchars

private theorem parser_alloc_lookup_self_of_fresh
    {s : Invocation} {o : ObjId} {obj : PyObject}
    (hfresh : o ∉ s.heap.objects) :
    (s.alloc o obj).heap.lookup o =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp

private theorem memNat_eq_of_wordByte {m : Mem} {p : Ptr} {c : Cell}
    {base unit v : Nat} (hc : m.cells p.prov.id = some c)
    (hbytes : ∀ j, j < unit →
      c.bytes (base + j) = Zjson.Semantics.Model.wordByte v j) :
    memNat m p base unit = v % 2 ^ (8 * unit) := by
  unfold memNat
  rw [hc]
  exact Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte c.toAlloc base v unit hbytes

private theorem cell_bytesNat_eq_of_memByte {c c' : Cell}
    {base base' n : Nat}
    (h : ∀ j, j < n → c'.bytes (base + j) = c.bytes (base' + j)) :
    c'.bytesNat base n = c.bytesNat base' n := by
  induction n generalizing base base' with
  | zero => rfl
  | succ k ih =>
      unfold Cell.bytesNat
      simp only [Cell.toAlloc, Zjson.Semantics.Model.Ptr.bytesNat]
      rw [h k (Nat.lt_succ_self _)]
      congr 1
      have hprev := ih (base := base) (base' := base')
        (fun j hj => h j (Nat.lt_succ_of_lt hj))
      simpa [Cell.bytesNat, Cell.toAlloc] using hprev

private theorem bytesNat_lt_pow (a : Zjson.Semantics.Model.Alloc)
    (base n : Nat) :
    Zjson.Semantics.Model.Ptr.bytesNat a base n < 2 ^ (8 * n) := by
  induction n with
  | zero => simp [Zjson.Semantics.Model.Ptr.bytesNat]
  | succ n ih =>
      have hB : (a.bytes (base + n)).toNat < 2 ^ 8 := by
        have h := (a.bytes (base + n)).toNat_lt
        simpa using h
      have hP : 0 < 2 ^ (8 * n) := Nat.pow_pos (by decide)
      have hshift : Nat.shiftLeft (a.bytes (base + n)).toNat (8 * n) =
          (a.bytes (base + n)).toNat * 2 ^ (8 * n) :=
        Nat.shiftLeft_eq _ _
      have hsum : Nat.shiftLeft (a.bytes (base + n)).toNat (8 * n) +
          Zjson.Semantics.Model.Ptr.bytesNat a base n <
          2 ^ (8 * (n + 1)) := by
        rw [hshift]
        have hpow : 2 ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n) := by
          rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
        rw [hpow]
        have h1 : (a.bytes (base + n)).toNat * 2 ^ (8 * n) ≤
            255 * 2 ^ (8 * n) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : Zjson.Semantics.Model.Ptr.bytesNat a base n < 2 ^ (8 * n) := ih
        have h3 : 255 * 2 ^ (8 * n) +
            Zjson.Semantics.Model.Ptr.bytesNat a base n <
            255 * 2 ^ (8 * n) + 2 ^ (8 * n) :=
          Nat.add_lt_add_left h2 _
        have h4 : 255 * 2 ^ (8 * n) + 2 ^ (8 * n) = 2 ^ 8 * 2 ^ (8 * n) := by
          rw [show (2 : Nat) ^ 8 = 256 by decide]
          omega
        have hle : (a.bytes (base + n)).toNat * 2 ^ (8 * n) +
            Zjson.Semantics.Model.Ptr.bytesNat a base n ≤
            255 * 2 ^ (8 * n) +
            Zjson.Semantics.Model.Ptr.bytesNat a base n :=
          Nat.add_le_add_right h1 _
        have hlt := Nat.lt_of_le_of_lt hle h3
        rw [h4] at hlt
        exact hlt
      simpa [Zjson.Semantics.Model.Ptr.bytesNat] using hsum

private theorem cell_bytesNat_four_lt (c : Cell) (base : Nat) :
    c.bytesNat base 4 < 2 ^ 32 := by
  have h := bytesNat_lt_pow c.toAlloc base 4
  simpa [Cell.bytesNat, show 8 * 4 = 32 by omega] using h

private theorem unicodeFromCodesContent_storageContent
    {L : PyUnicodeLayout} {m m' : Mem} {o : ObjId} {codes : Ptr}
    {nchars maxchar : Nat} {st : PyStr}
    (hcontent : unicodeFromCodesContent L m m' (unicodeAllocPtr o) codes
      nchars maxchar)
    (hstor : UnicodeStorageAt L m' (unicodeAllocPtr o)
      (newUnicodeFromCodesPlan L maxchar).dataOffset
      (newUnicodeFromCodesPlan L maxchar).unitSize nchars)
    (hcp : st.codePoints = unicodeFromCodesValues m codes nchars
      (unicodeWidthC maxchar))
    (hkind : st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar))
    (hlen : st.codePoints.length = nchars)
    (hcodesW : codes.width = 4)
    (hread : ∀ q, q < nchars → codes.Readable m q) :
    UnicodeStorageContent L m' o st := by
  intro i hi
  have hi' : i < nchars := by omega
  have hget : st.codePoints.getD i 0 =
      Nat.land (unicodeCodeWord m codes i)
        (unicodeFromCodesMask (unicodeWidthC maxchar)) := by
    rw [hcp]
    unfold unicodeFromCodesValues
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi']
    rfl
  have hplan := fromCodesPlan_layout L maxchar
  have hplanData : (newUnicodeFromCodesPlan L maxchar).dataOffset =
      unicodeDataOffset L st.kind := by rw [hkind]; exact hplan.1
  have hplanUnit : (newUnicodeFromCodesPlan L maxchar).unitSize =
      unicodeUnitSize st.kind := by rw [hkind]; exact hplan.2
  obtain ⟨c', hc', hgen', howner', hoff', hwid', hmut', hext'⟩ := hstor
  -- Keep the goal in the layout coordinates but rewrite to the plan coordinates.
  rw [show unicodeDataOffset L st.kind =
        (newUnicodeFromCodesPlan L maxchar).dataOffset from hplanData.symm,
      show unicodeUnitSize st.kind =
        (newUnicodeFromCodesPlan L maxchar).unitSize from hplanUnit.symm]
  rcases hcontent with ⟨hzero, _hm⟩ | ⟨hnz, hbranch⟩
  · omega
  · rcases hbranch with ⟨hloop, hbytes⟩ | ⟨hraw, hblocks, hbytes⟩
    · have hword : ∀ j, j < (newUnicodeFromCodesPlan L maxchar).unitSize →
          c'.bytes ((unicodeAllocPtr o).offset +
              (newUnicodeFromCodesPlan L maxchar).dataOffset +
              i * (newUnicodeFromCodesPlan L maxchar).unitSize + j) =
            Zjson.Semantics.Model.wordByte
              (Nat.land (unicodeCodeWord m codes i)
                (unicodeFromCodesMask (unicodeWidthC maxchar))) j := by
        intro j hj
        have hb := hbytes i hi' j hj
        have hcbyte : c'.bytes ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset +
            i * (newUnicodeFromCodesPlan L maxchar).unitSize + j) =
            UInt8.ofNat (Nat.shiftRight
              (Nat.land (unicodeCodeWord m codes i)
                (unicodeFromCodesMask (unicodeWidthC maxchar))) (8 * j)) := by
          simpa [memByte, hc'] using hb
        rw [hcbyte]
        simp [Zjson.Semantics.Model.wordByte, Nat.shiftRight_eq_div_pow]
      have hres := memNat_eq_of_wordByte (m := m') (p := unicodeAllocPtr o)
        (c := c') (base := (unicodeAllocPtr o).offset +
          (newUnicodeFromCodesPlan L maxchar).dataOffset +
          i * (newUnicodeFromCodesPlan L maxchar).unitSize)
        (unit := (newUnicodeFromCodesPlan L maxchar).unitSize) hc' hword
      rw [hres, hget]
    · have hunit4 : (newUnicodeFromCodesPlan L maxchar).unitSize = 4 := by
        have h1 : ¬ unicodeWidthC maxchar ≤ 0x7F := by omega
        have h2 : ¬ unicodeWidthC maxchar < 0x100 := by omega
        have h3 : ¬ unicodeWidthC maxchar < 0x10000 := by omega
        simp [newUnicodeFromCodesPlan, unicodeWidthUnitSize, h1, h2, h3]
      have hmask : unicodeFromCodesMask (unicodeWidthC maxchar) = 0xFFFFFFFF := by
        have h1 : ¬ unicodeWidthC maxchar ≤ 0x7F := by omega
        have h2 : ¬ unicodeWidthC maxchar < 0x100 := by omega
        have h3 : ¬ unicodeWidthC maxchar < 0x10000 := by omega
        simp [unicodeFromCodesMask, h1, h2, h3]
      have hreadI := hread i hi'
      obtain ⟨n, hn⟩ := Ptr.readable_load hreadI
      obtain ⟨cC, hcC, hgenC, hbndC, hinitC, hval⟩ := Ptr.load?_ok_shape hn
      have hvalue : unicodeCodeWord m codes i =
          cC.bytesNat (codes.offset + i * 4) 4 := by
        unfold unicodeCodeWord
        rw [hn]
        simpa [hcodesW] using hval
      have hbytesEq : c'.bytesNat ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset +
            i * (newUnicodeFromCodesPlan L maxchar).unitSize) 4 =
          cC.bytesNat (codes.offset + i * 4) 4 := by
        apply cell_bytesNat_eq_of_memByte
        intro j hj
        have hidx : i * 4 + j < nchars * 4 := by
          have := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hi')
          omega
        have hb := hbytes (i * 4 + j) hidx
        have hleft : c'.bytes ((unicodeAllocPtr o).offset +
              (newUnicodeFromCodesPlan L maxchar).dataOffset +
              i * (newUnicodeFromCodesPlan L maxchar).unitSize + j) =
            memByte m' (unicodeAllocPtr o)
              ((unicodeAllocPtr o).offset +
                (newUnicodeFromCodesPlan L maxchar).dataOffset +
                (i * 4 + j)) := by
          simp [memByte, hc', hunit4]
          congr 1
          omega
        have hright : cC.bytes (codes.offset + i * 4 + j) =
            memByte m codes (codes.offset + (i * 4 + j)) := by
          have hoffIdx : codes.offset + i * 4 + j =
              codes.offset + (i * 4 + j) := by omega
          rw [hoffIdx]
          simp [memByte, hcC]
        rw [hleft, hright, hb]
      have hnlt : cC.bytesNat (codes.offset + i * 4) 4 < 2 ^ 32 :=
        cell_bytesNat_four_lt cC _
      have hland : Nat.land (cC.bytesNat (codes.offset + i * 4) 4)
          0xFFFFFFFF = cC.bytesNat (codes.offset + i * 4) 4 := by
        rw [Nat.land_eq]
        have hpow : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
        rw [hpow, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hnlt]
      have hgetN : st.codePoints.getD i 0 =
          cC.bytesNat (codes.offset + i * 4) 4 := by
        rw [hget, hvalue, hmask, hland]
      have hmemNat : memNat m' (unicodeAllocPtr o)
          ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset +
            i * (newUnicodeFromCodesPlan L maxchar).unitSize) 4 =
          c'.bytesNat ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset +
            i * (newUnicodeFromCodesPlan L maxchar).unitSize) 4 := by
        unfold memNat
        rw [hc']
      have hmemNat' : memNat m' (unicodeAllocPtr o)
          ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset + i * 4) 4 =
          c'.bytesNat ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset + i * 4) 4 := by
        simpa [hunit4] using hmemNat
      have hbytesEq' : c'.bytesNat ((unicodeAllocPtr o).offset +
            (newUnicodeFromCodesPlan L maxchar).dataOffset + i * 4) 4 =
          cC.bytesNat (codes.offset + i * 4) 4 := by
        simpa [hunit4] using hbytesEq
      simp only [hunit4, show 8 * 4 = 32 by omega]
      rw [hmemNat', hbytesEq']
      rw [hgetN]
      exact (Nat.mod_eq_of_lt hnlt).symm

/-- Any successful `newUnicodeFromCodes` denotation yields the coupled string
payload carrying its post-write image and storage content, using the source
`newUnicodeFromCodesWrite_safe`/`unicodeFromCodesContent` contract. -/
theorem newUnicodeFromCodes_denotes_payload {S : Singletons} {E : Env}
    {s t : Invocation} {codes : Ptr} {nchars maxchar : Nat}
    {mPre mPost : Mem} {r : ApiResult} {res : Except Fail ObjId}
    (hL : E.layout.unicode.Assumptions)
    (hden : NewUnicodeFromCodesDenotes E s t codes nchars maxchar
      mPre mPost r res) (f : ScratchFrame) :
    (res = .error .pyError ∧ mPost = mPre) ∨
    ∃ o st,
      res = .ok o ∧
      ParserUnicodeCodePayload E t o st mPre mPost (some codes) f
        nchars maxchar := by
  rcases hden with ⟨out, e, herr, hm', hres⟩ |
    ⟨out, o, st, hnew, hcp, hkind, hm, hlen, hmaxu32, hdist, hcodesW,
      hread, hwrite, hres⟩
  · exact Or.inl ⟨hres, hm'⟩
  · right
    have hlook := parser_alloc_lookup_self_of_fresh (s := s) (o := o)
      (obj := .str st) hnew.freshHeap
    have hlookT : t.heap.lookup o =
        some { obj := .str st, refcnt := 1, immortal := false } := by
      rw [hnew.state]
      exact hlook
    have hsPre0 := unicodeNewSuccess_storage hnew
    have hsPre : UnicodeStorageAt E.layout.unicode mPre (unicodeAllocPtr o)
        (newUnicodeFromCodesPlan E.layout.unicode maxchar).dataOffset
        (newUnicodeFromCodesPlan E.layout.unicode maxchar).unitSize nchars := by
      rw [hm]
      have hkind' : st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar) :=
        hkind
      have hplan := fromCodesPlan_layout E.layout.unicode maxchar
      simpa [hkind', hplan.1, hplan.2, hlen] using hsPre0
    have hwfPre : mPre.WF := by
      rw [hm]
      exact unicodePostImage_WF E.layout.unicode t o st.kind st.codePoints.length
    have hdist' : codes.prov.id ≠ (unicodeAllocPtr o).prov.id := by
      simpa [unicodeAllocPtr] using hdist
    have hsafe := newUnicodeFromCodesWrite_safe (L := E.layout.unicode)
      (p := unicodeAllocPtr o) (codes := codes) (m := mPre)
      (nchars := nchars) (maxchar := maxchar) hwfPre hsPre hcodesW hdist' hread
    obtain ⟨mW, hwriteW, hwfW, hotherW, hstorW, hcontentW⟩ := hsafe
    have hmEq : mW = mPost := by
      rw [hwrite] at hwriteW
      injection hwriteW with hEq
      exact hEq.symm
    subst mW
    have hcontentPost : UnicodeStorageContent E.layout.unicode mPost o st :=
      unicodeFromCodesContent_storageContent hcontentW hstorW hcp hkind hlen
        hcodesW hread
    have hstorLayout : UnicodeStorageAt E.layout.unicode mPost
        (unicodeAllocPtr o) (unicodeDataOffset E.layout.unicode st.kind)
        (unicodeUnitSize st.kind) st.codePoints.length := by
      have hplan := fromCodesPlan_layout E.layout.unicode maxchar
      have hkind' : st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar) := hkind
      have hcpLen : st.codePoints.length = nchars := by
        simpa using hnew.sizeEq
      have hstorW' : UnicodeStorageAt E.layout.unicode mPost
          (unicodeAllocPtr o)
          (newUnicodeFromCodesPlan E.layout.unicode maxchar).dataOffset
          (newUnicodeFromCodesPlan E.layout.unicode maxchar).unitSize
          st.codePoints.length := by
        simpa [hcpLen] using hstorW
      simpa [hkind', hplan.1, hplan.2] using hstorW'
    have hcp' : st.codePoints = codeValues mPre (some codes) f nchars
        (unicodeWidthC maxchar) := by
      rw [codeValues_some]
      exact hcp
    refine ⟨o, st, hres, ?_⟩
    refine
      { string := ⟨hlookT, hwfW, hstorLayout, hcontentPost⟩
        codePoints := hcp'
        codePointsLen := by simpa using hnew.sizeEq
        kind := hkind
        heap_pointer := ?_ }
    intro p hp
    have hpEq : codes = p := Option.some.inj hp
    subst p
    exact ⟨hcodesW, hread⟩

/-- The document-body span contract for `newAsciiString`/`newUnicodeKnown`:
the body pointer `doc + body_start` is width-one, readable over the body
length, non-aliasing with the target fresh object, and every byte read through
the payload memory equals the stored document byte.  Instantiating the
constructor contracts themselves over a combined document+invocation payload
image remains an open gap. -/
theorem ParserDocMem.docBody_source_contract {s : ParserState} {d : DocPtr}
    (h : ParserDocMem s d) {m : Mem} (hlift : ParserDocLift s d m)
    {bodyStart bodyLen : Nat} (hbound : bodyStart + bodyLen ≤ s.n)
    (o : ObjId) (hnoalias : d.ptr.prov.id ≠ o) :
    let src := (d.span bodyStart bodyLen).ptr
    src.width = 1 ∧ src.prov.id ≠ o ∧
    (∀ k, k < bodyLen → src.Readable m k) ∧
    (∀ k, k < bodyLen →
      asciiSourceByte m src k = parserByte s (bodyStart + k)) := by
  intro src
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.input.width
  · simpa [src, DocPtr.span] using hnoalias
  · intro k hk
    exact h.lift_readable hlift hbound hk
  · intro k hk
    unfold asciiSourceByte
    have hw := h.input.width
    have harg : src.offset + k * src.width =
        d.ptr.offset + (bodyStart + k) * d.ptr.width := by
      simp only [src, DocPtr.span, hw]
      omega
    rw [harg]
    have hidx : bodyStart + k < s.n := by omega
    exact h.lift_memByte_eq hlift hidx

/-- The `fastCodes` inline frame words mask to the same code values through
`codeValues`; this is only the `fastEscaped`/frame-buffer view, not
`parseEscapedStaged`'s distinct local `stack_codes`. -/
theorem codeValues_inline_fastCodes (f : ScratchFrame) (nchars width : Nat) :
    codeValues Mem.empty none f nchars width =
      ((List.range nchars).map (fun k => f.word32 k)).map
        (fun cp => Nat.land cp (unicodeFromCodesMask width)) := by
  unfold codeValues
  rw [List.map_map]
  rfl

/-- The local `stack_codes: [64]u32` of `parseEscapedStaged`, modeled as a
separate 64-word window from the receiver's inline `frame_buf`. -/
structure LocalCodeStack where
  word : Nat → Nat

def localCodeStackCapacity : Nat := 64

def LocalCodeStack.empty : LocalCodeStack := ⟨fun _ => 0⟩

def LocalCodeStack.codeValues (stack : LocalCodeStack) (nchars width : Nat) :
    List Nat :=
  (List.range nchars).map (fun o =>
    Nat.land (stack.word o) (unicodeFromCodesMask width))

/-- The staged escape decoder's source code-buffer selection: a local
`stack_codes` window for `max_codes ≤ 64`, otherwise `Parser.codeBuf`. -/
inductive EscapedCodeBuffer where
  | localStack (stack : LocalCodeStack)
  | codeBufOk (slot : Option Ptr) (len : Nat) (state : ScratchState) (mem : Mem)
  | codeBufFail (mem : Mem)
  | codeBufAlignmentFault
  | codeBufOverflow

def escapedCodeBuffer (A : AllocOp) (s : ParserState) (max_codes : Nat)
    (inlineAligned : Bool) (addr : Ptr → Nat) : EscapedCodeBuffer :=
  if max_codes ≤ localCodeStackCapacity then
    .localStack LocalCodeStack.empty
  else
    match codeBufSource A s.mem s.snk.base.scratch max_codes inlineAligned addr with
    | .ok slot len scr' m' => .codeBufOk slot len scr' m'
    | .fail m' => .codeBufFail m'
    | .alignmentFault => .codeBufAlignmentFault
    | .overflow => .codeBufOverflow

theorem escapedCodeBuffer_local {A : AllocOp} {s : ParserState}
    {max_codes : Nat} {inlineAligned : Bool} {addr : Ptr → Nat}
    (h : max_codes ≤ localCodeStackCapacity) :
    escapedCodeBuffer A s max_codes inlineAligned addr =
      .localStack LocalCodeStack.empty := by
  simp [escapedCodeBuffer, h]

theorem escapedCodeBuffer_codeBuf {A : AllocOp} {s : ParserState}
    {max_codes : Nat} {inlineAligned : Bool} {addr : Ptr → Nat}
    (h : localCodeStackCapacity < max_codes) :
    escapedCodeBuffer A s max_codes inlineAligned addr =
      match codeBufSource A s.mem s.snk.base.scratch max_codes inlineAligned addr with
      | .ok slot len scr' m' => .codeBufOk slot len scr' m'
      | .fail m' => .codeBufFail m'
      | .alignmentFault => .codeBufAlignmentFault
      | .overflow => .codeBufOverflow := by
  simp [escapedCodeBuffer, Nat.not_le.mpr h]

/-! ## Non-vacuity witnesses -/

private def witnessFrameTwo : ScratchFrame :=
  (ScratchFrame.empty.writeWord32 0 0x41).writeWord32 1 0x1F600

theorem witness_fastCodes_writes :
    (witnessFrameTwo.word32 0 = 0x41) ∧
    (witnessFrameTwo.word32 1 = 0x1F600) ∧
    (witnessFrameTwo.word32 2 = ScratchFrame.empty.word32 2) ∧
    (fastCodesWords witnessFrameTwo).length = 64 := by
  refine ⟨?_, ?_, ?_, fastCodesWords_length _⟩
  · unfold witnessFrameTwo
    rw [ScratchFrame.word32_writeWord32_ne
      (ScratchFrame.empty.writeWord32 0 0x41) (k := 1) (l := 0) (v := 0x1F600)
      (by decide : (0 : Nat) ≠ 1)]
    exact ScratchFrame.word32_writeWord32 ScratchFrame.empty
      (k := 0) (v := 0x41) (by decide) (by decide)
  · unfold witnessFrameTwo
    exact ScratchFrame.word32_writeWord32
      (ScratchFrame.empty.writeWord32 0 0x41) (k := 1) (v := 0x1F600)
      (by decide) (by decide)
  · unfold witnessFrameTwo
    rw [ScratchFrame.word32_writeWord32_ne
      (ScratchFrame.empty.writeWord32 0 0x41) (k := 1) (l := 2) (v := 0x1F600)
      (by decide : (2 : Nat) ≠ 1)]
    rw [ScratchFrame.word32_writeWord32_ne
      ScratchFrame.empty (k := 0) (l := 2) (v := 0x41)
      (by decide : (2 : Nat) ≠ 0)]

theorem witness_fastCodes_view :
    fastCodesView witnessFrameTwo true =
      some (fastCodesWords witnessFrameTwo) ∧
    fastCodesView witnessFrameTwo false = none :=
  ⟨rfl, rfl⟩

theorem witness_inline_code_values :
    codeValues Mem.empty none witnessFrameTwo 2 (unicodeWidthC 0x1F600) =
      [0x41, 0x1F600] := by
  have h0 : witnessFrameTwo.word32 0 = 0x41 := (witness_fastCodes_writes).1
  have h1 : witnessFrameTwo.word32 1 = 0x1F600 := (witness_fastCodes_writes).2.1
  rw [codeValues_inline_fastCodes]
  have hrange : List.range 2 = [0, 1] := by decide
  simp [hrange, h0, h1, unicodeFromCodesMask, unicodeWidthC]

private def witnessScratchState : ParserState :=
  { witnessState (ByteString.literal []) 0 witnessRootSink with
      mem := Mem.empty }

theorem witness_codeBuf_heap_growth :
    let pm := Mem.alloc Mem.empty 512 .zig
    parserCodeBufSource m1Alloc witnessScratchState 65 true
        (fun _ => 0) =
      .ok (some pm.1) 65 ⟨some pm.1, 512⟩ pm.2 := by
  dsimp only
  unfold parserCodeBufSource
  have h : codeBufSource m1Alloc Mem.empty ScratchState.empty 65 true
      (fun _ => 0) =
      .ok (some (Mem.alloc Mem.empty 512 .zig).1) 65
        ⟨some (Mem.alloc Mem.empty 512 .zig).1, 512⟩
        (Mem.alloc Mem.empty 512 .zig).2 := by
    rw [codeBufSource_characteristic _ _ _ 65 true _ (by decide)]
    have hgrow : growCapAux 261 256 260 = some 512 := by decide
    have he : scratchEnsure m1Alloc Mem.empty ScratchState.empty
        (65 * codeBufElemSize) =
        .ok (some (Mem.alloc Mem.empty 512 .zig).1)
          ⟨some (Mem.alloc Mem.empty 512 .zig).1, 512⟩
          (Mem.alloc Mem.empty 512 .zig).2 := by
      unfold scratchEnsure
      simp [codeBufElemSize, ScratchState.empty, ScratchState.residentCap,
        scratchInlineCap, hgrow, m1Alloc]
    rw [he]
    simp [codeBufAligned]
  simpa [witnessScratchState, witnessState, witnessRootSink, witnessSink] using h

theorem witness_codeBuf_inline :
    parserCodeBufSource m1Alloc witnessScratchState 16 true
      (fun _ => 0) =
      .ok none 16 ScratchState.empty Mem.empty := by
  unfold parserCodeBufSource
  have h : codeBufSource m1Alloc Mem.empty ScratchState.empty 16 true
      (fun _ => 0) = .ok none 16 ScratchState.empty Mem.empty := by
    rw [codeBufSource_characteristic _ _ _ 16 true _ (by decide)]
    have he : scratchEnsure m1Alloc Mem.empty ScratchState.empty
        (16 * codeBufElemSize) =
        .ok none ScratchState.empty Mem.empty := by
      unfold scratchEnsure
      simp [codeBufElemSize, ScratchState.empty, ScratchState.residentCap,
        scratchInlineCap]
    rw [he]
    simp [codeBufAligned]
  simpa [witnessScratchState, witnessState, witnessRootSink, witnessSink] using h

theorem witness_cString_inline :
    let l : List UInt8 := [0x31, 0x32, 0x33]
    let s := witnessDocState l 0
    let d := docOfBytes l
    let out := parserCStringSource m1Alloc s d ScratchFrame.empty 0 3
    ∃ content, out = .ok none ScratchState.empty (memOfBytes l)
        (cStringInlineWrite ScratchFrame.empty.bytes content) content ∧
      content = [0x31, 0x32, 0x33, 0] ∧
      CStringContentAt (memOfBytes l)
        (cStringInlineWrite ScratchFrame.empty.bytes content)
        none d.ptr 0 3 := by
  dsimp only
  let l : List UInt8 := [0x31, 0x32, 0x33]
  let s := witnessDocState l 0
  let d := docOfBytes l
  let content : List UInt8 := [0x31, 0x32, 0x33, 0]
  have hmem : s.mem = memOfBytes l := rfl
  have hscr : s.snk.base.scratch = ScratchState.empty := rfl
  have hslice : cStringDocSlice (memOfBytes l) (d.ptr) 0 3 = [0x31, 0x32, 0x33] := by
    decide
  have hsrc : parserCStringSource m1Alloc s d ScratchFrame.empty 0 3 =
      .ok none ScratchState.empty (memOfBytes l)
        (cStringInlineWrite ScratchFrame.empty.bytes content) content := by
    unfold parserCStringSource
    unfold cStringSource
    have hlen : (3 + 1 : Nat) ≤ ScratchState.residentCap ScratchState.empty := by
      decide
    have hscrEns : scratchEnsure m1Alloc (memOfBytes l) ScratchState.empty
        (3 + 1) = .ok none ScratchState.empty (memOfBytes l) := by
      unfold scratchEnsure
      rw [if_pos hlen]
      rfl
    rw [hmem, hscr, hscrEns]
    simp [hslice, content, ScratchFrame.empty, cStringInlineWrite]
  refine ⟨content, hsrc, rfl, ?_⟩
  unfold CStringContentAt
  constructor
  · intro i hi
    rw [hslice] at hi ⊢
    have hi4 : i < 4 := by simpa using hi
    simp [cStringBufferByte, cStringInlineWrite, content, hi4, ScratchFrame.empty]
  · simp [cStringBufferByte, cStringInlineWrite, content, hslice, ScratchFrame.empty]

private theorem parser_unicodeNew_ascii_empty_post :
    (unicodeNew pinnedEnv).postOk sampleInvocation
      [.num (0 : Int), .num (0x7F : Int)]
      (.newRef 9) [] (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) := by
  unfold unicodeNew
  dsimp only
  refine ⟨9, [], by decide, ?_, rfl, rfl, ?_⟩
  · intro c hc; cases hc
  · rfl

private theorem parser_unicodeNew_codes_empty_post :
    (unicodeNew pinnedEnv).postOk sampleInvocation
      [.num (0 : Int), .num (unicodeCallMaxchar 0 : Int)]
      (.newRef 9) [] (sampleInvocation.alloc 9 (.str ⟨.ascii, []⟩)) := by
  have h := parser_unicodeNew_ascii_empty_post
  simpa [unicodeCallMaxchar, unicodeWidthC] using h

theorem witness_unicodeFromCodes_payload_empty :
    ∃ (st : PyStr) (t : Invocation) (m : Mem),
      ParserUnicodeCodePayload pinnedEnv t 9 st m m none ScratchFrame.empty 0 0 := by
  let st : PyStr := ⟨.ascii, []⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  let m : Mem := unicodePostImage pinnedEnv.layout.unicode t 9 .ascii 0
  have hnew : UnicodeNewSuccess pinnedEnv sampleInvocation t (0 : Int)
      (unicodeCallMaxchar 0 : Int) (.newRef 9) [] 9 st :=
    { postOk := parser_unicodeNew_codes_empty_post
      result := rfl
      freshHeap := by decide
      state := rfl
      sizeEq := by decide
      kindEq := by simp [st, unicodeCallMaxchar, unicodeWidthC, StrKind.ofMaxChar]
      bound := by intro c hc; cases hc }
  have hlook := parser_alloc_lookup_self_of_fresh (s := sampleInvocation)
    (o := 9) (obj := .str st) (by decide)
  have hlookT : t.heap.lookup 9 =
      some { obj := .str st, refcnt := 1, immortal := false } := by
    rw [show t = sampleInvocation.alloc 9 (.str st) from rfl]
    exact hlook
  have hstor := unicodeNewSuccess_storage hnew
  refine ⟨st, t, m, ?_⟩
  refine
    { string := ⟨?_, ?_, ?_, ?_⟩
      codePoints := ?_
      codePointsLen := ?_
      kind := ?_
      heap_pointer := ?_ }
  · exact hlookT
  · exact unicodePostImage_WF pinnedEnv.layout.unicode t 9 .ascii 0
  · simpa [m, st, unicodeCallMaxchar, unicodeWidthC, StrKind.ofMaxChar] using hstor
  · intro i hi
    simp [st] at hi
  · simp [st, codeValues, unicodeWidthC]
  · simp [st]
  · simp [st, unicodeCallMaxchar, unicodeWidthC, StrKind.ofMaxChar]
  · intro p hp
    cases hp

/-- A concrete non-empty inline `ParserUnicodeCodePayload` carrying one ASCII
code point, its post-write storage cell bytes, and the inline `fastCodes`
window value. -/
theorem witness_unicodeFromCodes_payload_nonempty :
    ∃ (st : PyStr) (t : Invocation) (mCode mPost : Mem),
      ParserUnicodeCodePayload pinnedEnv t 9 st mCode mPost none
        witnessFrameTwo 1 0x41 := by
  let st : PyStr := ⟨.ascii, [0x41]⟩
  let t : Invocation := sampleInvocation.alloc 9 (.str st)
  have hlookT : t.heap.lookup 9 =
      some { obj := .str st, refcnt := 1, immortal := false } := by
    unfold t st
    rw [parser_alloc_lookup_self_of_fresh (s := sampleInvocation) (o := 9)
      (obj := .str ⟨.ascii, [0x41]⟩) (by decide)]
  let base : Mem := unicodePostImage pinnedEnv.layout.unicode t 9 .ascii 1
  have hstorBase : UnicodeStorageAt pinnedEnv.layout.unicode base
      (unicodeAllocPtr 9) (unicodeDataOffset pinnedEnv.layout.unicode .ascii)
      (unicodeUnitSize .ascii) 1 := by
    have hlook : t.heap.lookup 9 =
        some { obj := .str st, refcnt := 1, immortal := false } := hlookT
    have hs := unicodePostImage_storage (L := pinnedEnv.layout.unicode)
      (t := t) (o := 9) (st := st) hlook
    simpa [base, st] using hs
  obtain ⟨c, hc, hgen, howner, hoff, hwid, hmut, hext⟩ := hstorBase
  let c' : Cell :=
    { c with
        bytes := fun j => if j = unicodeDataOffset pinnedEnv.layout.unicode .ascii
          then 0x41 else 0
        init := fun _ => true }
  let mPost : Mem := base.setCell 9 c'
  have hmWF : base.WF := by
    simpa [base] using
      unicodePostImage_WF pinnedEnv.layout.unicode t 9 .ascii 1
  have hmPostWF : mPost.WF := by
    apply Mem.setCell_wf hmWF hc
    simp [c', hgen]
  have hstorPost : UnicodeStorageAt pinnedEnv.layout.unicode mPost
      (unicodeAllocPtr 9) (unicodeDataOffset pinnedEnv.layout.unicode .ascii)
      (unicodeUnitSize .ascii) 1 := by
    refine ⟨c', ?_, hgen, howner, hoff, hwid, hmut, ?_⟩
    · show mPost.cells 9 = some c'
      simp [mPost, Mem.setCell]
    · simp [c', hext]
  have hcontent : UnicodeStorageContent pinnedEnv.layout.unicode mPost 9 st := by
    intro i hi
    have hi0 : i = 0 := by simp [st] at hi; omega
    subst hi0
    unfold memNat
    have hcell : mPost.cells (unicodeAllocPtr 9).prov.id = some c' := by
      simp [mPost, Mem.setCell, unicodeAllocPtr]
    rw [hcell]
    simp [c', st, unicodeDataOffset, unicodeUnitSize, hoff, Cell.bytesNat,
      Cell.toAlloc, Zjson.Semantics.Model.Ptr.bytesNat]
  have hcp : st.codePoints = codeValues Mem.empty none witnessFrameTwo 1
      (unicodeWidthC 0x41) := by
    have hw0 := witness_fastCodes_writes.1
    simp [st, codeValues, codeWordAt, unicodeWidthC, unicodeFromCodesMask, hw0]
  refine ⟨st, t, Mem.empty, mPost, ?_⟩
  refine
    { string := ⟨hlookT, hmPostWF, hstorPost, hcontent⟩
      codePoints := hcp
      codePointsLen := rfl
      kind := ?_
      heap_pointer := ?_ }
  · simp [st, unicodeCallMaxchar, unicodeWidthC, StrKind.ofMaxChar]
  · intro p hp
    cases hp

private def witnessFrameState (l : List UInt8) (f : ScratchFrame) (i : Nat) :
    ParserState :=
  { witnessState (ByteString.literal l) i witnessRootSink with
      mem := docFrameMem l f }

private theorem witnessFrameState_parserInv (l : List UInt8)
    (f : ScratchFrame) (i : Nat) (hi : i ≤ l.length) :
    ParserInv sampleSingletons (witnessFrameState l f i) := by
  have hdom : FusedDomInv sampleSingletons (docFrameMem l f) witnessRootSink :=
    witnessRootSink_domInv_mem (docFrameMem l f) (docFrameMem_WF l f)
  have hids : initialKeyCache.ids = [] := by
    obtain ⟨_, _, _, _, _, hids, _⟩ := witness_keyCache_initial
    exact hids
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [witnessFrameState, witnessState, ByteString.length_eq_size] using hi
  · unfold ParserRefusalWellFormed
    refine ⟨?_, ?_⟩
    · simp [witnessFrameState, witnessState]
    · intro hd; cases hd
  · have hmem : (witnessFrameState l f i).mem = docFrameMem l f := rfl
    have hsnk : (witnessFrameState l f i).snk = witnessRootSink := rfl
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

private theorem witnessFrameState_docMem (l : List UInt8) (f : ScratchFrame)
    (i : Nat) (hi : i ≤ l.length) (hlen : l.length < 2 ^ 63) :
    ParserDocMem (witnessFrameState l f i) (docOfBytes l) := by
  have hbase := witness_docMem l i hi hlen
  apply hbase.of_cell_stable (s' := witnessFrameState l f i)
  · rfl
  · rfl
  · unfold DocPtr.CellStable
    show (docFrameMem l f).cells (docOfBytes l).ptr.prov.id =
      (witnessDocState l i).mem.cells (docOfBytes l).ptr.prov.id
    have hstate : (witnessDocState l i).mem = memOfBytes l := rfl
    rw [hstate]
    have hid : (docOfBytes l).ptr.prov.id = 0 := rfl
    rw [hid]
    exact docFrameMem_cells_zero l f

private theorem witnessFrameState_scratchCoupling (l : List UInt8)
    (f : ScratchFrame) (i : Nat) :
    ParserScratchCoupling (witnessFrameState l f i) f := by
  apply ParserScratchCoupling.of_cell
  · simp [witnessFrameState, witnessState, witnessRootSink, witnessSink,
      ScratchState.WF, ScratchState.empty]
  · have hcell := docFrameMem_cells_one l f
    have hid : scratchFramePtr.prov.id = 1 := rfl
    rw [hid]
    exact hcell

/-- A concrete frame-cell update witness: the coupled state's frame cell is
replaced by `ScratchFrame.cell witnessFrameTwo` while the scratch invariant is
preserved. -/
theorem witness_scratchCoupling_update :
    ParserScratchCoupling
      { witnessFrameState [] ScratchFrame.empty 0 with
          mem := (witnessFrameState [] ScratchFrame.empty 0).mem.setCell
            scratchFramePtr.prov.id (ScratchFrame.cell witnessFrameTwo) }
      witnessFrameTwo := by
  apply ParserScratchCoupling.update_frame_cell
    (framePtr := scratchFramePtr)
  · exact witnessFrameState_scratchCoupling [] ScratchFrame.empty 0
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp [witnessFrameState, witnessState, witnessRootSink, witnessSink,
      ScratchState.WF, ScratchState.empty, ScratchState.residentCap, Mem.setCell,
      ScratchFrame.cell]

/-- A concrete inhabited `ParserSourcePrereq` over the nonempty document, the
coupled frame cell with nonempty `fastCodes` words, and the inline scratch
coupling. -/
theorem witness_sourcePrereq :
    ParserSourcePrereq sampleSingletons
      (witnessFrameState [0x22, 0x61, 0x62, 0x63, 0x22] witnessFrameTwo 0)
      (docOfBytes [0x22, 0x61, 0x62, 0x63, 0x22])
      witnessFrameTwo :=
  ParserSourcePrereq.of_parts
    (witnessFrameState_parserInv [0x22, 0x61, 0x62, 0x63, 0x22]
      witnessFrameTwo 0 (by decide))
    (witnessFrameState_docMem [0x22, 0x61, 0x62, 0x63, 0x22]
      witnessFrameTwo 0 (by decide) (by decide))
    (witnessFrameState_scratchCoupling [0x22, 0x61, 0x62, 0x63, 0x22]
      witnessFrameTwo 0)

theorem witness_docBody_contract :
    let l : List UInt8 := [0x22, 0x61, 0x62, 0x63, 0x22]
    let s := witnessDocState l 0
    let d := docOfBytes l
    ParserDocMem s d ∧
      (d.span 1 3).ptr.width = 1 ∧
      (d.span 1 3).ptr.prov.id ≠ 99 ∧
      (∀ k, k < 3 → (d.span 1 3).ptr.Readable s.mem k) ∧
      (∀ k, k < 3 →
        asciiSourceByte s.mem (d.span 1 3).ptr k = parserByte s (1 + k)) := by
  dsimp only
  have hdoc : ParserDocMem (witnessDocState [0x22, 0x61, 0x62, 0x63, 0x22] 0)
      (docOfBytes [0x22, 0x61, 0x62, 0x63, 0x22]) :=
    witness_docMem [0x22, 0x61, 0x62, 0x63, 0x22] 0 (by decide) (by decide)
  let l : List UInt8 := [0x22, 0x61, 0x62, 0x63, 0x22]
  let s := witnessDocState l 0
  let d := docOfBytes l
  have hlift : ParserDocLift s d s.mem := rfl
  have hbody := hdoc.docBody_source_contract
    (m := s.mem) hlift (bodyStart := 1) (bodyLen := 3)
    (by simp [s, witnessDocState, witnessState, ByteString.size_literal])
    99 (by decide)
  refine ⟨hdoc, ?_⟩
  simpa [l, s, d] using hbody

end Zjson.ParserProof.FusedRefinement
