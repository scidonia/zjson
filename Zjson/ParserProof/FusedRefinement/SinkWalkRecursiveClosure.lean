/-
Source-level closure of the four owned recursive sink-walk slices
`parseValueAt`, `objectLoop`, `arrayLoop` and `walk`
(`python/src/zigolean_sink.zig:448-455,497-560,564-603,686-736`), together
with the shared `valueAtToken` dispatch
(`python/src/zigolean_sink.zig:458-493`) used by those slices.

The model reuses the receiver, sink-method and extern-oracle interfaces of
`SinkWalkClosure`: `SinkCtx` carries the mutable context fields, `SinkOps` the
sink methods, `SinkWalkExterns` the two `walkBody` boundaries and
`SinkGapRecoverOp` the `scalarAt` gap-recovery boundary.  The five mutually
recursive functions are given explicit fuel; `swWalkOutOfFuel` is a distinct
model-only sentinel result that the sentinel-band adequacy theorem shows
unreachable over the source staging domain.  `SinkCtx.ep` is a total function;
`SinkSentinel ep n L` records only the eight staged sentinel slots
`L .. L+7` initialized by `flat_sentinels`, and the cursor-width results keep
all walked entry accesses within that staged band.  `SinkWalkWidth` and
`SinkCtxWidth` record the `u32` entry/`xp` arrays, `u64` lengths/cursors and
`xj` body cursor, ordered adjacent entry positions, and the external validator
cursor width boundary `SinkWalkExternsWidth`; `advanceXj_width` and the
`*_xj_lt` lemmas establish that both `advanceXj` and validator cursor updates
stay inside the source widths.
-/
import Zjson.ParserProof.FusedRefinement.SinkWalkClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

/-! ## Exact source pins -/

/-- Exact text of `fn parseValueAt` (`python/src/zigolean_sink.zig:448-455`). -/
def parseValueAtSinkSourceText : String :=
  "fn parseValueAt(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {\n" ++
  "    const p: u32 = c.ep[@intCast(c.k)];\n" ++
  "    c.k += 1;\n" ++
  "    var k: u64 = c.k;\n" ++
  "    const r = valueAtToken(empty, policy, c, p, depth, &k);\n" ++
  "    c.k = k;\n" ++
  "    return r;\n" ++
  "}\n"

/-- Exact text of `inline fn valueAtToken` (`python/src/zigolean_sink.zig:458-493`). -/
def valueAtTokenSinkSourceText : String :=
  "inline fn valueAtToken(\n" ++
  "    comptime empty: bool,\n" ++
  "    comptime policy: bool,\n" ++
  "    c: anytype,\n" ++
  "    p: u32,\n" ++
  "    depth: u64,\n" ++
  "    k: *u64,\n" ++
  ") c_int {\n" ++
  "    const pu: u64 = @as(u64, p);\n" ++
  "    if (pu >= c.n) return walkInvalid(c.err, reason_unexpected_byte, pu);\n" ++
  "    const c0 = c.b[@intCast(pu)];\n" ++
  "    if (c0 == '{') {\n" ++
  "        if (depth >= c.depth_lim) return walkLimit(c.err, reason_depth_exceeded, pu);\n" ++
  "        c.sink.beginObject() catch |e| return sinkFail(c, e);\n" ++
  "        c.k = k.*;\n" ++
  "        const r = objectLoop(empty, policy, c, depth + 1);\n" ++
  "        if (r != walk_ok) return r;\n" ++
  "        k.* = c.k;\n" ++
  "        return walk_ok;\n" ++
  "    }\n" ++
  "    if (c0 == '[') {\n" ++
  "        if (depth >= c.depth_lim) return walkLimit(c.err, reason_depth_exceeded, pu);\n" ++
  "        c.sink.beginArray() catch |e| return sinkFail(c, e);\n" ++
  "        c.k = k.*;\n" ++
  "        const r = arrayLoop(empty, policy, c, depth + 1);\n" ++
  "        if (r != walk_ok) return r;\n" ++
  "        k.* = c.k;\n" ++
  "        return walk_ok;\n" ++
  "    }\n" ++
  "    if (c0 == '\"') {\n" ++
  "        const close: u32 = c.ep[@intCast(k.*)];\n" ++
  "        k.* += 1;\n" ++
  "        return stringValueAt(empty, policy, c, p, close, c.n);\n" ++
  "    }\n" ++
  "    return scalarAt(c, p, c.ep[@intCast(k.*)], k.*, c.n);\n" ++
  "}\n"

/-- Exact text of `fn objectLoop` (`python/src/zigolean_sink.zig:497-560`). -/
def objectLoopSinkSourceText : String :=
  "fn objectLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {\n" ++
  "    var k: u64 = c.k;\n" ++
  "    const b = c.b;\n" ++
  "    const n = c.n;\n" ++
  "    const ep = c.ep;\n" ++
  "\n" ++
  "    // obj_first / obj_key: peek the key's or close brace's position.\n" ++
  "    var p_raw: u32 = ep[@intCast(k)];\n" ++
  "    var pu: u64 = @as(u64, p_raw);\n" ++
  "    if (pu >= n) return walkInvalid(c.err, reason_unexpected_byte, pu);\n" ++
  "    if (b[@intCast(pu)] == '}') {\n" ++
  "        k += 1;\n" ++
  "        c.sink.endObject() catch |e| return sinkFail(c, e);\n" ++
  "        c.k = k;\n" ++
  "        return walk_ok;\n" ++
  "    }\n" ++
  "    if (b[@intCast(pu)] != '\"') return walkInvalid(c.err, reason_unexpected_byte, pu);\n" ++
  "    k += 1;\n" ++
  "    var quote: u32 = p_raw;\n" ++
  "\n" ++
  "    while (true) {\n" ++
  "        // key_body\n" ++
  "        const close: u32 = ep[@intCast(k)];\n" ++
  "        k += 1;\n" ++
  "        if (@as(u64, close) >= n)\n" ++
  "            return walkInvalid(c.err, reason_unexpected_end, @as(u64, quote));\n" ++
  "        {\n" ++
  "            const r = walkBody(empty, policy, c, quote, close, true);\n" ++
  "            if (r != walk_ok) return r;\n" ++
  "        }\n" ++
  "        // expect_colon\n" ++
  "        p_raw = ep[@intCast(k)];\n" ++
  "        k += 1;\n" ++
  "        pu = @as(u64, p_raw);\n" ++
  "        if (pu >= n) return walkInvalid(c.err, reason_expected_colon, pu);\n" ++
  "        if (b[@intCast(pu)] != ':') return walkInvalid(c.err, reason_expected_colon, pu);\n" ++
  "        // value\n" ++
  "        {\n" ++
  "            const vp: u32 = ep[@intCast(k)];\n" ++
  "            k += 1;\n" ++
  "            const r = valueAtToken(empty, policy, c, vp, depth, &k);\n" ++
  "            if (r != walk_ok) return r;\n" ++
  "        }\n" ++
  "        // after_value, object frame\n" ++
  "        p_raw = ep[@intCast(k)];\n" ++
  "        k += 1;\n" ++
  "        pu = @as(u64, p_raw);\n" ++
  "        if (pu >= n) return walkInvalid(c.err, reason_expected_comma, pu);\n" ++
  "        const c1 = b[@intCast(pu)];\n" ++
  "        if (c1 == '}') {\n" ++
  "            c.sink.endObject() catch |e| return sinkFail(c, e);\n" ++
  "            c.k = k;\n" ++
  "            return walk_ok;\n" ++
  "        }\n" ++
  "        if (c1 != ',') return walkInvalid(c.err, reason_expected_comma, pu);\n" ++
  "        // obj_key\n" ++
  "        p_raw = ep[@intCast(k)];\n" ++
  "        pu = @as(u64, p_raw);\n" ++
  "        if (pu >= n) return walkInvalid(c.err, reason_unexpected_byte, pu);\n" ++
  "        if (b[@intCast(pu)] != '\"') return walkInvalid(c.err, reason_unexpected_byte, pu);\n" ++
  "        k += 1;\n" ++
  "        quote = p_raw;\n" ++
  "    }\n" ++
  "}\n"

/-- Exact text of `fn arrayLoop` (`python/src/zigolean_sink.zig:564-603`). -/
def arrayLoopSinkSourceText : String :=
  "fn arrayLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {\n" ++
  "    var k: u64 = c.k;\n" ++
  "    const b = c.b;\n" ++
  "    const n = c.n;\n" ++
  "    const ep = c.ep;\n" ++
  "\n" ++
  "    // arr_first: peek the close bracket's or the value's position.\n" ++
  "    const p_raw: u32 = ep[@intCast(k)];\n" ++
  "    const pu: u64 = @as(u64, p_raw);\n" ++
  "    if (pu >= n) return walkInvalid(c.err, reason_unexpected_byte, pu);\n" ++
  "    if (b[@intCast(pu)] == ']') {\n" ++
  "        k += 1;\n" ++
  "        c.sink.endArray() catch |e| return sinkFail(c, e);\n" ++
  "        c.k = k;\n" ++
  "        return walk_ok;\n" ++
  "    }\n" ++
  "\n" ++
  "    while (true) {\n" ++
  "        // value\n" ++
  "        {\n" ++
  "            const vp: u32 = ep[@intCast(k)];\n" ++
  "            k += 1;\n" ++
  "            const r = valueAtToken(empty, policy, c, vp, depth, &k);\n" ++
  "            if (r != walk_ok) return r;\n" ++
  "        }\n" ++
  "        // after_value, array frame\n" ++
  "        const np: u32 = ep[@intCast(k)];\n" ++
  "        k += 1;\n" ++
  "        const nu: u64 = @as(u64, np);\n" ++
  "        if (nu >= n) return walkInvalid(c.err, reason_expected_comma, nu);\n" ++
  "        const c1 = b[@intCast(nu)];\n" ++
  "        if (c1 == ']') {\n" ++
  "            c.sink.endArray() catch |e| return sinkFail(c, e);\n" ++
  "            c.k = k;\n" ++
  "            return walk_ok;\n" ++
  "        }\n" ++
  "        if (c1 != ',') return walkInvalid(c.err, reason_expected_comma, nu);\n" ++
  "        // value\n" ++
  "    }\n" ++
  "}\n"

/-- Exact text of `fn walk` (`python/src/zigolean_sink.zig:686-736`). -/
def walkSinkSourceText : String :=
  "fn walk(\n" ++
  "    comptime S: type,\n" ++
  "    comptime empty: bool,\n" ++
  "    comptime policy: bool,\n" ++
  "    win: [*]const u8,\n" ++
  "    n: u64,\n" ++
  "    ep: [*]const u32,\n" ++
  "    xp: [*]const u32,\n" ++
  "    nxp: u64,\n" ++
  "    any_hi: bool,\n" ++
  "    lim: *const LoadsLimits,\n" ++
  "    sink: *S,\n" ++
  "    refuse_reason: *u64,\n" ++
  "    refuse_offset: *u64,\n" ++
  "    sink_error: *?Fail,\n" ++
  "    err: *LoadsError,\n" ++
  ") c_int {\n" ++
  "    var c = Ctx(S){\n" ++
  "        .sink = sink,\n" ++
  "        .win = win,\n" ++
  "        .n = n,\n" ++
  "        .b = win,\n" ++
  "        .ep = ep,\n" ++
  "        .xp = xp,\n" ++
  "        .nxp = nxp,\n" ++
  "        .depth_lim = if (lim.max_depth < max_depth_bound) lim.max_depth else max_depth_bound,\n" ++
  "        .k = 0,\n" ++
  "        .xj = 0,\n" ++
  "        .any_hi = any_hi,\n" ++
  "        .refuse_reason = refuse_reason,\n" ++
  "        .refuse_offset = refuse_offset,\n" ++
  "        .sink_error = sink_error,\n" ++
  "        .err = err,\n" ++
  "    };\n" ++
  "\n" ++
  "    err.result = walk_ok;\n" ++
  "    err.reason = reason_none;\n" ++
  "    err.offset = 0;\n" ++
  "\n" ++
  "    const r = parseValueAt(empty, policy, &c, 0);\n" ++
  "    if (r != walk_ok) return r;\n" ++
  "\n" ++
  "    // after_value at the root: the sentinel is `n`; any entry below it is\n" ++
  "    // trailing data.\n" ++
  "    const nxt: u64 = c.ep[@intCast(c.k)];\n" ++
  "    if (nxt < n) return walkInvalid(err, reason_trailing_data, nxt);\n" ++
  "    err.result = walk_ok;\n" ++
  "    err.reason = reason_none;\n" ++
  "    err.offset = 0;\n" ++
  "    return walk_ok;\n" ++
  "}\n"

def sinkParseValueAtSha256 : String :=
  "3256778cd6341ccfde63f8b1ff19cca44a6bd4d0eade83b4a2f68b6f4e901200"

def sinkValueAtTokenSha256 : String :=
  "7fa987c629d282b39815e0498987cc035f81f90a5989ac2c5401ea0e1c66ff55"

def sinkObjectLoopSha256 : String :=
  "aac9f9c750e89aad2b2235194be2c317b9bdd9787a02020dba69f94e258ba4e0"

def sinkArrayLoopSha256 : String :=
  "6bceee44d5cdb590a63c5f15a02ca973d0e96889caefd21058cb3115a5933ff7"

def sinkWalkRootSha256 : String :=
  "93cf38bbd8bee1371442a4ad068beadb7ddf6198bd0b10f0f461aab59846701e"

def sinkRecursiveClosureSourcePins : List SinkWalkSourcePin :=
  [ ⟨"sink.parseValueAt", "python/src/zigolean_sink.zig", 448, 455,
      sinkParseValueAtSha256⟩,
    ⟨"sink.valueAtToken", "python/src/zigolean_sink.zig", 458, 493,
      sinkValueAtTokenSha256⟩,
    ⟨"sink.objectLoop", "python/src/zigolean_sink.zig", 497, 560,
      sinkObjectLoopSha256⟩,
    ⟨"sink.arrayLoop", "python/src/zigolean_sink.zig", 564, 603,
      sinkArrayLoopSha256⟩,
    ⟨"sink.walk", "python/src/zigolean_sink.zig", 686, 736,
      sinkWalkRootSha256⟩ ]

theorem sinkRecursiveClosurePins_count :
    sinkRecursiveClosureSourcePins.length = 5 := by
  decide

private def sinkRecursiveDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem sinkRecursiveClosurePins_digests :
    sinkRecursiveClosureSourcePins.all
      (fun p => sinkRecursiveDigestShape p.sliceSha256) = true := by
  decide

def sinkRecursiveClosurePinText : String → String
  | "sink.parseValueAt" => parseValueAtSinkSourceText
  | "sink.valueAtToken" => valueAtTokenSinkSourceText
  | "sink.objectLoop" => objectLoopSinkSourceText
  | "sink.arrayLoop" => arrayLoopSinkSourceText
  | "sink.walk" => walkSinkSourceText
  | _ => ""

#eval do
  sinkRecursiveClosureSourcePins.forM fun pin => do
    let text := sinkRecursiveClosurePinText pin.symbol
    let src ← IO.FS.readFile pin.path
    if text.length == 0 || (src.splitOn text).length ≤ 1 then
      throw (IO.userError s!"SinkWalk recursive source pin missing: {pin.symbol} in {pin.path}")
    let before := (src.splitOn text).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (text.toList.filter (fun c => c = '\n')).length
    if nlBefore + 1 ≠ pin.startLine || pin.startLine + nlIn - 1 ≠ pin.endLine then
      throw (IO.userError s!"SinkWalk recursive source pin line mismatch: {pin.symbol} at {pin.startLine}-{pin.endLine}")
  IO.println
    s!"SinkWalk recursive source pins: {sinkRecursiveClosureSourcePins.length} slices occur verbatim at their recorded line ranges"

/-! ## Source constants and domain preconditions -/

def swReasonExpectedColon : Nat := 10
def swReasonExpectedComma : Nat := 11
def swReasonDepthExceeded : Nat := 18
def swReasonTrailingData : Nat := 14
def swMaxDepthBound : Nat := 1024
def swWalkOutOfFuel : Nat := 255

/-- The eight sentinel slots initialized after the last staged entry by
`zigolean_sink.zig` (`flat_sentinels = 8`). -/
def swFlatSentinels : Nat := 8

@[simp] theorem swReasonExpectedColon_eq : swReasonExpectedColon = 10 := rfl
@[simp] theorem swReasonExpectedComma_eq : swReasonExpectedComma = 11 := rfl
@[simp] theorem swReasonDepthExceeded_eq : swReasonDepthExceeded = 18 := rfl
@[simp] theorem swReasonTrailingData_eq : swReasonTrailingData = 14 := rfl
@[simp] theorem swMaxDepthBound_eq : swMaxDepthBound = 1024 := rfl
@[simp] theorem swWalkOutOfFuel_eq : swWalkOutOfFuel = 255 := rfl

/-- Source `if (lim.max_depth < max_depth_bound) lim.max_depth else max_depth_bound`. -/
def swDepthLim (maxDepth : Nat) : Nat :=
  if maxDepth < swMaxDepthBound then maxDepth else swMaxDepthBound

/-- The piecewise fuel bounds for the five recursive slice functions.  Below
the sentinel bound the entry cursor and remaining depth both decrease on
recursive calls; at or past the sentinel every slice refuses immediately, so
only its small terminal constant is needed. -/
def swFuelV (L D k depth : Nat) : Nat :=
  if k < L then 2 * (L - k) + (D - depth) + 5 else 2

def swFuelObj (L D k depth : Nat) : Nat :=
  if k < L then 2 * (L - k) + (D - depth) + 5 else 1

def swFuelMem (L D k depth : Nat) : Nat :=
  if k < L then 2 * (L - k) + (D - depth) + 6 else 1

def swFuelArr (L D k depth : Nat) : Nat :=
  if k < L then 2 * (L - k) + (D - depth) + 5 else 1

def swFuelStep (L D k depth : Nat) : Nat :=
  if k < L then 2 * (L - k) + (D - depth) + 4 else 3

/-- The staged sentinel geometry: the eight slots `L .. L+7` initialized by
`flat_sentinels` name the document end `n`. The staged entry array has no
initialized slots beyond this band. -/
structure SinkSentinel (ep : Nat → Nat) (n L : Nat) : Prop where
  sentinel : ∀ s, s < swFlatSentinels → ep (L + s) = n

/-- The arguments of source `walk`, including the initial contents of the
caller-owned out-parameters that `Ctx` reaches through pointers. -/
structure SinkWalkArgs (σ : Type) where
  win : Nat → UInt8
  n : Nat
  ep : Nat → Nat
  xp : Nat → Nat
  nxp : Nat
  any_hi : Bool
  max_depth : Nat
  sink : σ
  refuse_reason : Nat
  refuse_offset : Nat
  sink_error : Option SinkFail

/-- Source-width domain of the sink walk arguments: `n` and `max_depth` are
`u64`, every entry is a `u32`, and the bounded depth stays inside `u64`. -/
structure SinkWalkWidth {σ : Type} (a : SinkWalkArgs σ) (L : Nat) : Prop where
  n_lt : a.n < 2 ^ 64
  ep_lt : ∀ i, a.ep i < 2 ^ 32
  max_depth_lt : a.max_depth < 2 ^ 64
  /-- `xp` entries are `u32` and `nxp` is `u64` in the source `walk`
  signature. -/
  xp_lt : ∀ i, a.xp i < 2 ^ 32
  nxp_lt : a.nxp < 2 ^ 64
  /-- Before the sentinel cutoff, staged token positions are strictly ordered,
  so every string key/body passed to `walkBody` has `quote < close`. -/
  ep_order : ∀ i, i + 1 < L -> a.ep i < a.ep (i + 1)

/-- External validator width boundary: the delegated validator returns its
`u64` cursor `xj` inside the source width. -/
def SinkWalkExternsWidth (ext : SinkWalkExterns) : Prop :=
  ∀ win quote close xp xj nxp,
    (ext.validateBody win quote close xp xj nxp).1 < 2 ^ 64

/-- The immutable walk environment is preserved by every context update. -/
def SinkFrame {σ : Type} (c c' : SinkCtx σ) : Prop :=
  c'.win = c.win ∧ c'.n = c.n ∧ c'.b = c.b ∧ c'.ep = c.ep ∧
    c'.xp = c.xp ∧ c'.nxp = c.nxp ∧ c'.depth_lim = c.depth_lim ∧
    c'.any_hi = c.any_hi

/-- Write the refusal record fields, as `walkInvalid`/`walkLimit` do. -/
def swWithErr {σ : Type} (c : SinkCtx σ) (code reason offset : Nat) :
    SinkCtx σ :=
  { c with err_result := code, err_reason := reason, err_offset := offset }

/-- Set only the entry cursor, as the loop exits do. -/
def swWithK {σ : Type} (c : SinkCtx σ) (k : Nat) : SinkCtx σ :=
  { c with k := k }

/-- Set the sink state and entry cursor together. -/
def swWithSinkK {σ : Type} (c : SinkCtx σ) (s : σ) (k : Nat) :
    SinkCtx σ :=
  { c with sink := s, k := k }

/-- Set the sink state and record the caught sink error. -/
def swWithSinkError {σ : Type} (c : SinkCtx σ) (s : σ) (e : SinkFail) :
    SinkCtx σ :=
  { c with sink := s, sink_error := some e }

/-! ## Fuel-indexed mutual model -/

mutual

/-- Source `valueAtToken`: the first-byte dispatch at `p` with current depth
and local pointer `k`.  Returns `(context, local k, result code)`. -/
def sinkValueAtTokenAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    Nat → SinkCtx σ → Nat → Nat → Nat → SinkCtx σ × Nat × Nat
  | 0, c, _, _, k => (c, k, swWalkOutOfFuel)
  | f + 1, c, p, depth, k =>
      if p ≥ c.n then
        let out := sinkWalkInvalidModel c swReasonUnexpectedByte p
        (out.1, k, out.2)
      else if c.b p = 0x7B then
        if depth ≥ c.depth_lim then
          let out := sinkWalkLimitModel c swReasonDepthExceeded p
          (out.1, k, out.2)
        else
          let (σ', br) := ops.beginObject c.sink
          let c1 := { c with sink := σ' }
          match br with
          | .error e =>
              let out := sinkFailModel c1 e
              (out.1, k, out.2)
          | .ok _ =>
              let c2 := { c1 with k := k }
              let (c3, r) :=
                sinkObjectLoopAux ops ext gap empty policy f c2 (depth + 1)
              if r ≠ swWalkOk then (c3, k, r)
              else (c3, c3.k, swWalkOk)
      else if c.b p = 0x5B then
        if depth ≥ c.depth_lim then
          let out := sinkWalkLimitModel c swReasonDepthExceeded p
          (out.1, k, out.2)
        else
          let (σ', br) := ops.beginArray c.sink
          let c1 := { c with sink := σ' }
          match br with
          | .error e =>
              let out := sinkFailModel c1 e
              (out.1, k, out.2)
          | .ok _ =>
              let c2 := { c1 with k := k }
              let (c3, r) :=
                sinkArrayLoopAux ops ext gap empty policy f c2 (depth + 1)
              if r ≠ swWalkOk then (c3, k, r)
              else (c3, c3.k, swWalkOk)
      else if c.b p = 0x22 then
        let close := c.ep k
        let k1 := k + 1
        let out := sinkStringValueAtModel ops ext empty policy c p close c.n
        (out.1, k1, out.2)
      else
        let out := sinkScalarAtModel ops gap c p (c.ep k) k c.n
        (out.1, k, out.2)

/-- Source `objectLoop`: the object-frame first look and initial key quote. -/
def sinkObjectLoopAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    Nat → SinkCtx σ → Nat → SinkCtx σ × Nat
  | 0, c, _ => (c, swWalkOutOfFuel)
  | f + 1, c, depth =>
      let k := c.k
      let pRaw := c.ep k
      if pRaw ≥ c.n then
        sinkWalkInvalidModel c swReasonUnexpectedByte pRaw
      else if c.b pRaw = 0x7D then
        let k1 := k + 1
        let (σ', br) := ops.endObject c.sink
        let c1 := { c with sink := σ' }
        match br with
        | .ok _ => ({ c1 with k := k1 }, swWalkOk)
        | .error e => sinkFailModel c1 e
      else if c.b pRaw ≠ 0x22 then
        sinkWalkInvalidModel c swReasonUnexpectedByte pRaw
      else
        sinkObjectMemberAux ops ext gap empty policy f c depth (k + 1) pRaw

/-- One `objectLoop` member iteration from the key-body close entry through
the value and after-value, continuing at the next key. -/
def sinkObjectMemberAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    Nat → SinkCtx σ → Nat → Nat → Nat → SinkCtx σ × Nat
  | 0, c, _, k, _ => (c, swWalkOutOfFuel)
  | f + 1, c, depth, k, quote =>
      let close := c.ep k
      let k1 := k + 1
      if close ≥ c.n then
        sinkWalkInvalidModel c swReasonUnexpectedEnd quote
      else
        let wb := sinkWalkBodyModel ops ext empty policy c quote close true
        if wb.2 ≠ swWalkOk then wb
        else
          let colonRaw := wb.1.ep k1
          let k2 := k1 + 1
          if colonRaw ≥ wb.1.n then
            sinkWalkInvalidModel wb.1 swReasonExpectedColon colonRaw
          else if wb.1.b colonRaw ≠ 0x3A then
            sinkWalkInvalidModel wb.1 swReasonExpectedColon colonRaw
          else
            let vp := wb.1.ep k2
            let k3 := k2 + 1
            let (cV, kV, rv) :=
              sinkValueAtTokenAux ops ext gap empty policy f wb.1 vp depth k3
            if rv ≠ swWalkOk then (cV, rv)
            else
              let afterRaw := cV.ep kV
              let k4 := kV + 1
              if afterRaw ≥ cV.n then
                sinkWalkInvalidModel cV swReasonExpectedComma afterRaw
              else if cV.b afterRaw = 0x7D then
                let (σ', br) := ops.endObject cV.sink
                let c1 := { cV with sink := σ' }
                match br with
                | .ok _ => ({ c1 with k := k4 }, swWalkOk)
                | .error e => sinkFailModel c1 e
              else if cV.b afterRaw ≠ 0x2C then
                sinkWalkInvalidModel cV swReasonExpectedComma afterRaw
              else
                let nextRaw := cV.ep k4
                if nextRaw ≥ cV.n then
                  sinkWalkInvalidModel cV swReasonUnexpectedByte nextRaw
                else if cV.b nextRaw ≠ 0x22 then
                  sinkWalkInvalidModel cV swReasonUnexpectedByte nextRaw
                else
                  sinkObjectMemberAux ops ext gap empty policy f cV depth
                    (k4 + 1) nextRaw

/-- Source `arrayLoop`: the array-frame first look and initial close. -/
def sinkArrayLoopAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    Nat → SinkCtx σ → Nat → SinkCtx σ × Nat
  | 0, c, _ => (c, swWalkOutOfFuel)
  | f + 1, c, depth =>
      let k := c.k
      let pRaw := c.ep k
      if pRaw ≥ c.n then
        sinkWalkInvalidModel c swReasonUnexpectedByte pRaw
      else if c.b pRaw = 0x5D then
        let k1 := k + 1
        let (σ', br) := ops.endArray c.sink
        let c1 := { c with sink := σ' }
        match br with
        | .ok _ => ({ c1 with k := k1 }, swWalkOk)
        | .error e => sinkFailModel c1 e
      else
        sinkArrayStepAux ops ext gap empty policy f c depth k

/-- One `arrayLoop` value and after-value iteration, continuing at the next
value position with the same local cursor. -/
def sinkArrayStepAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    Nat → SinkCtx σ → Nat → Nat → SinkCtx σ × Nat
  | 0, c, _, _ => (c, swWalkOutOfFuel)
  | f + 1, c, depth, k =>
      let vp := c.ep k
      let k1 := k + 1
      let (cV, kV, rv) :=
        sinkValueAtTokenAux ops ext gap empty policy f c vp depth k1
      if rv ≠ swWalkOk then (cV, rv)
      else
        let np := cV.ep kV
        let k2 := kV + 1
        if np ≥ cV.n then
          sinkWalkInvalidModel cV swReasonExpectedComma np
        else if cV.b np = 0x5D then
          let (σ', br) := ops.endArray cV.sink
          let c1 := { cV with sink := σ' }
          match br with
          | .ok _ => ({ c1 with k := k2 }, swWalkOk)
          | .error e => sinkFailModel c1 e
        else if cV.b np ≠ 0x2C then
          sinkWalkInvalidModel cV swReasonExpectedComma np
        else
          sinkArrayStepAux ops ext gap empty policy f cV depth k2

end

/-- Source `parseValueAt`: consume `ep[k]`, increment `c.k`, dispatch via
`valueAtToken`, and copy the resulting local cursor back to `c.k`. -/
def sinkParseValueAtAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkCtx σ × Nat :=
  let p := c.ep c.k
  let c0 := { c with k := c.k + 1 }
  let (c1, k1, r) :=
    sinkValueAtTokenAux ops ext gap empty policy f c0 p depth c0.k
  ({ c1 with k := k1 }, r)

/-- The context `walk` constructs before its parse call, with `err` reset to
`walk_ok`/reason 0/offset 0. -/
def sinkWalkInitialCtx {σ : Type} (a : SinkWalkArgs σ) : SinkCtx σ where
  sink := a.sink
  win := a.win
  n := a.n
  b := a.win
  ep := a.ep
  xp := a.xp
  nxp := a.nxp
  depth_lim := swDepthLim a.max_depth
  k := 0
  xj := 0
  any_hi := a.any_hi
  refuse_reason := a.refuse_reason
  refuse_offset := a.refuse_offset
  sink_error := a.sink_error
  err_result := swWalkOk
  err_reason := 0
  err_offset := 0

/-- Source `walk`: build `Ctx`, reset the error record, run `parseValueAt` at
the root, then refuse trailing entries or reset the record and accept. -/
def sinkWalkAux {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ) :
    SinkCtx σ × Nat :=
  let c0 := sinkWalkInitialCtx a
  let (c1, r) := sinkParseValueAtAux ops ext gap empty policy f c0 0
  if r ≠ swWalkOk then
    (c1, r)
  else
    let nxt := c1.ep c1.k
    if nxt < a.n then
      sinkWalkInvalidModel c1 swReasonTrailingData nxt
    else
      ({ c1 with err_result := swWalkOk, err_reason := 0, err_offset := 0 },
        swWalkOk)

/-! ## Source-fuel wrappers -/

def sinkValueAtTokenModel {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) : SinkCtx σ × Nat × Nat :=
  sinkValueAtTokenAux ops ext gap empty policy
    (swFuelV L c.depth_lim k depth) c p depth k

def sinkObjectLoopModel {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkCtx σ × Nat :=
  sinkObjectLoopAux ops ext gap empty policy
    (swFuelObj L c.depth_lim c.k depth) c depth

def sinkArrayLoopModel {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkCtx σ × Nat :=
  sinkArrayLoopAux ops ext gap empty policy
    (swFuelArr L c.depth_lim c.k depth) c depth

def sinkParseValueAtModel {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkCtx σ × Nat :=
  sinkParseValueAtAux ops ext gap empty policy
    (swFuelV L c.depth_lim (c.k + 1) depth) c depth

def swWalkFuel {σ : Type} (L : Nat) (a : SinkWalkArgs σ) : Nat :=
  swFuelV L (swDepthLim a.max_depth) 1 0

def sinkWalkModel {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ) :
    SinkCtx σ × Nat :=
  sinkWalkAux ops ext gap empty policy (swWalkFuel L a) a

/-! ## `valueAtToken` branch denotations -/

theorem sinkValueAtTokenAux_ge_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hp : p ≥ c.n) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedByte,
                err_offset := p }, k, swWalkInvalid) := by
  simp [sinkValueAtTokenAux, hp, sinkWalkInvalidModel, swWalkInvalid]

theorem sinkValueAtTokenAux_object_limit {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B)
    (hd : depth ≥ c.depth_lim) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      ({ c with err_result := swWalkLimit,
                err_reason := swReasonDepthExceeded,
                err_offset := p }, k, swWalkLimit) := by
  simp [sinkValueAtTokenAux, hge, hb, hd, sinkWalkLimitModel, swWalkLimit]

theorem sinkValueAtTokenAux_object_begin_fail {σ : Type}
    (ops : SinkOps σ) (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (e : SinkFail)
    (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B) (hd : ¬ depth ≥ c.depth_lim)
    (hob : ops.beginObject c.sink = (σ', .error e)) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      ({ { c with sink := σ' } with sink_error := some e }, k, swWalkFailed) := by
  simp [sinkValueAtTokenAux, hge, hb, hd, hob, sinkFailModel, swWalkFailed]

theorem sinkValueAtTokenAux_object_loop_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B) (hd : ¬ depth ≥ c.depth_lim)
    (hob : ops.beginObject c.sink = (σ', .ok ()))
    (hloop : sinkObjectLoopAux ops ext gap empty policy f
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r ≠ swWalkOk) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      (c3, k, r) := by
  have hr0 : r ≠ 0 := by simpa [swWalkOk] using hr
  simp [sinkValueAtTokenAux, hge, hb, hd, hob, hloop, swWalkOk, hr0]

theorem sinkValueAtTokenAux_object_loop_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B) (hd : ¬ depth ≥ c.depth_lim)
    (hob : ops.beginObject c.sink = (σ', .ok ()))
    (hloop : sinkObjectLoopAux ops ext gap empty policy f
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r = swWalkOk) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      (c3, c3.k, swWalkOk) := by
  simp [sinkValueAtTokenAux, hge, hb, hd, hob, hloop, hr]

theorem sinkValueAtTokenAux_array_limit {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B)
    (hb : c.b p = 0x5B) (hd : depth ≥ c.depth_lim) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      ({ c with err_result := swWalkLimit,
                err_reason := swReasonDepthExceeded,
                err_offset := p }, k, swWalkLimit) := by
  simp [sinkValueAtTokenAux, hge, hbr, hb, hd, sinkWalkLimitModel,
    swWalkLimit]

theorem sinkValueAtTokenAux_array_begin_fail {σ : Type}
    (ops : SinkOps σ) (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (e : SinkFail)
    (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B) (hb : c.b p = 0x5B)
    (hd : ¬ depth ≥ c.depth_lim)
    (hab : ops.beginArray c.sink = (σ', .error e)) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      ({ { c with sink := σ' } with sink_error := some e }, k, swWalkFailed) := by
  simp [sinkValueAtTokenAux, hge, hbr, hb, hd, hab, sinkFailModel,
    swWalkFailed]

theorem sinkValueAtTokenAux_array_loop_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B) (hb : c.b p = 0x5B)
    (hd : ¬ depth ≥ c.depth_lim)
    (hab : ops.beginArray c.sink = (σ', .ok ()))
    (hloop : sinkArrayLoopAux ops ext gap empty policy f
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r ≠ swWalkOk) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      (c3, k, r) := by
  have hr0 : r ≠ 0 := by simpa [swWalkOk] using hr
  simp [sinkValueAtTokenAux, hge, hbr, hb, hd, hab, hloop, swWalkOk, hr0]

theorem sinkValueAtTokenAux_array_loop_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B) (hb : c.b p = 0x5B)
    (hd : ¬ depth ≥ c.depth_lim)
    (hab : ops.beginArray c.sink = (σ', .ok ()))
    (hloop : sinkArrayLoopAux ops ext gap empty policy f
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r = swWalkOk) :
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      (c3, c3.k, swWalkOk) := by
  simp [sinkValueAtTokenAux, hge, hbr, hb, hd, hab, hloop, hr]

theorem sinkValueAtTokenAux_string {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B)
    (hba : c.b p ≠ 0x5B) (hb : c.b p = 0x22) :
    let out := sinkStringValueAtModel ops ext empty policy c p (c.ep k) c.n
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      (out.1, k + 1, out.2) := by
  simp [sinkValueAtTokenAux, hge, hbr, hba, hb]

theorem sinkValueAtTokenAux_scalar {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B)
    (hba : c.b p ≠ 0x5B) (hbs : c.b p ≠ 0x22) :
    let out := sinkScalarAtModel ops gap c p (c.ep k) k c.n
    sinkValueAtTokenAux ops ext gap empty policy (f + 1) c p depth k =
      (out.1, k, out.2) := by
  simp [sinkValueAtTokenAux, hge, hbr, hba, hbs]

/-! ## `parseValueAt` denotation -/

theorem sinkParseValueAtAux_eq {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat) :
    sinkParseValueAtAux ops ext gap empty policy f c depth =
      let p := c.ep c.k
      let c0 := { c with k := c.k + 1 }
      let out :=
        sinkValueAtTokenAux ops ext gap empty policy f c0 p depth c0.k
      (swWithK out.1 out.2.1, out.2.2) := by
  simp [sinkParseValueAtAux, swWithK]

theorem sinkParseValueAtAux_ge_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : c.ep c.k ≥ c.n) :
    sinkParseValueAtAux ops ext gap empty policy (f + 1) c depth =
      ({ { c with k := c.k + 1 } with
          err_result := swWalkInvalid,
          err_reason := swReasonUnexpectedByte,
          err_offset := c.ep c.k }, swWalkInvalid) := by
  have hv := sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f
    { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1) hp
  simp [sinkParseValueAtAux_eq, hv, sinkWalkInvalidModel, swWalkInvalid,
    swWithK]

/-! ## `objectLoop` branch denotations -/

private theorem ne_zero_of_ne_walkOk {r : Nat} (h : r ≠ swWalkOk) : r ≠ 0 := by
  simpa [swWalkOk] using h

private theorem eq_zero_of_eq_walkOk {r : Nat} (h : r = swWalkOk) : r = 0 := by
  simpa [swWalkOk] using h

theorem sinkObjectLoopAux_first_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : c.ep c.k ≥ c.n) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedByte,
                err_offset := c.ep c.k }, swWalkInvalid) := by
  simp [sinkObjectLoopAux, hp, sinkWalkInvalidModel, swWalkInvalid]

theorem sinkObjectLoopAux_first_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x7D)
    (hcall : ops.endObject c.sink = (σ', .ok ())) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ { c with sink := σ' } with k := c.k + 1 }, swWalkOk) := by
  simp [sinkObjectLoopAux, hp, hb, hcall, swWalkOk]

theorem sinkObjectLoopAux_first_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (e : SinkFail) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x7D)
    (hcall : ops.endObject c.sink = (σ', .error e)) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ { c with sink := σ' } with sink_error := some e }, swWalkFailed) := by
  simp [sinkObjectLoopAux, hp, hb, hcall, sinkFailModel, swWalkFailed]

theorem sinkObjectLoopAux_first_bad_quote {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : ¬ c.ep c.k ≥ c.n) (hcl : c.b (c.ep c.k) ≠ 0x7D)
    (hq : c.b (c.ep c.k) ≠ 0x22) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedByte,
                err_offset := c.ep c.k }, swWalkInvalid) := by
  simp [sinkObjectLoopAux, hp, hcl, hq, sinkWalkInvalidModel, swWalkInvalid]

theorem sinkObjectLoopAux_first_key {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : ¬ c.ep c.k ≥ c.n) (hcl : c.b (c.ep c.k) ≠ 0x7D)
    (hq : c.b (c.ep c.k) = 0x22) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      sinkObjectMemberAux ops ext gap empty policy f c depth (c.k + 1)
        (c.ep c.k) := by
  simp [sinkObjectLoopAux, hp, hcl, hq]

/-! ## `objectMemberAux` branch denotations -/

theorem sinkObjectMember_close_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth k quote : Nat)
    (hclose : c.ep k ≥ c.n) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedEnd,
                err_offset := quote }, swWalkInvalid) := by
  simp [sinkObjectMemberAux, hclose, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedEnd]

theorem sinkObjectMember_walkBody_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hfail : wb.2 ≠ swWalkOk) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote = wb := by
  have hfail0 := ne_zero_of_ne_walkOk hfail
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hfail0]

theorem sinkObjectMember_colon_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon : wb.1.ep (k + 1) ≥ wb.1.n) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr wb.1 swWalkInvalid swReasonExpectedColon
        (wb.1.ep (k + 1)), swWalkInvalid) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon,
    sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedColon, swWithErr]

theorem sinkObjectMember_colon_byte {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr wb.1 swWalkInvalid swReasonExpectedColon
        (wb.1.ep (k + 1)), swWalkInvalid) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedColon,
    swWithErr]

theorem sinkObjectMember_value_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hfail : outV.2.2 ≠ swWalkOk) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (outV.1, outV.2.2) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hfail0 := ne_zero_of_ne_walkOk hfail
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, houtV, hfail0]

theorem sinkObjectMember_after_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter : outV.1.ep outV.2.1 ≥ outV.1.n) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, houtV, hvalok0, hafter, sinkWalkInvalidModel, swWalkInvalid,
    swReasonExpectedComma, swWithErr]

theorem sinkObjectMember_after_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat) (σ' : σ)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x7D)
    (hcall : ops.endObject outV.1.sink = (σ', .ok ())) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithSinkK outV.1 σ' (outV.2.1 + 1), swWalkOk) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, houtV, hvalok0, hafter_lt, hafter_b, hcall, swWalkOk, swWithSinkK]

theorem sinkObjectMember_after_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat) (σ' : σ) (e : SinkFail)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x7D)
    (hcall : ops.endObject outV.1.sink = (σ', .error e)) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithSinkError outV.1 σ' e, swWalkFailed) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, houtV, hvalok0, hafter_lt, hafter_b, hcall, sinkFailModel,
    swWalkFailed, swWithSinkError]

theorem sinkObjectMember_after_bad_comma {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x7D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) ≠ 0x2C) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, houtV, hvalok0, hafter_lt, hafter_cl, hafter_cm,
    sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedComma, swWithErr]

theorem sinkObjectMember_next_key_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x7D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C)
    (hbad : outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
      outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr outV.1 swWalkInvalid swReasonUnexpectedByte
        (outV.1.ep (outV.2.1 + 1)), swWalkInvalid) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  by_cases hge : outV.1.ep (outV.2.1 + 1) ≥ outV.1.n
  · simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
      hcolon_b, houtV, hvalok0, hafter_lt, hafter_cl, hafter_cm, hge,
      sinkWalkInvalidModel, swWalkInvalid, swReasonUnexpectedByte,
      swWithErr]
  · have hbyte : outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22 := by
      rcases hbad with h | h
      · exact absurd h hge
      · exact h
    simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
      hcolon_b, houtV, hvalok0, hafter_lt, hafter_cl, hafter_cm, hge, hbyte,
      sinkWalkInvalidModel, swWalkInvalid, swReasonUnexpectedByte,
      swWithErr]

theorem sinkObjectMember_next_key {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x7D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C)
    (hnext_lt : ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n)
    (hnext_q : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      sinkObjectMemberAux ops ext gap empty policy f outV.1 depth
        (outV.2.1 + 2) (outV.1.ep (outV.2.1 + 1)) := by
  have hwbok0 := eq_zero_of_eq_walkOk hwbok
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkObjectMemberAux, hclose, hwb, swWalkOk, hwbok0, hcolon_lt,
    hcolon_b, houtV, hvalok0, hafter_lt, hafter_cl, hafter_cm, hnext_lt,
    hnext_q]

/-! ## `arrayLoop` branch denotations -/

theorem sinkArrayLoopAux_first_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : c.ep c.k ≥ c.n) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      (swWithErr c swWalkInvalid swReasonUnexpectedByte (c.ep c.k),
        swWalkInvalid) := by
  simp [sinkArrayLoopAux, hp, sinkWalkInvalidModel, swWalkInvalid, swWithErr]

theorem sinkArrayLoopAux_first_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x5D)
    (hcall : ops.endArray c.sink = (σ', .ok ())) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      (swWithSinkK c σ' (c.k + 1), swWalkOk) := by
  simp [sinkArrayLoopAux, hp, hb, hcall, swWalkOk, swWithSinkK]

theorem sinkArrayLoopAux_first_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (e : SinkFail) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x5D)
    (hcall : ops.endArray c.sink = (σ', .error e)) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      (swWithSinkError c σ' e, swWalkFailed) := by
  simp [sinkArrayLoopAux, hp, hb, hcall, sinkFailModel, swWalkFailed,
    swWithSinkError]

theorem sinkArrayLoopAux_value {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : ¬ c.ep c.k ≥ c.n) (hb : c.b (c.ep c.k) ≠ 0x5D) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      sinkArrayStepAux ops ext gap empty policy f c depth c.k := by
  simp [sinkArrayLoopAux, hp, hb]

theorem sinkArrayStepAux_value_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hfail : outV.2.2 ≠ swWalkOk) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (outV.1, outV.2.2) := by
  have hfail0 := ne_zero_of_ne_walkOk hfail
  simp [sinkArrayStepAux, houtV, swWalkOk, hfail0]

theorem sinkArrayStepAux_after_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter : outV.1.ep outV.2.1 ≥ outV.1.n) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) := by
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkArrayStepAux, houtV, swWalkOk, hvalok0, hafter,
    sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedComma, swWithErr]

theorem sinkArrayStepAux_after_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat) (σ' : σ)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x5D)
    (hcall : ops.endArray outV.1.sink = (σ', .ok ())) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithSinkK outV.1 σ' (outV.2.1 + 1), swWalkOk) := by
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkArrayStepAux, houtV, swWalkOk, hvalok0, hafter_lt, hafter_b,
    hcall, swWalkOk, swWithSinkK]

theorem sinkArrayStepAux_after_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat) (σ' : σ) (e : SinkFail)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x5D)
    (hcall : ops.endArray outV.1.sink = (σ', .error e)) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithSinkError outV.1 σ' e, swWalkFailed) := by
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkArrayStepAux, houtV, swWalkOk, hvalok0, hafter_lt, hafter_b,
    hcall, sinkFailModel, swWalkFailed, swWithSinkError]

theorem sinkArrayStepAux_after_bad_comma {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x5D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) ≠ 0x2C) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) := by
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkArrayStepAux, houtV, swWalkOk, hvalok0, hafter_lt, hafter_cl,
    hafter_cm, sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedComma,
    swWithErr]

theorem sinkArrayStepAux_next {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x5D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      sinkArrayStepAux ops ext gap empty policy f outV.1 depth
        (outV.2.1 + 1) := by
  have hvalok0 := eq_zero_of_eq_walkOk hvalok
  simp [sinkArrayStepAux, houtV, swWalkOk, hvalok0, hafter_lt, hafter_cl,
    hafter_cm]

/-! ## `walk` branch denotations -/

theorem sinkWalkAux_eq {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ) :
    sinkWalkAux ops ext gap empty policy f a =
      let c0 := sinkWalkInitialCtx a
      let out := sinkParseValueAtAux ops ext gap empty policy f c0 0
      if out.2 ≠ swWalkOk then (out.1, out.2)
      else
        let nxt := out.1.ep out.1.k
        if nxt < a.n then sinkWalkInvalidModel out.1 swReasonTrailingData nxt
        else (swWithErr out.1 swWalkOk 0 0, swWalkOk) := by
  simp [sinkWalkAux, swWithErr, swWithK]

theorem sinkWalk_parse_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (c1 : SinkCtx σ) (r : Nat)
    (hparse : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = (c1, r))
    (hfail : r ≠ swWalkOk) :
    sinkWalkAux ops ext gap empty policy f a = (c1, r) := by
  have hfail0 := ne_zero_of_ne_walkOk hfail
  simp [sinkWalkAux_eq, hparse, swWalkOk, hfail0]

theorem sinkWalk_trailing {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (c1 : SinkCtx σ)
    (hparse : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = (c1, swWalkOk))
    (hnxt : c1.ep c1.k < a.n) :
    sinkWalkAux ops ext gap empty policy f a =
      (swWithErr c1 swWalkInvalid swReasonTrailingData (c1.ep c1.k),
        swWalkInvalid) := by
  simp [sinkWalkAux_eq, hparse, swWalkOk, hnxt, sinkWalkInvalidModel,
    swWalkInvalid, swReasonTrailingData, swWithErr]

theorem sinkWalk_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (c1 : SinkCtx σ)
    (hparse : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = (c1, swWalkOk))
    (hnxt : ¬ c1.ep c1.k < a.n) :
    sinkWalkAux ops ext gap empty policy f a =
      (swWithErr c1 swWalkOk 0 0, swWalkOk) := by
  simp [sinkWalkAux_eq, hparse, swWalkOk, hnxt, swWithErr]

theorem sinkWalkInitialCtx_fields {σ : Type} (a : SinkWalkArgs σ) :
    (sinkWalkInitialCtx a).sink = a.sink ∧
      (sinkWalkInitialCtx a).win = a.win ∧
      (sinkWalkInitialCtx a).n = a.n ∧
      (sinkWalkInitialCtx a).b = a.win ∧
      (sinkWalkInitialCtx a).ep = a.ep ∧
      (sinkWalkInitialCtx a).xp = a.xp ∧
      (sinkWalkInitialCtx a).nxp = a.nxp ∧
      (sinkWalkInitialCtx a).depth_lim = swDepthLim a.max_depth ∧
      (sinkWalkInitialCtx a).k = 0 ∧
      (sinkWalkInitialCtx a).xj = 0 ∧
      (sinkWalkInitialCtx a).any_hi = a.any_hi ∧
      (sinkWalkInitialCtx a).refuse_reason = a.refuse_reason ∧
      (sinkWalkInitialCtx a).refuse_offset = a.refuse_offset ∧
      (sinkWalkInitialCtx a).sink_error = a.sink_error ∧
      (sinkWalkInitialCtx a).err_result = swWalkOk ∧
      (sinkWalkInitialCtx a).err_reason = 0 ∧
      (sinkWalkInitialCtx a).err_offset = 0 := by
  simp [sinkWalkInitialCtx]

/-! ## Result codes of the closed helper models -/

private theorem swOut_not_ok : swWalkOk ≠ swWalkOutOfFuel := by
  decide
private theorem swOut_not_invalid : swWalkInvalid ≠ swWalkOutOfFuel := by
  decide
private theorem swOut_not_aborted : swWalkAborted ≠ swWalkOutOfFuel := by
  decide
private theorem swOut_not_failed : swWalkFailed ≠ swWalkOutOfFuel := by
  decide

theorem sinkWalkBodyFirst_result_ne_out {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyFirst ext empty c quote close).2 ≠ swWalkOutOfFuel := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simp [hempty, swWalkOk, swOut_not_ok]
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
          c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
            quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        by_cases hret : ret = 0
        · simp [hval, hret, sinkWalkInvalidModel, swWalkInvalid,
            swOut_not_invalid]
        · simp [hval, hret, swWalkOk, swOut_not_ok]
    · simp [hcond, swWalkOk, swOut_not_ok]

theorem sinkWalkBodyPolicy_result_ne_out {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyPolicy ext policy c quote close).2 ≠ swWalkOutOfFuel := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan (fun i => c.win (quote + 1 + i))
          (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        split
        · simp [swWalkAborted, swOut_not_aborted]
        · simp [swWalkOk, swOut_not_ok]
    · simp [hhi, swWalkOk, swOut_not_ok]
  · simp [hpol, swWalkOk, swOut_not_ok]

theorem sinkWalkBodySink_result_ne_out {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool) :
    (sinkWalkBodySink ops c quote close is_key).2 ≠ swWalkOutOfFuel := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    cases r with
    | ok u => simp [swWalkOk, swOut_not_ok]
    | error e => simp [sinkFailModel, swWalkFailed, swOut_not_failed]

theorem sinkWalkBodyModel_result_ne_out {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) :
    (sinkWalkBodyModel ops ext empty policy c quote close is_key).2 ≠
      swWalkOutOfFuel := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp [h1, swWalkInvalid, swOut_not_invalid]
  · simp only [if_neg h1]
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp [h2, swWalkAborted, swOut_not_aborted]
    · simp only [if_neg h2]
      exact sinkWalkBodySink_result_ne_out ops _ quote close is_key

theorem sinkStringValueAtModel_result_ne_out {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) :
    (sinkStringValueAtModel ops ext empty policy c p close n).2 ≠
      swWalkOutOfFuel := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · rw [if_pos hge]
    simp [sinkWalkInvalidModel, swWalkInvalid, swOut_not_invalid]
  · rw [if_neg hge]
    exact sinkWalkBodyModel_result_ne_out ops ext empty policy c p close false

theorem sinkScalarAtModel_result_ne_out {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat) :
    (sinkScalarAtModel ops gap c p ip k n).2 ≠ swWalkOutOfFuel := by
  unfold sinkScalarAtModel
  dsimp only
  repeat (split <;> try simp [sinkWalkInvalidModel, sinkFailModel,
    swWalkInvalid, swWalkOk, swWalkFailed, swWalkOutOfFuel])

private theorem swOut_not_limit : swWalkLimit ≠ swWalkOutOfFuel := by
  decide

private theorem le_rfl {n : Nat} : n ≤ n := Nat.le_refl n

private theorem lt_of_sentinel_lt {ep : Nat → Nat} {n L i : Nat}
    (hs : SinkSentinel ep n L) (hle : i ≤ L + 7) (h : ep i < n) : i < L := by
  by_cases hlt : i < L
  · exact hlt
  · have hge : L ≤ i := by omega
    have hslt : i - L < swFlatSentinels := by unfold swFlatSentinels; omega
    have hEq := hs.sentinel (i - L) hslt
    have hi : L + (i - L) = i := by omega
    rw [hi] at hEq
    omega

/-! ## Transition arithmetic for the piecewise fuel bounds -/

private theorem swFuelV_to_obj {L D k depth f : Nat}
    (hk : k < L) (hd : depth < D)
    (h : swFuelV L D k depth ≤ f + 1) :
    swFuelObj L D k (depth + 1) ≤ f := by
  unfold swFuelV swFuelObj at *
  simp only [if_pos hk] at *
  omega

private theorem swFuelV_to_arr {L D k depth f : Nat}
    (hk : k < L) (hd : depth < D)
    (h : swFuelV L D k depth ≤ f + 1) :
    swFuelArr L D k (depth + 1) ≤ f := by
  unfold swFuelV swFuelArr at *
  simp only [if_pos hk] at *
  omega

private theorem swFuelObj_to_mem {L D k depth f : Nat}
    (hk : k < L) (h : swFuelObj L D k depth ≤ f + 1) :
    swFuelMem L D (k + 1) depth ≤ f := by
  unfold swFuelObj swFuelMem at *
  simp only [if_pos hk] at *
  by_cases hk1 : k + 1 < L
  · simp only [if_pos hk1]; omega
  · simp only [if_neg hk1]; omega

private theorem swFuelMem_to_value {L D k depth f : Nat}
    (hk : k < L) (h : swFuelMem L D k depth ≤ f + 1) :
    swFuelV L D (k + 3) depth ≤ f := by
  unfold swFuelMem swFuelV at *
  simp only [if_pos hk] at *
  by_cases hk3 : k + 3 < L
  · simp only [if_pos hk3]; omega
  · simp only [if_neg hk3]; omega

private theorem swFuelMem_next {L D k kV depth f : Nat}
    (hk : k < L) (hkV : k + 1 ≤ kV + 2)
    (h : swFuelMem L D k depth ≤ f + 1) :
    swFuelMem L D (kV + 2) depth ≤ f := by
  unfold swFuelMem at *
  simp only [if_pos hk] at *
  by_cases hkn : kV + 2 < L
  · simp only [if_pos hkn]; omega
  · simp only [if_neg hkn]; omega

private theorem swFuelArr_to_step {L D k depth f : Nat}
    (hk : k < L) (h : swFuelArr L D k depth ≤ f + 1) :
    swFuelStep L D k depth ≤ f := by
  unfold swFuelArr swFuelStep at *
  simp only [if_pos hk] at *
  omega

private theorem swFuelStep_to_value {L D k depth f : Nat}
    (h : swFuelStep L D k depth ≤ f + 1) :
    swFuelV L D (k + 1) depth ≤ f := by
  unfold swFuelStep swFuelV at *
  by_cases hk : k < L
  · simp only [if_pos hk] at *
    by_cases hk1 : k + 1 < L
    · simp only [if_pos hk1]; omega
    · simp only [if_neg hk1]; omega
  · simp only [if_neg hk] at *
    have hk1 : ¬ k + 1 < L := by omega
    simp only [if_neg hk1]
    omega

private theorem swFuelStep_next {L D k k' depth f : Nat}
    (hk : k < L) (hkk : k + 2 ≤ k')
    (h : swFuelStep L D k depth ≤ f + 1) :
    swFuelStep L D k' depth ≤ f := by
  unfold swFuelStep at *
  simp only [if_pos hk] at *
  by_cases hkn : k' < L
  · simp only [if_pos hkn]; omega
  · simp only [if_neg hkn]; omega

/-! ## Frame preservation of the closed helper models -/

private theorem SinkFrame.trans {σ : Type} {a b c : SinkCtx σ}
    (h1 : SinkFrame a b) (h2 : SinkFrame b c) : SinkFrame a c := by
  rcases h1 with ⟨h1w, h1n, h1b, h1e, h1x, h1nx, h1d, h1a⟩
  rcases h2 with ⟨h2w, h2n, h2b, h2e, h2x, h2nx, h2d, h2a⟩
  exact ⟨h2w.trans h1w, h2n.trans h1n, h2b.trans h1b, h2e.trans h1e,
    h2x.trans h1x, h2nx.trans h1nx, h2d.trans h1d, h2a.trans h1a⟩

private theorem sinkWalkInvalidModel_frame {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    SinkFrame c (sinkWalkInvalidModel c reason offset).1 := by
  simp [SinkFrame, sinkWalkInvalidModel]

private theorem sinkWalkLimitModel_frame {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    SinkFrame c (sinkWalkLimitModel c reason offset).1 := by
  simp [SinkFrame, sinkWalkLimitModel]

private theorem sinkFailModel_frame {σ : Type} (c : SinkCtx σ) (e : SinkFail) :
    SinkFrame c (sinkFailModel c e).1 := by
  simp [SinkFrame, sinkFailModel]

private theorem sinkWalkBodyFirst_k_eq {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyFirst ext empty c quote close).1.k = c.k := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simp [hempty]
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
          c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
            quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        by_cases hret : ret = 0
        · simp [hval, hret, sinkWalkInvalidModel]
        · simp [hval, hret]
    · simp [hcond]

private theorem sinkWalkBodyPolicy_k_eq {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyPolicy ext policy c quote close).1.k = c.k := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan (fun i => c.win (quote + 1 + i))
          (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        split <;> simp
    · simp [hhi]
  · simp [hpol]

private theorem sinkWalkBodySink_k_eq {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool) :
    (sinkWalkBodySink ops c quote close is_key).1.k = c.k := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    cases r with
    | ok u => simp
    | error e => simp [sinkFailModel]

private theorem sinkWalkBodyModel_k_eq {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) :
    (sinkWalkBodyModel ops ext empty policy c quote close is_key).1.k = c.k := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    exact sinkWalkBodyFirst_k_eq ext empty c quote close
  · simp only [if_neg h1]
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp only [if_pos h2]
      rw [sinkWalkBodyPolicy_k_eq]
      exact sinkWalkBodyFirst_k_eq ext empty c quote close
    · simp only [if_neg h2]
      rw [sinkWalkBodySink_k_eq, sinkWalkBodyPolicy_k_eq]
      exact sinkWalkBodyFirst_k_eq ext empty c quote close

private theorem sinkStringValueAtModel_k_eq {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) :
    (sinkStringValueAtModel ops ext empty policy c p close n).1.k = c.k := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · rw [if_pos hge]
    simp [sinkWalkInvalidModel]
  · rw [if_neg hge]
    exact sinkWalkBodyModel_k_eq ops ext empty policy c p close false

private theorem sinkScalarAtModel_k_eq {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat) :
    (sinkScalarAtModel ops gap c p ip k n).1.k = c.k := by
  unfold sinkScalarAtModel
  dsimp only
  repeat (split <;> try simp [sinkWalkInvalidModel, sinkFailModel])

private theorem sinkWalkBodyFirst_frame {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat) :
    SinkFrame c (sinkWalkBodyFirst ext empty c quote close).1 := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simp [hempty, SinkFrame]
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
          c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
            quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        by_cases hret : ret = 0
        · simp [hval, hret, sinkWalkInvalidModel, SinkFrame]
        · simp [hval, hret, SinkFrame]
    · simp [hcond, SinkFrame]

private theorem sinkWalkBodyPolicy_frame {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat) :
    SinkFrame c (sinkWalkBodyPolicy ext policy c quote close).1 := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan (fun i => c.win (quote + 1 + i))
          (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        split <;> simp [SinkFrame]
    · simp [hhi, SinkFrame]
  · simp [hpol, SinkFrame]

private theorem sinkWalkBodySink_frame {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool) :
    SinkFrame c (sinkWalkBodySink ops c quote close is_key).1 := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    cases r with
    | ok u => simp [SinkFrame]
    | error e => simp [sinkFailModel, SinkFrame]

private theorem sinkWalkBodyModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) :
    SinkFrame c (sinkWalkBodyModel ops ext empty policy c quote close is_key).1 := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    exact sinkWalkBodyFirst_frame ext empty c quote close
  · simp only [if_neg h1]
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp only [if_pos h2]
      exact SinkFrame.trans
        (sinkWalkBodyFirst_frame ext empty c quote close)
        (sinkWalkBodyPolicy_frame ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close)
    · simp only [if_neg h2]
      exact SinkFrame.trans
        (SinkFrame.trans (sinkWalkBodyFirst_frame ext empty c quote close)
          (sinkWalkBodyPolicy_frame ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close))
        (sinkWalkBodySink_frame ops
          (sinkWalkBodyPolicy ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
          quote close is_key)

private theorem sinkStringValueAtModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) :
    SinkFrame c (sinkStringValueAtModel ops ext empty policy c p close n).1 := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · simp only [if_pos hge]
    exact sinkWalkInvalidModel_frame c swReasonUnexpectedEnd p
  · simp only [if_neg hge]
    exact sinkWalkBodyModel_frame ops ext empty policy c p close false

private theorem sinkScalarAtModel_frame {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat) :
    SinkFrame c (sinkScalarAtModel ops gap c p ip k n).1 := by
  unfold sinkScalarAtModel
  dsimp only
  repeat (split <;> try simp [SinkFrame, sinkWalkInvalidModel,
    sinkFailModel])

private theorem swWithErr_frame {σ : Type} (c : SinkCtx σ)
    (code reason offset : Nat) :
    SinkFrame c (swWithErr c code reason offset) := by
  simp [SinkFrame, swWithErr]

private theorem swWithK_frame {σ : Type} (c : SinkCtx σ) (k : Nat) :
    SinkFrame c (swWithK c k) := by
  simp [SinkFrame, swWithK]

private theorem swWithSinkK_frame {σ : Type} (c : SinkCtx σ) (s : σ)
    (k : Nat) : SinkFrame c (swWithSinkK c s k) := by
  simp [SinkFrame, swWithSinkK]

private theorem swWithSinkError_frame {σ : Type} (c : SinkCtx σ) (s : σ)
    (e : SinkFail) : SinkFrame c (swWithSinkError c s e) := by
  simp [SinkFrame, swWithSinkError]

private theorem SinkFrame.n_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkFrame c c') : c'.n = c.n := h.2.1

private theorem SinkFrame.ep_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkFrame c c') : c'.ep = c.ep := h.2.2.2.1

private theorem SinkFrame.b_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkFrame c c') : c'.b = c.b := h.2.2.1

private theorem SinkFrame.depth_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkFrame c c') : c'.depth_lim = c.depth_lim :=
  h.2.2.2.2.2.2.1

private theorem SinkFrame.xp_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkFrame c c') : c'.xp = c.xp := h.2.2.2.2.1

private theorem SinkFrame.nxp_eq {σ : Type} {c c' : SinkCtx σ}
    (h : SinkFrame c c') : c'.nxp = c.nxp := h.2.2.2.2.2.1

private theorem SinkFrame.sentinel {σ : Type} {c c' : SinkCtx σ} {L : Nat}
    (hf : SinkFrame c c') (hs : SinkSentinel c.ep c.n L) :
    SinkSentinel c'.ep c'.n L := by
  rcases hf with ⟨_, hn, _, hep, _, _, _, _⟩
  refine ⟨fun s hslt => ?_⟩
  rw [hep, hn]
  exact hs.sentinel s hslt

private theorem sinkValueAtTokenAux_ge_not_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (p depth k : Nat)
    (hp : p ≥ c.n) :
    (sinkValueAtTokenAux ops ext gap empty policy f c p depth k).2.2 ≠
      swWalkOk := by
  cases f with
  | zero =>
    simp [sinkValueAtTokenAux, swWalkOutOfFuel, swWalkOk]
  | succ f =>
    rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
    simp [swWalkInvalid, swWalkOk]

private theorem sinkAux_frame_mono {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkFrame c (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).1 ∧
          k ≤ (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).2.1) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkObjectLoopAux ops ext gap empty policy f c
            depth).1 ∧
          ((sinkObjectLoopAux ops ext gap empty policy f c depth).2 =
              swWalkOk →
            c.k ≤ (sinkObjectLoopAux ops ext gap empty policy f c
              depth).1.k)) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkFrame c (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1 ∧
          ((sinkObjectMemberAux ops ext gap empty policy f c depth k
                quote).2 = swWalkOk →
            k ≤ (sinkObjectMemberAux ops ext gap empty policy f c
              depth k quote).1.k)) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkArrayLoopAux ops ext gap empty policy f c
            depth).1 ∧
          ((sinkArrayLoopAux ops ext gap empty policy f c depth).2 =
              swWalkOk →
            c.k ≤ (sinkArrayLoopAux ops ext gap empty policy f c
              depth).1.k)) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat),
        SinkFrame c (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1 ∧
          ((sinkArrayStepAux ops ext gap empty policy f c depth k).2 =
              swWalkOk →
            k ≤ (sinkArrayStepAux ops ext gap empty policy f c
              depth k).1.k)) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k
      constructor
      · simp [sinkValueAtTokenAux, SinkFrame]
      · simp [sinkValueAtTokenAux]
    · intro c depth
      constructor
      · simp [sinkObjectLoopAux, SinkFrame]
      · intro h
        simp [sinkObjectLoopAux, swWalkOutOfFuel, swWalkOk] at h
    · intro c depth k quote
      constructor
      · simp [sinkObjectMemberAux, SinkFrame]
      · intro h
        simp [sinkObjectMemberAux, swWalkOutOfFuel, swWalkOk] at h
    · intro c depth
      constructor
      · simp [sinkArrayLoopAux, SinkFrame]
      · intro h
        simp [sinkArrayLoopAux, swWalkOutOfFuel, swWalkOk] at h
    · intro c depth k
      constructor
      · simp [sinkArrayStepAux, SinkFrame]
      · intro h
        simp [sinkArrayStepAux, swWalkOutOfFuel, swWalkOk] at h
  | succ f ih =>
    have ihVframe : ∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkFrame c (sinkValueAtTokenAux ops ext gap empty policy f
          c p depth k).1 := fun c p d k => (ih.1 c p d k).1
    have ihVk : ∀ (c : SinkCtx σ) (p depth k : Nat),
        k ≤ (sinkValueAtTokenAux ops ext gap empty policy f c p depth k).2.1 :=
      fun c p d k => (ih.1 c p d k).2
    have ihObj : ∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkObjectLoopAux ops ext gap empty policy f c depth).1 ∧
          ((sinkObjectLoopAux ops ext gap empty policy f c depth).2 = swWalkOk →
            c.k ≤ (sinkObjectLoopAux ops ext gap empty policy f c depth).1.k) :=
      fun c d => ih.2.1 c d
    have ihMem : ∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkFrame c (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1 ∧
          ((sinkObjectMemberAux ops ext gap empty policy f c depth k quote).2 =
              swWalkOk →
            k ≤ (sinkObjectMemberAux ops ext gap empty policy f c
              depth k quote).1.k) :=
      fun c d k q => ih.2.2.1 c d k q
    have ihArr : ∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkArrayLoopAux ops ext gap empty policy f c depth).1 ∧
          ((sinkArrayLoopAux ops ext gap empty policy f c depth).2 = swWalkOk →
            c.k ≤ (sinkArrayLoopAux ops ext gap empty policy f c depth).1.k) :=
      fun c d => ih.2.2.2.1 c d
    have ihStep : ∀ (c : SinkCtx σ) (depth k : Nat),
        SinkFrame c (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1 ∧
          ((sinkArrayStepAux ops ext gap empty policy f c depth k).2 =
              swWalkOk →
            k ≤ (sinkArrayStepAux ops ext gap empty policy f c
              depth k).1.k) :=
      fun c d k => ih.2.2.2.2 c d k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k
      by_cases hp : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
        exact ⟨by simp [SinkFrame], le_rfl⟩
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hp hb7b hd]
            exact ⟨by simp [SinkFrame], le_rfl⟩
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hd hcall]
                exact ⟨by simp [SinkFrame], le_rfl⟩
              | ok u =>
                have hOL := ihObj { c with sink := σ', k := k } (depth + 1)
                cases hres : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hFr : SinkFrame { c with sink := σ', k := k } c3 := by
                    have := hOL.1; simpa [hres] using this
                  have hStepFr : SinkFrame c { c with sink := σ', k := k } := by
                    simp [SinkFrame]
                  have hFrC : SinkFrame c c3 := SinkFrame.trans hStepFr hFr
                  have hMono : r = swWalkOk → k ≤ c3.k := by
                    intro hr
                    have hcond : (sinkObjectLoopAux ops ext gap empty policy f
                        { c with sink := σ', k := k } (depth + 1)).2 =
                        swWalkOk := by
                      rw [hres]; exact hr
                    have := hOL.2 hcond
                    simpa [hres] using this
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    exact ⟨hFrC, hMono hr⟩
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    exact ⟨hFrC, le_rfl⟩
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hp hb7b hb5b hd]
              exact ⟨by simp [SinkFrame], le_rfl⟩
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hb5b hd hcall]
                  exact ⟨by simp [SinkFrame], le_rfl⟩
                | ok u =>
                  have hAL := ihArr { c with sink := σ', k := k } (depth + 1)
                  cases hres : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hFr : SinkFrame { c with sink := σ', k := k } c3 := by
                      have := hAL.1; simpa [hres] using this
                    have hStepFr : SinkFrame c { c with sink := σ', k := k } := by
                      simp [SinkFrame]
                    have hFrC : SinkFrame c c3 := SinkFrame.trans hStepFr hFr
                    have hMono : r = swWalkOk → k ≤ c3.k := by
                      intro hr
                      have hcond : (sinkArrayLoopAux ops ext gap empty policy f
                          { c with sink := σ', k := k } (depth + 1)).2 =
                          swWalkOk := by
                        rw [hres]; exact hr
                      have := hAL.2 hcond
                      simpa [hres] using this
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      exact ⟨hFrC, hMono hr⟩
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      exact ⟨hFrC, le_rfl⟩
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              refine ⟨?_, by omega⟩
              exact sinkStringValueAtModel_frame ops ext empty policy c p (c.ep k) c.n
            · have hb22' : c.b p ≠ 0x22 := hb22
              rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hp hb7b hb5b hb22']
              dsimp only
              exact ⟨sinkScalarAtModel_frame ops gap c p (c.ep k) k c.n, le_rfl⟩
    · -- objectLoop
      intro c depth
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact ⟨by simp [SinkFrame], fun h => by
          simp [swWalkInvalid, swWalkOk] at h⟩
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkK], fun _ => by
                simp [swWithSinkK]; try omega⟩
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkError], fun h => by
                simp [swWalkFailed, swWalkOk] at h⟩
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            have hM := ihMem c depth (c.k + 1) (c.ep c.k)
            exact ⟨hM.1, fun hok => by
              have := hM.2 hok
              omega⟩
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            exact ⟨by simp [SinkFrame], fun h => by
              simp [swWalkInvalid, swWalkOk] at h⟩
    · -- objectMember
      intro c depth k quote
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        exact ⟨by simp [SinkFrame], fun h => by
          simp [swWalkInvalid, swWalkOk] at h⟩
      · generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbFr : SinkFrame c wb.1 := by
          have := sinkWalkBodyModel_frame ops ext empty policy c quote (c.ep k) true
          simpa [hwb] using this
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            exact ⟨SinkFrame.trans hwbFr (swWithErr_frame wb.1 _ _ _),
              fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              exact ⟨SinkFrame.trans hwbFr (swWithErr_frame wb.1 _ _ _),
                fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hVF : SinkFrame wb.1 outV.1 := by
                have := ihVframe wb.1 (wb.1.ep (k + 2)) depth (k + 3)
                simpa [houtV] using this
              have hVk : k + 3 ≤ outV.2.1 := by
                have := ihVk wb.1 (wb.1.ep (k + 2)) depth (k + 3)
                simpa [houtV] using this
              have hCFr : SinkFrame c outV.1 := SinkFrame.trans hwbFr hVF
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  exact ⟨SinkFrame.trans hCFr (swWithErr_frame outV.1 _ _ _),
                    fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact ⟨SinkFrame.trans hCFr (swWithSinkK_frame outV.1 _ _),
                          fun _ => by simp [swWithSinkK]; omega⟩
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact ⟨SinkFrame.trans hCFr (swWithSinkError_frame outV.1 _ _),
                          fun h => by simp [swWalkFailed, swWalkOk] at h⟩
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        exact ⟨SinkFrame.trans hCFr (swWithErr_frame outV.1 _ _ _),
                          fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        have hM := ihMem outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1))
                        refine ⟨SinkFrame.trans hCFr hM.1, fun hok => ?_⟩
                        have hm := hM.2 hok
                        omega
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      exact ⟨SinkFrame.trans hCFr (swWithErr_frame outV.1 _ _ _),
                        fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact ⟨hCFr, fun h => absurd h hvalok⟩
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact ⟨hwbFr, fun h => absurd h hwbok⟩
    · -- arrayLoop
      intro c depth
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact ⟨swWithErr_frame c _ _ _, fun h => by
          simp [swWalkInvalid, swWalkOk] at h⟩
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkK], fun _ => by
                simp [swWithSinkK]; try omega⟩
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkError], fun h => by
                simp [swWalkFailed, swWalkOk] at h⟩
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ihStep c depth c.k
    · -- arrayStep
      intro c depth k
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hVF : SinkFrame c outV.1 := by
        have := ihVframe c (c.ep k) depth (k + 1)
        simpa [houtV] using this
      have hVk : k + 1 ≤ outV.2.1 := by
        have := ihVk c (c.ep k) depth (k + 1)
        simpa [houtV] using this
      by_cases hvalok : outV.2.2 = swWalkOk
      · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          exact ⟨SinkFrame.trans hVF (swWithErr_frame outV.1 _ _ _),
            fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                exact ⟨SinkFrame.trans hVF (swWithSinkK_frame outV.1 _ _),
                  fun _ => by simp [swWithSinkK]; omega⟩
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                exact ⟨SinkFrame.trans hVF (swWithSinkError_frame outV.1 _ _),
                  fun h => by simp [swWalkFailed, swWalkOk] at h⟩
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              have hS := ihStep outV.1 depth (outV.2.1 + 1)
              refine ⟨SinkFrame.trans hVF hS.1, fun hok => ?_⟩
              have hm := hS.2 hok
              omega
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact ⟨SinkFrame.trans hVF (swWithErr_frame outV.1 _ _ _),
                fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact ⟨hVF, fun h => absurd h hvalok⟩

/-! ## Cursor width over the sentinel domain -/

/-- Source-domain cursor bound: a local or context cursor stays within one
slot past the finite staged sentinel band every modelled operation may read. -/
def CursorBound (L k : Nat) : Prop := k ≤ L + 1

private theorem sinkValueAtTokenAux_ge_ctx_k {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (p depth k : Nat)
    (hp : p ≥ c.n) :
    (sinkValueAtTokenAux ops ext gap empty policy f c p depth k).1.k =
      c.k := by
  cases f with
  | zero => simp [sinkValueAtTokenAux]
  | succ f =>
    rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]

private theorem sinkAux_cursor_bound {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    ∀ f : Nat, ∀ L : Nat, L + 20 < 2 ^ 64 →
      (∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkSentinel c.ep c.n L →
        CursorBound L c.k → CursorBound L k →
        let out :=
          sinkValueAtTokenAux ops ext gap empty policy f c p depth k
        CursorBound L out.1.k ∧ out.2.1 ≤ L + 2) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkSentinel c.ep c.n L → CursorBound L c.k →
        CursorBound L
          (sinkObjectLoopAux ops ext gap empty policy f c depth).1.k) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkSentinel c.ep c.n L →
        CursorBound L c.k → CursorBound L k →
        CursorBound L
          (sinkObjectMemberAux ops ext gap empty policy f c depth k
            quote).1.k) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkSentinel c.ep c.n L → CursorBound L c.k →
        CursorBound L
          (sinkArrayLoopAux ops ext gap empty policy f c depth).1.k) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat),
        SinkSentinel c.ep c.n L →
        CursorBound L c.k → CursorBound L k →
        CursorBound L
          (sinkArrayStepAux ops ext gap empty policy f c depth k).1.k) := by
  intro f
  induction f with
  | zero =>
    intro L hL
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k hs hck hk
      refine ⟨?_, ?_⟩
      · simp [sinkValueAtTokenAux]; exact hck
      · simp [sinkValueAtTokenAux]
        unfold CursorBound at hk
        omega
    · intro c depth hs hck
      simpa [sinkObjectLoopAux, CursorBound] using hck
    · intro c depth k quote hs hck hk
      simpa [sinkObjectMemberAux, CursorBound] using hck
    · intro c depth hs hck
      simpa [sinkArrayLoopAux, CursorBound] using hck
    · intro c depth k hs hck hk
      simpa [sinkArrayStepAux, CursorBound] using hck
  | succ f ih =>
    intro L hL
    have ihL := ih L hL
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k hsent hck hk
      by_cases hp : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
        refine ⟨?_, ?_⟩
        · simp [sinkWalkInvalidModel]; exact hck
        · simp; unfold CursorBound at hk; omega
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hp hb7b hd]
            refine ⟨?_, ?_⟩
            · simp [sinkWalkLimitModel]; exact hck
            · simp; unfold CursorBound at hk; omega
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hd hcall]
                refine ⟨?_, ?_⟩
                · simp [sinkFailModel]; exact hck
                · simp; unfold CursorBound at hk; omega
              | ok u =>
                have hloopNew := ihL.2.1 { c with sink := σ', k := k } (depth + 1)
                  hsent hk
                cases hres : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hk3 : CursorBound L c3.k := by
                    simpa [hres] using hloopNew
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    refine ⟨?_, ?_⟩
                    · exact hk3
                    · simp; unfold CursorBound at hk3; omega
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    refine ⟨?_, ?_⟩
                    · exact hk3
                    · simp; unfold CursorBound at hk; omega
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hp hb7b hb5b hd]
              refine ⟨?_, ?_⟩
              · simp [sinkWalkLimitModel]; exact hck
              · simp; unfold CursorBound at hk; omega
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hb5b hd hcall]
                  refine ⟨?_, ?_⟩
                  · simp [sinkFailModel]; exact hck
                  · simp; unfold CursorBound at hk; omega
                | ok u =>
                  have hloopNew := ihL.2.2.2.1 { c with sink := σ', k := k }
                    (depth + 1) hsent hk
                  cases hres : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hk3 : CursorBound L c3.k := by
                      simpa [hres] using hloopNew
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      refine ⟨?_, ?_⟩
                      · exact hk3
                      · simp; unfold CursorBound at hk3; omega
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      refine ⟨?_, ?_⟩
                      · exact hk3
                      · simp; unfold CursorBound at hk; omega
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              refine ⟨?_, ?_⟩
              · rw [sinkStringValueAtModel_k_eq]
                exact hck
              · unfold CursorBound at hk; omega
            · have hb22' : c.b p ≠ 0x22 := hb22
              rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hp hb7b hb5b hb22']
              dsimp only
              refine ⟨?_, ?_⟩
              · rw [sinkScalarAtModel_k_eq]
                exact hck
              · unfold CursorBound at hk; omega
    · -- objectLoop
      intro c depth hsent hck
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simp [sinkWalkInvalidModel]; exact hck
      · have hkL : c.k < L :=
          lt_of_sentinel_lt hsent (by unfold CursorBound at hck; omega) (by omega)
        by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              simp [swWithSinkK]
              unfold CursorBound at hck
              unfold CursorBound
              omega
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              simp [swWithSinkError]; exact hck
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            have hbound : CursorBound L (c.k + 1) := by
              unfold CursorBound
              omega
            exact ihL.2.2.1 c depth (c.k + 1) (c.ep c.k) hsent hck hbound
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            simp [sinkWalkInvalidModel]; exact hck
    · -- objectMember
      intro c depth k quote hsent hck hk
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        simp [sinkWalkInvalidModel]; exact hck
      · have hkL : k < L :=
          lt_of_sentinel_lt hsent (by unfold CursorBound at hk; omega) (by omega)
        generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbk : wb.1.k = c.k := by
          rw [← hwb]
          exact sinkWalkBodyModel_k_eq ops ext empty policy c quote (c.ep k) true
        have hwbck : CursorBound L wb.1.k := by rw [hwbk]; exact hck
        have hwbFr : SinkFrame c wb.1 := by
          have := sinkWalkBodyModel_frame ops ext empty policy c quote (c.ep k) true
          simpa [hwb] using this
        have hsentWb : SinkSentinel wb.1.ep wb.1.n L :=
          SinkFrame.sentinel hwbFr hsent
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            simp [swWithErr]; exact hwbck
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              simp [swWithErr]; exact hwbck
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hcolon_lt : wb.1.ep (k + 1) < wb.1.n := by omega
              have hk1L : k + 1 < L :=
                lt_of_sentinel_lt hsentWb
                  (by unfold CursorBound at hk; omega) hcolon_lt
              have hboundV : CursorBound L (k + 3) := by
                unfold CursorBound
                omega
              have hv := ihL.1 wb.1 (wb.1.ep (k + 2)) depth (k + 3) hsentWb
                hwbck hboundV
              have houtk : CursorBound L outV.1.k := by simpa [houtV] using hv.1
              have houtkV : outV.2.1 ≤ L + 2 := by simpa [houtV] using hv.2
              have hVFr : SinkFrame wb.1 outV.1 := by
                have := ((sinkAux_frame_mono ops ext gap empty policy f).1
                  wb.1 (wb.1.ep (k + 2)) depth (k + 3)).1
                simpa [houtV] using this
              have houtSent : SinkSentinel outV.1.ep outV.1.n L :=
                SinkFrame.sentinel hVFr hsentWb
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  simp [swWithErr]; exact houtk
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        have hkvL : outV.2.1 < L :=
                          lt_of_sentinel_lt houtSent (by omega) (by omega)
                        simp [swWithSinkK]
                        unfold CursorBound
                        omega
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        simp [swWithSinkError]; exact houtk
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        simp [swWithErr]; exact houtk
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        have hkvL : outV.2.1 + 1 < L :=
                          lt_of_sentinel_lt houtSent (by omega) (by omega)
                        have hnextb : CursorBound L (outV.2.1 + 2) := by
                          unfold CursorBound
                          omega
                        exact ihL.2.2.1 outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1)) houtSent houtk hnextb
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      simp [swWithErr]; exact houtk
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact houtk
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact hwbck
    · -- arrayLoop
      intro c depth hsent hck
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simp [swWithErr]; exact hck
      · have hkL : c.k < L :=
          lt_of_sentinel_lt hsent (by unfold CursorBound at hck; omega) (by omega)
        by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              simp [swWithSinkK]
              unfold CursorBound at hck
              unfold CursorBound
              omega
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              simp [swWithSinkError]; exact hck
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ihL.2.2.2.2 c depth c.k hsent hck hck
    · -- arrayStep
      intro c depth k hsent hck hk
      by_cases hkL : k < L
      · have hk1b : CursorBound L (k + 1) := by
          unfold CursorBound at hkL
          unfold CursorBound
          omega
        generalize houtV :
            sinkValueAtTokenAux ops ext gap empty policy f c
              (c.ep k) depth (k + 1) = outV
        have hv := ihL.1 c (c.ep k) depth (k + 1) hsent hck hk1b
        have houtk : CursorBound L outV.1.k := by simpa [houtV] using hv.1
        have houtkV : outV.2.1 ≤ L + 2 := by simpa [houtV] using hv.2
        have hVFr : SinkFrame c outV.1 := by
          have := ((sinkAux_frame_mono ops ext gap empty policy f).1
            c (c.ep k) depth (k + 1)).1
          simpa [houtV] using this
        have houtSent : SinkSentinel outV.1.ep outV.1.n L :=
          SinkFrame.sentinel hVFr hsent
        by_cases hvalok : outV.2.2 = swWalkOk
        · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
          · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
            simp [swWithErr]; exact houtk
          · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
            · cases hcall : ops.endArray outV.1.sink with
              | mk σ' br =>
                cases br with
                | ok u =>
                  rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                  have hkvL : outV.2.1 < L :=
                    lt_of_sentinel_lt houtSent (by omega) (by omega)
                  simp [swWithSinkK]
                  unfold CursorBound
                  omega
                | error e =>
                  rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                  simp [swWithSinkError]; exact houtk
            · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
              · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
                have hkvL : outV.2.1 < L :=
                  lt_of_sentinel_lt houtSent (by omega) (by omega)
                have hnextb : CursorBound L (outV.2.1 + 1) := by
                  unfold CursorBound
                  omega
                exact ihL.2.2.2.2 outV.1 depth (outV.2.1 + 1)
                  houtSent houtk hnextb
              · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
                simp [swWithErr]; exact houtk
        · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
          exact houtk
      · have hpc : c.ep k ≥ c.n := by
          unfold CursorBound at hk
          have hslt : k - L < swFlatSentinels := by
            unfold swFlatSentinels; omega
          have he := hsent.sentinel (k - L) hslt
          have hkEq : L + (k - L) = k := by omega
          rw [hkEq] at he
          rw [he]
          omega
        generalize houtV :
            sinkValueAtTokenAux ops ext gap empty policy f c (c.ep k) depth
              (k + 1) = outV
        have hctxk := sinkValueAtTokenAux_ge_ctx_k ops ext gap empty policy f c
          (c.ep k) depth (k + 1) hpc
        have hnotok := sinkValueAtTokenAux_ge_not_ok ops ext gap empty policy f c
          (c.ep k) depth (k + 1) hpc
        have houtfail : outV.2.2 ≠ swWalkOk := by
          intro h; apply hnotok; rw [houtV]; exact h
        have houtk : CursorBound L outV.1.k := by
          have hctx' : outV.1.k = c.k := by
            rw [← houtV]; exact hctxk
          rw [hctx']; exact hck
        rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV houtfail]
        exact houtk

private theorem sinkParseValueAtAux_cursor_bound {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (hL : L + 20 < 2 ^ 64)
    (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L)
    (hk : CursorBound L (c.k + 1)) :
    (sinkParseValueAtAux ops ext gap empty policy f c depth).1.k ≤ L + 2 := by
  rw [sinkParseValueAtAux_eq]
  dsimp only
  have h0 : CursorBound L { c with k := c.k + 1 }.k := by
    simpa using hk
  have hsent0 : SinkSentinel { c with k := c.k + 1 }.ep
      { c with k := c.k + 1 }.n L := by
    simpa using hsent
  have hv := (sinkAux_cursor_bound ops ext gap empty policy f L hL).1
    { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1) hsent0 h0 hk
  rw [swWithK]
  exact hv.2

private theorem sinkWalkAux_cursor_bound {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (hL : L + 20 < 2 ^ 64)
    (f : Nat) (a : SinkWalkArgs σ)
    (hsent : SinkSentinel a.ep a.n L) :
    (sinkWalkAux ops ext gap empty policy f a).1.k ≤ L + 2 := by
  have hparse := sinkParseValueAtAux_cursor_bound ops ext gap empty policy L hL
    f (sinkWalkInitialCtx a) 0     (by simpa [sinkWalkInitialCtx] using hsent)
    (by simp [sinkWalkInitialCtx, CursorBound])
  unfold sinkWalkAux
  dsimp only
  generalize hout : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = out
  rcases out with ⟨c1, r⟩
  have hk1 : c1.k ≤ L + 2 := by simpa [hout] using hparse
  by_cases hr : r ≠ swWalkOk
  · rw [if_pos hr]
    exact hk1
  · have hrok : r = swWalkOk := by
      by_cases h : r = swWalkOk
      · exact h
      · exact absurd h hr
    have hnot : ¬ r ≠ swWalkOk := by intro h; exact h hrok
    rw [if_neg hnot]
    by_cases hlt : c1.ep c1.k < a.n
    · rw [if_pos hlt]
      simpa [sinkWalkInvalidModel] using hk1
    · rw [if_neg hlt]
      simpa using hk1

private theorem sinkAux_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k L : Nat),
        SinkSentinel c.ep c.n L → L + 20 < 2 ^ 64 →
        CursorBound L c.k → CursorBound L k →
        swFuelV L c.depth_lim k depth ≤ f →
        (sinkValueAtTokenAux ops ext gap empty policy f c p depth k).2.2 ≠
          swWalkOutOfFuel) ∧
      (∀ (c : SinkCtx σ) (depth L : Nat),
        SinkSentinel c.ep c.n L → L + 20 < 2 ^ 64 →
        CursorBound L c.k →
        swFuelObj L c.depth_lim c.k depth ≤ f →
        (sinkObjectLoopAux ops ext gap empty policy f c depth).2 ≠
          swWalkOutOfFuel) ∧
      (∀ (c : SinkCtx σ) (depth k quote L : Nat),
        SinkSentinel c.ep c.n L → L + 20 < 2 ^ 64 →
        CursorBound L c.k → CursorBound L k →
        swFuelMem L c.depth_lim k depth ≤ f →
        (sinkObjectMemberAux ops ext gap empty policy f c depth k quote).2 ≠
          swWalkOutOfFuel) ∧
      (∀ (c : SinkCtx σ) (depth L : Nat),
        SinkSentinel c.ep c.n L → L + 20 < 2 ^ 64 →
        CursorBound L c.k →
        swFuelArr L c.depth_lim c.k depth ≤ f →
        (sinkArrayLoopAux ops ext gap empty policy f c depth).2 ≠
          swWalkOutOfFuel) ∧
      (∀ (c : SinkCtx σ) (depth k L : Nat),
        SinkSentinel c.ep c.n L → L + 20 < 2 ^ 64 →
        CursorBound L c.k → k ≤ L →
        swFuelStep L c.depth_lim k depth ≤ f →
        (sinkArrayStepAux ops ext gap empty policy f c depth k).2 ≠
          swWalkOutOfFuel) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k L hs hL hck hk hf
      exfalso
      unfold swFuelV at hf
      by_cases hk : k < L <;> simp [hk] at hf <;> omega
    · intro c depth L hs hL hck hf
      exfalso
      unfold swFuelObj at hf
      by_cases hk : c.k < L <;> simp [hk] at hf <;> omega
    · intro c depth k quote L hs hL hck hk hf
      exfalso
      unfold swFuelMem at hf
      by_cases hk : k < L <;> simp [hk] at hf <;> omega
    · intro c depth L hs hL hck hf
      exfalso
      unfold swFuelArr at hf
      by_cases hk : c.k < L <;> simp [hk] at hf <;> omega
    · intro c depth k L hs hL hck hkL hf
      exfalso
      unfold swFuelStep at hf
      by_cases hk : k < L <;> simp [hk] at hf <;> omega
  | succ f ih =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k L hsent hL hck hk hfuel
      by_cases hp : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
        exact swOut_not_invalid
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hp hb7b hd]
            exact swOut_not_limit
          · have hdlt : depth < c.depth_lim := by omega
            cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hd hcall]
                exact swOut_not_failed
              | ok u =>
                have hbound : swFuelObj L c.depth_lim k (depth + 1) ≤ f := by
                  by_cases hk : k < L
                  · exact swFuelV_to_obj hk hdlt hfuel
                  · unfold swFuelV at hfuel
                    simp only [if_neg hk] at hfuel
                    unfold swFuelObj
                    simp only [if_neg hk]
                    omega
                have hne := ih.2.1 { c with sink := σ', k := k }
                  (depth + 1) L hsent hL hk hbound
                cases hloop : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hr_ne : r ≠ swWalkOutOfFuel := by
                    simpa [hloop] using hne
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hloop hr]
                    exact swOut_not_ok
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hloop hr]
                    exact hr_ne
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hp hb7b hb5b hd]
              exact swOut_not_limit
            · have hdlt : depth < c.depth_lim := by omega
              cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hb5b hd hcall]
                  exact swOut_not_failed
                | ok u =>
                  have hbound : swFuelArr L c.depth_lim k (depth + 1) ≤ f := by
                    by_cases hk : k < L
                    · exact swFuelV_to_arr hk hdlt hfuel
                    · unfold swFuelV at hfuel
                      simp only [if_neg hk] at hfuel
                      unfold swFuelArr
                      simp only [if_neg hk]
                      omega
                  have hne := ih.2.2.2.1 { c with sink := σ', k := k }
                    (depth + 1) L hsent hL hk hbound
                  cases hloop : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hr_ne : r ≠ swWalkOutOfFuel := by
                      simpa [hloop] using hne
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hloop hr]
                      exact swOut_not_ok
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hloop hr]
                      exact hr_ne
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              exact sinkStringValueAtModel_result_ne_out ops ext empty policy c p (c.ep k) c.n
            · have hb22' : c.b p ≠ 0x22 := hb22
              rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hp hb7b hb5b hb22']
              dsimp only
              exact sinkScalarAtModel_result_ne_out ops gap c p (c.ep k) k c.n
    · -- objectLoop
      intro c depth L hsent hL hck hfuel
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact swOut_not_invalid
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact swOut_not_ok
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact swOut_not_failed
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            have hkL : c.k < L :=
              lt_of_sentinel_lt hsent
                (by unfold CursorBound at hck; omega) (by omega)
            have hbound : swFuelMem L c.depth_lim (c.k + 1) depth ≤ f :=
              swFuelObj_to_mem hkL hfuel
            have hkc : CursorBound L (c.k + 1) := by
              unfold CursorBound; omega
            exact ih.2.2.1 c depth (c.k + 1) (c.ep c.k) L hsent hL hck hkc hbound
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            exact swOut_not_invalid
    · -- objectMember
      intro c depth k quote L hsent hL hck hk hfuel
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        exact swOut_not_invalid
      · have hclose_lt : c.ep k < c.n := by omega
        have hkL : k < L :=
          lt_of_sentinel_lt hsent (by unfold CursorBound at hk; omega) hclose_lt
        generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbFr : SinkFrame c wb.1 := by
          have := sinkWalkBodyModel_frame ops ext empty policy c quote (c.ep k) true
          simpa [hwb] using this
        have hsentWb : SinkSentinel wb.1.ep wb.1.n L :=
          SinkFrame.sentinel hwbFr hsent
        have hwbD : wb.1.depth_lim = c.depth_lim := SinkFrame.depth_eq hwbFr
        have hwbk : wb.1.k = c.k := by
          rw [← hwb]
          exact sinkWalkBodyModel_k_eq ops ext empty policy c quote (c.ep k) true
        have hwbck : CursorBound L wb.1.k := by rw [hwbk]; exact hck
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            exact swOut_not_invalid
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              exact swOut_not_invalid
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hcolon_lt : wb.1.ep (k + 1) < wb.1.n := by omega
              have hk1L : k + 1 < L :=
                lt_of_sentinel_lt hsentWb
                  (by unfold CursorBound at hk; omega) hcolon_lt
              have hboundVc : CursorBound L (k + 3) := by
                unfold CursorBound; omega
              have hboundV : swFuelV L wb.1.depth_lim (k + 3) depth ≤ f := by
                rw [hwbD]
                exact swFuelMem_to_value hkL hfuel
              have hneV := ih.1 wb.1 (wb.1.ep (k + 2)) depth (k + 3) L
                hsentWb hL hwbck hboundVc hboundV
              have hcurV := (sinkAux_cursor_bound ops ext gap empty policy f L hL).1
                wb.1 (wb.1.ep (k + 2)) depth (k + 3) hsentWb hwbck hboundVc
              have houtk : CursorBound L outV.1.k := by simpa [houtV] using hcurV.1
              have houtkV : outV.2.1 ≤ L + 2 := by simpa [houtV] using hcurV.2
              have hVne : outV.2.2 ≠ swWalkOutOfFuel := by
                simpa [houtV] using hneV
              have hFM := sinkAux_frame_mono ops ext gap empty policy f
              have hVFr : SinkFrame wb.1 outV.1 := by
                have := (hFM.1 wb.1 (wb.1.ep (k + 2)) depth (k + 3)).1
                simpa [houtV] using this
              have hVk : k + 3 ≤ outV.2.1 := by
                have := (hFM.1 wb.1 (wb.1.ep (k + 2)) depth (k + 3)).2
                simpa [houtV] using this
              have houtSent : SinkSentinel outV.1.ep outV.1.n L :=
                SinkFrame.sentinel hVFr hsentWb
              have houtD : outV.1.depth_lim = c.depth_lim :=
                (SinkFrame.depth_eq hVFr).trans hwbD
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  exact swOut_not_invalid
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact swOut_not_ok
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact swOut_not_failed
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        exact swOut_not_invalid
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        have hnext_lt' :
                            outV.1.ep (outV.2.1 + 1) < outV.1.n := by omega
                        have hkvL : outV.2.1 + 1 < L :=
                          lt_of_sentinel_lt houtSent (by omega) hnext_lt'
                        have hnextb : CursorBound L (outV.2.1 + 2) := by
                          unfold CursorBound; omega
                        have hboundM :
                            swFuelMem L outV.1.depth_lim (outV.2.1 + 2) depth ≤ f := by
                          rw [houtD]
                          exact swFuelMem_next hkL (by omega) hfuel
                        exact ih.2.2.1 outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1)) L houtSent hL houtk hnextb hboundM
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      exact swOut_not_invalid
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact hVne
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          have := sinkWalkBodyModel_result_ne_out ops ext empty policy c quote (c.ep k) true
          simpa [hwb] using this
    · -- arrayLoop
      intro c depth L hsent hL hck hfuel
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact swOut_not_invalid
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact swOut_not_ok
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact swOut_not_failed
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          have hkL : c.k < L :=
            lt_of_sentinel_lt hsent
              (by unfold CursorBound at hck; omega) (by omega)
          have hbound : swFuelStep L c.depth_lim c.k depth ≤ f :=
            swFuelArr_to_step hkL hfuel
          have hkstep : c.k ≤ L := by omega
          exact ih.2.2.2.2 c depth c.k L hsent hL hck hkstep hbound
    · -- arrayStep
      intro c depth k L hsent hL hck hkStep hfuel
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hboundV : swFuelV L c.depth_lim (k + 1) depth ≤ f :=
        swFuelStep_to_value hfuel
      have hk1 : CursorBound L (k + 1) := by
        unfold CursorBound
        omega
      have hneV := ih.1 c (c.ep k) depth (k + 1) L hsent hL hck hk1 hboundV
      have hcurV := (sinkAux_cursor_bound ops ext gap empty policy f L hL).1
        c (c.ep k) depth (k + 1) hsent hck hk1
      have houtk : CursorBound L outV.1.k := by simpa [houtV] using hcurV.1
      have houtkV : outV.2.1 ≤ L + 2 := by simpa [houtV] using hcurV.2
      have hVne : outV.2.2 ≠ swWalkOutOfFuel := by
        simpa [houtV] using hneV
      have hFM := sinkAux_frame_mono ops ext gap empty policy f
      have hVFr : SinkFrame c outV.1 := by
        have := (hFM.1 c (c.ep k) depth (k + 1)).1
        simpa [houtV] using this
      have hVk : k + 1 ≤ outV.2.1 := by
        have := (hFM.1 c (c.ep k) depth (k + 1)).2
        simpa [houtV] using this
      have houtSent : SinkSentinel outV.1.ep outV.1.n L :=
        SinkFrame.sentinel hVFr hsent
      have houtD : outV.1.depth_lim = c.depth_lim := SinkFrame.depth_eq hVFr
      by_cases hvalok : outV.2.2 = swWalkOk
      · have hkL : k < L := by
          by_cases hk : k < L
          · exact hk
          · exfalso
            have hp : c.ep k ≥ c.n := by
              have hkEq : k = L := by omega
              have he := hsent.sentinel 0 (by unfold swFlatSentinels; omega)
              have he' : c.ep k = c.n := by
                rw [hkEq]
                simpa using he
              rw [he']
              omega
            have hnot := sinkValueAtTokenAux_ge_not_ok ops ext gap empty policy f c (c.ep k) depth (k + 1) hp
            have hEq : (sinkValueAtTokenAux ops ext gap empty policy f c
                (c.ep k) depth (k + 1)).2.2 = swWalkOk := by
              rw [houtV]; exact hvalok
            exact hnot hEq
        by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          exact swOut_not_invalid
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                exact swOut_not_ok
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                exact swOut_not_failed
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              have hafter_lt : outV.1.ep outV.2.1 < outV.1.n := by omega
              have hkvL : outV.2.1 < L :=
                lt_of_sentinel_lt houtSent (by omega) hafter_lt
              have hkStep2 : outV.2.1 + 1 ≤ L := by omega
              have hboundS :
                  swFuelStep L outV.1.depth_lim (outV.2.1 + 1) depth ≤ f := by
                rw [houtD]
                exact swFuelStep_next hkL (by omega) hfuel
              exact ih.2.2.2.2 outV.1 depth (outV.2.1 + 1) L houtSent hL
                houtk hkStep2 hboundS
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact swOut_not_invalid
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact hVne

theorem sinkValueAtTokenModel_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hsent : SinkSentinel c.ep c.n L)
    (hL : L + 20 < 2 ^ 64) (hck : CursorBound L c.k) (hk : CursorBound L k) :
    (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).2.2 ≠
      swWalkOutOfFuel :=
  (sinkAux_no_exhaust ops ext gap empty policy
    (swFuelV L c.depth_lim k depth)).1 c p depth k L hsent hL hck hk
    (Nat.le_refl _)

theorem sinkObjectLoopModel_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) :
    (sinkObjectLoopModel ops ext gap empty policy L c depth).2 ≠
      swWalkOutOfFuel :=
  (sinkAux_no_exhaust ops ext gap empty policy
    (swFuelObj L c.depth_lim c.k depth)).2.1 c depth L hsent hL hck
    (Nat.le_refl _)

theorem sinkArrayLoopModel_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) :
    (sinkArrayLoopModel ops ext gap empty policy L c depth).2 ≠
      swWalkOutOfFuel :=
  (sinkAux_no_exhaust ops ext gap empty policy
    (swFuelArr L c.depth_lim c.k depth)).2.2.2.1 c depth L hsent hL hck
    (Nat.le_refl _)

theorem sinkParseValueAtModel_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hk1 : CursorBound L (c.k + 1)) :
    (sinkParseValueAtModel ops ext gap empty policy L c depth).2 ≠
      swWalkOutOfFuel := by
  have hc0 : CursorBound L { c with k := c.k + 1 }.k := by simpa using hk1
  have hv := (sinkAux_no_exhaust ops ext gap empty policy
      (swFuelV L c.depth_lim (c.k + 1) depth)).1
      { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1) L
      (by simpa using hsent) hL hc0 hk1 (Nat.le_refl _)
  simpa [sinkParseValueAtModel, sinkParseValueAtAux] using hv

theorem sinkWalkModel_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ)
    (hsent : SinkSentinel a.ep a.n L) (hL : L + 20 < 2 ^ 64) :
    (sinkWalkModel ops ext gap empty policy L a).2 ≠ swWalkOutOfFuel := by
  have hk1 : CursorBound L ((sinkWalkInitialCtx a).k + 1) := by
    simp [sinkWalkInitialCtx, CursorBound]
  have hparse := sinkParseValueAtModel_no_exhaust ops ext gap empty policy L
    (sinkWalkInitialCtx a) 0 (by simpa [sinkWalkInitialCtx] using hsent)
    hL hk1
  have hparse' : (sinkParseValueAtAux ops ext gap empty policy (swWalkFuel L a)
      (sinkWalkInitialCtx a) 0).2 ≠ swWalkOutOfFuel := by
    simpa [sinkParseValueAtModel, swWalkFuel, sinkWalkInitialCtx] using hparse
  unfold sinkWalkModel sinkWalkAux
  dsimp only
  generalize hout : sinkParseValueAtAux ops ext gap empty policy (swWalkFuel L a)
      (sinkWalkInitialCtx a) 0 = out
  rcases out with ⟨c1, r⟩
  have hr_ne : r ≠ swWalkOutOfFuel := by simpa [hout] using hparse'
  by_cases hr : r ≠ swWalkOk
  · rw [if_pos hr]
    exact hr_ne
  · have hrok : r = swWalkOk := by
      by_cases h : r = swWalkOk
      · exact h
      · exact absurd h hr
    have hnot : ¬ r ≠ swWalkOk := by intro h; exact h hrok
    rw [if_neg hnot]
    by_cases hlt : c1.ep c1.k < a.n
    · rw [if_pos hlt]
      simpa [sinkWalkInvalidModel, swWalkInvalid] using swOut_not_invalid
    · rw [if_neg hlt]
      simpa using swOut_not_ok

/-- The source `advanceXj` cursor advance never leaves the `u64` width. -/
theorem advanceXj_lt (xp : Nat → Nat) (pos0 nxp fuel xj : Nat)
    (hnxp : nxp < 2 ^ 64) (hxj : xj < 2 ^ 64) :
    advanceXjAux xp pos0 nxp fuel xj < 2 ^ 64 := by
  induction fuel generalizing xj with
  | zero => simpa [advanceXjAux] using hxj
  | succ f ih =>
    rw [advanceXjAux]
    by_cases h : xj < nxp ∧ xp xj < pos0
    · rw [if_pos h]
      apply ih
      have : xj < nxp := h.1
      omega
    · rw [if_neg h]
      exact hxj

theorem advanceXj_width (xp : Nat → Nat) (pos0 nxp xj : Nat)
    (hnxp : nxp < 2 ^ 64) (hxj : xj < 2 ^ 64) :
    advanceXj xp pos0 nxp xj < 2 ^ 64 :=
  advanceXj_lt xp pos0 nxp (nxp - xj + 1) xj hnxp hxj

private theorem sinkWalkBodyFirst_xj_lt {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat)
    (hext : SinkWalkExternsWidth ext) (hnxp : c.nxp < 2 ^ 64)
    (hxj : c.xj < 2 ^ 64) :
    (sinkWalkBodyFirst ext empty c quote close).1.xj < 2 ^ 64 := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simp [hempty]
    exact hxj
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
        c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
          quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        have hxj' : xj' < 2 ^ 64 := by
          have := hext c.win quote close c.xp
            (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp
          simpa [hval] using this
        by_cases hret : ret = 0
        · simp [hval, hret, sinkWalkInvalidModel, hxj']
        · simp [hval, hret, hxj']
    · simp only [if_neg hcond]
      exact advanceXj_width c.xp (quote + 1) c.nxp c.xj hnxp hxj

private theorem sinkWalkBodyPolicy_xj_eq {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyPolicy ext policy c quote close).1.xj = c.xj := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan
          (fun i => c.win (quote + 1 + i)) (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        split <;> simp
    · simp [hhi]
  · simp [hpol]

private theorem sinkWalkBodySink_xj_eq {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool) :
    (sinkWalkBodySink ops c quote close is_key).1.xj = c.xj := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall : (if is_key = true then ops.key c.sink quote close
      else ops.string c.sink quote close) with
  | mk σ' r =>
    cases r with
    | ok u => simp
    | error e => simp [sinkFailModel]

/-- The delegated body model preserves `xj < 2^64` when the validator obeys
the external width boundary `SinkWalkExternsWidth`. -/
theorem sinkWalkBodyModel_xj_lt {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) (hext : SinkWalkExternsWidth ext)
    (hnxp : c.nxp < 2 ^ 64) (hxj : c.xj < 2 ^ 64) :
    (sinkWalkBodyModel ops ext empty policy c quote close is_key).1.xj <
      2 ^ 64 := by
  have hfirst := sinkWalkBodyFirst_xj_lt ext empty c quote close hext hnxp hxj
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 :
      (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    exact hfirst
  · simp only [if_neg h1]
    have hpol :
        (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1.xj =
        (sinkWalkBodyFirst ext empty c quote close).1.xj :=
      sinkWalkBodyPolicy_xj_eq ext policy _ quote close
    by_cases h2 :
        (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
          swWalkAborted
    · simp only [if_pos h2]
      rw [hpol]
      exact hfirst
    · simp only [if_neg h2]
      have hsin := sinkWalkBodySink_xj_eq ops
        (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
        quote close is_key
      rw [hsin, hpol]
      exact hfirst

theorem sinkStringValueAtModel_xj_lt {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) (hext : SinkWalkExternsWidth ext)
    (hnxp : c.nxp < 2 ^ 64) (hxj : c.xj < 2 ^ 64) :
    (sinkStringValueAtModel ops ext empty policy c p close n).1.xj <
      2 ^ 64 := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · rw [if_pos hge]
    simpa [sinkWalkInvalidModel] using hxj
  · rw [if_neg hge]
    exact sinkWalkBodyModel_xj_lt ops ext empty policy c p close false
      hext hnxp hxj

private theorem sinkScalarAtModel_xj_eq {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat) :
    (sinkScalarAtModel ops gap c p ip k n).1.xj = c.xj := by
  unfold sinkScalarAtModel
  dsimp only
  repeat (split <;> try simp [sinkWalkInvalidModel, sinkFailModel])

theorem sinkScalarAtModel_xj_lt {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat)
    (hxj : c.xj < 2 ^ 64) :
    (sinkScalarAtModel ops gap c p ip k n).1.xj < 2 ^ 64 := by
  have h := sinkScalarAtModel_xj_eq ops gap c p ip k n
  simpa [h] using hxj

private theorem sinkAux_xj_lt {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (hext : SinkWalkExternsWidth ext) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k : Nat),
        c.xj < 2 ^ 64 → c.nxp < 2 ^ 64 →
        (sinkValueAtTokenAux ops ext gap empty policy f c p depth k).1.xj <
          2 ^ 64) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        c.xj < 2 ^ 64 → c.nxp < 2 ^ 64 →
        (sinkObjectLoopAux ops ext gap empty policy f c depth).1.xj <
          2 ^ 64) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat),
        c.xj < 2 ^ 64 → c.nxp < 2 ^ 64 →
        (sinkObjectMemberAux ops ext gap empty policy f c depth k quote).1.xj <
          2 ^ 64) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        c.xj < 2 ^ 64 → c.nxp < 2 ^ 64 →
        (sinkArrayLoopAux ops ext gap empty policy f c depth).1.xj <
          2 ^ 64) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat),
        c.xj < 2 ^ 64 → c.nxp < 2 ^ 64 →
        (sinkArrayStepAux ops ext gap empty policy f c depth k).1.xj <
          2 ^ 64) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k hxj hnxp
      simpa [sinkValueAtTokenAux] using hxj
    · intro c depth hxj hnxp
      simpa [sinkObjectLoopAux] using hxj
    · intro c depth k quote hxj hnxp
      simpa [sinkObjectMemberAux] using hxj
    · intro c depth hxj hnxp
      simpa [sinkArrayLoopAux] using hxj
    · intro c depth k hxj hnxp
      simpa [sinkArrayStepAux] using hxj
  | succ f ih =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k hxj hnxp
      by_cases hp : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
        simpa using hxj
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hp hb7b hd]
            simpa using hxj
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hd hcall]
                simpa [swWithSinkError] using hxj
              | ok u =>
                have hx := ih.2.1 { c with sink := σ', k := k } (depth + 1) hxj hnxp
                cases hloop : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hx3 : c3.xj < 2 ^ 64 := by simpa [hloop] using hx
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hloop hr]
                    exact hx3
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hloop hr]
                    exact hx3
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hp hb7b hb5b hd]
              simpa using hxj
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hb5b hd hcall]
                  simpa [swWithSinkError] using hxj
                | ok u =>
                  have hx := ih.2.2.2.1 { c with sink := σ', k := k } (depth + 1) hxj hnxp
                  cases hloop : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hx3 : c3.xj < 2 ^ 64 := by simpa [hloop] using hx
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hloop hr]
                      exact hx3
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hloop hr]
                      exact hx3
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              exact sinkStringValueAtModel_xj_lt ops ext empty policy c p
                (c.ep k) c.n hext hnxp hxj
            · rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              exact sinkScalarAtModel_xj_lt ops gap c p (c.ep k) k c.n hxj
    · intro c depth hxj hnxp
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simpa [swWithErr] using hxj
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              simpa [swWithSinkK] using hxj
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              simpa [swWithSinkError] using hxj
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            exact ih.2.2.1 c depth (c.k + 1) (c.ep c.k) hxj hnxp
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            simpa using hxj
    · intro c depth k quote hxj hnxp
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        simpa [swWithErr] using hxj
      · generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbx : wb.1.xj < 2 ^ 64 := by
          have := sinkWalkBodyModel_xj_lt ops ext empty policy c quote (c.ep k) true
            hext hnxp hxj
          simpa [hwb] using this
        have hwbFr : SinkFrame c wb.1 := by
          have := sinkWalkBodyModel_frame ops ext empty policy c quote (c.ep k) true
          simpa [hwb] using this
        have hwbnxp : wb.1.nxp < 2 ^ 64 := by
          rw [SinkFrame.nxp_eq hwbFr]; exact hnxp
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            simpa [swWithErr] using hwbx
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              simpa [swWithErr] using hwbx
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hxV := ih.1 wb.1 (wb.1.ep (k + 2)) depth (k + 3)
                hwbx hwbnxp
              have houtx : outV.1.xj < 2 ^ 64 := by simpa [houtV] using hxV
              have hVFr : SinkFrame wb.1 outV.1 := by
                have := ((sinkAux_frame_mono ops ext gap empty policy f).1
                  wb.1 (wb.1.ep (k + 2)) depth (k + 3)).1
                simpa [houtV] using this
              have houtnxp : outV.1.nxp < 2 ^ 64 := by
                rw [SinkFrame.nxp_eq hVFr]; exact hwbnxp
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  simpa [swWithErr] using houtx
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        simpa [swWithSinkK] using houtx
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        simpa [swWithSinkError] using houtx
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        simpa [swWithErr] using houtx
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        exact ih.2.2.1 outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1)) houtx houtnxp
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      simpa [swWithErr] using houtx
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact houtx
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact hwbx
    · intro c depth hxj hnxp
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simpa [swWithErr] using hxj
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              simpa [swWithSinkK] using hxj
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              simpa [swWithSinkError] using hxj
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ih.2.2.2.2 c depth c.k hxj hnxp
    · intro c depth k hxj hnxp
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hxV := ih.1 c (c.ep k) depth (k + 1) hxj hnxp
      have houtx : outV.1.xj < 2 ^ 64 := by simpa [houtV] using hxV
      have hVFr : SinkFrame c outV.1 := by
        have := ((sinkAux_frame_mono ops ext gap empty policy f).1
          c (c.ep k) depth (k + 1)).1
        simpa [houtV] using this
      have houtnxp : outV.1.nxp < 2 ^ 64 := by
        rw [SinkFrame.nxp_eq hVFr]; exact hnxp
      by_cases hvalok : outV.2.2 = swWalkOk
      · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          simpa [swWithErr] using houtx
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                simpa [swWithSinkK] using houtx
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                simpa [swWithSinkError] using houtx
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact ih.2.2.2.2 outV.1 depth (outV.2.1 + 1) houtx houtnxp
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              simpa [swWithErr] using houtx
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact houtx

private theorem sinkParseValueAtAux_xj_lt {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (hext : SinkWalkExternsWidth ext)
    (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hxj : c.xj < 2 ^ 64) (hnxp : c.nxp < 2 ^ 64) :
    (sinkParseValueAtAux ops ext gap empty policy f c depth).1.xj < 2 ^ 64 := by
  rw [sinkParseValueAtAux_eq]
  dsimp only
  have hv := (sinkAux_xj_lt ops ext gap empty policy hext f).1
    { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1)
    (by simpa using hxj) hnxp
  rw [swWithK]
  simpa using hv

private theorem sinkWalkAux_xj_lt {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (hext : SinkWalkExternsWidth ext)
    (f : Nat) (a : SinkWalkArgs σ)
    (hxj : (sinkWalkInitialCtx a).xj < 2 ^ 64)
    (hnxp : (sinkWalkInitialCtx a).nxp < 2 ^ 64) :
    (sinkWalkAux ops ext gap empty policy f a).1.xj < 2 ^ 64 := by
  have hparse := sinkParseValueAtAux_xj_lt ops ext gap empty policy hext f
    (sinkWalkInitialCtx a) 0 hxj hnxp
  unfold sinkWalkAux
  dsimp only
  generalize hout : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = out
  rcases out with ⟨c1, r⟩
  have hk1 : c1.xj < 2 ^ 64 := by simpa [hout] using hparse
  by_cases hr : r ≠ swWalkOk
  · rw [if_pos hr]
    exact hk1
  · have hrok : r = swWalkOk := by
      by_cases h : r = swWalkOk
      · exact h
      · exact absurd h hr
    have hnot : ¬ r ≠ swWalkOk := by intro h; exact h hrok
    rw [if_neg hnot]
    by_cases hlt : c1.ep c1.k < a.n
    · rw [if_pos hlt]
      simpa [sinkWalkInvalidModel] using hk1
    · rw [if_neg hlt]
      simpa using hk1

/-! ## Source-width semantics -/

/-- The model-side source width domain: document lengths and the cursor are
`u64`, entry positions are `u32`, and the clamped depth bound stays inside
`u64`.  Under this domain every `@intCast` of an entry position in
`parseValueAt`, `valueAtToken`, `objectLoop` and `arrayLoop` is the identity
on `Nat`, and both the `u64` cursor arithmetic and the resulting cursor stay
inside `u64`. -/
structure SinkCtxWidth {σ : Type} (c : SinkCtx σ) (L : Nat) : Prop where
  n_lt : c.n < 2 ^ 64
  ep_lt : ∀ i, c.ep i < 2 ^ 32
  depth_lt : c.depth_lim < 2 ^ 64
  k_lt : c.k < 2 ^ 64
  xp_lt : ∀ i, c.xp i < 2 ^ 32
  nxp_lt : c.nxp < 2 ^ 64
  xj_lt : c.xj < 2 ^ 64
  /-- Adjacent staged entry positions are strictly ordered before `L`, so
  body/string slices receive `quote < close` and the source `u64` body length
  subtraction is defined and matches the non-saturating model arithmetic. -/
  ep_order : ∀ i, i + 1 < L -> c.ep i < c.ep (i + 1)

private theorem SinkFrame.preserves_width {σ : Type} {c c' : SinkCtx σ}
    {L : Nat} (hf : SinkFrame c c') (hw : SinkCtxWidth c L)
    (hk : c'.k < 2 ^ 64) (hxj : c'.xj < 2 ^ 64) :
    SinkCtxWidth c' L where
  n_lt := by rw [SinkFrame.n_eq hf]; exact hw.n_lt
  ep_lt := by intro i; rw [SinkFrame.ep_eq hf]; exact hw.ep_lt i
  depth_lt := by rw [SinkFrame.depth_eq hf]; exact hw.depth_lt
  k_lt := hk
  xp_lt := by intro i; rw [SinkFrame.xp_eq hf]; exact hw.xp_lt i
  nxp_lt := by rw [SinkFrame.nxp_eq hf]; exact hw.nxp_lt
  xj_lt := hxj
  ep_order := by
    intro i hi
    rw [SinkFrame.ep_eq hf]
    exact hw.ep_order i hi

private theorem swDepthLim_lt (m : Nat) : swDepthLim m < 2 ^ 64 := by
  unfold swDepthLim swMaxDepthBound
  split <;> omega

private theorem sinkWalkInitialCtx_width {σ : Type} (a : SinkWalkArgs σ)
    {L : Nat} (hw : SinkWalkWidth a L) :
    SinkCtxWidth (sinkWalkInitialCtx a) L where
  n_lt := by simpa [sinkWalkInitialCtx] using hw.n_lt
  ep_lt := by intro i; simpa [sinkWalkInitialCtx] using hw.ep_lt i
  depth_lt := by simpa [sinkWalkInitialCtx] using swDepthLim_lt a.max_depth
  k_lt := by simp [sinkWalkInitialCtx]
  xp_lt := by intro i; simpa [sinkWalkInitialCtx] using hw.xp_lt i
  nxp_lt := by simpa [sinkWalkInitialCtx] using hw.nxp_lt
  xj_lt := by simp [sinkWalkInitialCtx]
  ep_order := by
    intro i hi
    simpa [sinkWalkInitialCtx] using hw.ep_order i hi

private theorem sinkParseValueAtAux_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkFrame c (sinkParseValueAtAux ops ext gap empty policy f c depth).1 := by
  rw [sinkParseValueAtAux_eq]
  dsimp only
  have h0 : SinkFrame c { c with k := c.k + 1 } := by simp [SinkFrame]
  have hv : SinkFrame { c with k := c.k + 1 }
      (sinkValueAtTokenAux ops ext gap empty policy f
        { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1)).1 :=
    ((sinkAux_frame_mono ops ext gap empty policy f).1
      { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1)).1
  have hk := swWithK_frame
    (sinkValueAtTokenAux ops ext gap empty policy f
      { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1)).1
    (sinkValueAtTokenAux ops ext gap empty policy f
      { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1)).2.1
  exact SinkFrame.trans h0 (SinkFrame.trans hv hk)

private theorem sinkWalkAux_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ) :
    SinkFrame (sinkWalkInitialCtx a)
      (sinkWalkAux ops ext gap empty policy f a).1 := by
  unfold sinkWalkAux
  dsimp only
  generalize hout : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = out
  rcases out with ⟨c1, r⟩
  have hparseFr : SinkFrame (sinkWalkInitialCtx a) c1 := by
    have := sinkParseValueAtAux_frame ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0
    simpa [hout] using this
  by_cases hr : r = swWalkOk
  · have hnot : ¬ r ≠ swWalkOk := by intro h; exact h hr
    rw [if_neg hnot]
    by_cases hlt : c1.ep c1.k < a.n
    · rw [if_pos hlt]
      exact SinkFrame.trans hparseFr
        (sinkWalkInvalidModel_frame c1 swReasonTrailingData (c1.ep c1.k))
    · rw [if_neg hlt]
      exact SinkFrame.trans hparseFr (by simp [SinkFrame])
  · rw [if_pos hr]
    exact hparseFr

theorem sinkValueAtTokenModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) :
    SinkFrame c
      (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1 :=
  ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelV L c.depth_lim k depth)).1 c p depth k).1

theorem sinkObjectLoopModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkFrame c
      (sinkObjectLoopModel ops ext gap empty policy L c depth).1 :=
  ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelObj L c.depth_lim c.k depth)).2.1 c depth).1

theorem sinkArrayLoopModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkFrame c
      (sinkArrayLoopModel ops ext gap empty policy L c depth).1 :=
  ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelArr L c.depth_lim c.k depth)).2.2.2.1 c depth).1

theorem sinkParseValueAtModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat) :
    SinkFrame c
      (sinkParseValueAtModel ops ext gap empty policy L c depth).1 :=
  sinkParseValueAtAux_frame ops ext gap empty policy
    (swFuelV L c.depth_lim (c.k + 1) depth) c depth

theorem sinkWalkModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ) :
    SinkFrame (sinkWalkInitialCtx a)
      (sinkWalkModel ops ext gap empty policy L a).1 :=
  sinkWalkAux_frame ops ext gap empty policy (swWalkFuel L a) a

theorem sinkValueAtTokenModel_width {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hw : SinkCtxWidth c L)
    (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) (hk : CursorBound L k) :
    SinkCtxWidth (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1 L := by
  have hfr := ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelV L c.depth_lim k depth)).1 c p depth k).1
  have hcur := ((sinkAux_cursor_bound ops ext gap empty policy
    (swFuelV L c.depth_lim k depth) L hL).1 c p depth k hsent hck hk).1
  have hklt :
      (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1.k < 2 ^ 64 := by
    have hb :
        (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1.k ≤
          L + 1 := by
      simpa [sinkValueAtTokenModel, CursorBound] using hcur
    omega
  have hxj :
      (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1.xj <
        2 ^ 64 := by
    have := (sinkAux_xj_lt ops ext gap empty policy hext
      (swFuelV L c.depth_lim k depth)).1 c p depth k hw.xj_lt hw.nxp_lt
    simpa [sinkValueAtTokenModel] using this
  exact SinkFrame.preserves_width hfr hw hklt hxj

theorem sinkObjectLoopModel_width {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hw : SinkCtxWidth c L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel c.ep c.n L)
    (hL : L + 20 < 2 ^ 64) (hck : CursorBound L c.k) :
    SinkCtxWidth (sinkObjectLoopModel ops ext gap empty policy L c depth).1 L := by
  have hfr := ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelObj L c.depth_lim c.k depth)).2.1 c depth).1
  have hcur := (sinkAux_cursor_bound ops ext gap empty policy
    (swFuelObj L c.depth_lim c.k depth) L hL).2.1 c depth hsent hck
  have hklt :
      (sinkObjectLoopModel ops ext gap empty policy L c depth).1.k < 2 ^ 64 := by
    have hb :
        (sinkObjectLoopModel ops ext gap empty policy L c depth).1.k ≤
          L + 1 := by
      simpa [sinkObjectLoopModel, CursorBound] using hcur
    omega
  have hxj :
      (sinkObjectLoopModel ops ext gap empty policy L c depth).1.xj < 2 ^ 64 := by
    have := (sinkAux_xj_lt ops ext gap empty policy hext
      (swFuelObj L c.depth_lim c.k depth)).2.1 c depth hw.xj_lt hw.nxp_lt
    simpa [sinkObjectLoopModel] using this
  exact SinkFrame.preserves_width hfr hw hklt hxj

theorem sinkArrayLoopModel_width {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hw : SinkCtxWidth c L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel c.ep c.n L)
    (hL : L + 20 < 2 ^ 64) (hck : CursorBound L c.k) :
    SinkCtxWidth (sinkArrayLoopModel ops ext gap empty policy L c depth).1 L := by
  have hfr := ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelArr L c.depth_lim c.k depth)).2.2.2.1 c depth).1
  have hcur := (sinkAux_cursor_bound ops ext gap empty policy
    (swFuelArr L c.depth_lim c.k depth) L hL).2.2.2.1 c depth hsent hck
  have hklt :
      (sinkArrayLoopModel ops ext gap empty policy L c depth).1.k < 2 ^ 64 := by
    have hb :
        (sinkArrayLoopModel ops ext gap empty policy L c depth).1.k ≤
          L + 1 := by
      simpa [sinkArrayLoopModel, CursorBound] using hcur
    omega
  have hxj :
      (sinkArrayLoopModel ops ext gap empty policy L c depth).1.xj < 2 ^ 64 := by
    have := (sinkAux_xj_lt ops ext gap empty policy hext
      (swFuelArr L c.depth_lim c.k depth)).2.2.2.1 c depth hw.xj_lt hw.nxp_lt
    simpa [sinkArrayLoopModel] using this
  exact SinkFrame.preserves_width hfr hw hklt hxj

theorem sinkParseValueAtModel_width {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hw : SinkCtxWidth c L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel c.ep c.n L)
    (hL : L + 20 < 2 ^ 64) (hk1 : CursorBound L (c.k + 1)) :
    SinkCtxWidth (sinkParseValueAtModel ops ext gap empty policy L c depth).1 L := by
  have hfr := sinkParseValueAtAux_frame ops ext gap empty policy
    (swFuelV L c.depth_lim (c.k + 1) depth) c depth
  have hcur := sinkParseValueAtAux_cursor_bound ops ext gap empty policy L hL
    (swFuelV L c.depth_lim (c.k + 1) depth) c depth hsent hk1
  have hklt :
      (sinkParseValueAtModel ops ext gap empty policy L c depth).1.k < 2 ^ 64 := by
    have hb :
        (sinkParseValueAtModel ops ext gap empty policy L c depth).1.k ≤
          L + 2 := by
      simpa [sinkParseValueAtModel] using hcur
    omega
  have hxj :
      (sinkParseValueAtModel ops ext gap empty policy L c depth).1.xj < 2 ^ 64 := by
    have := sinkParseValueAtAux_xj_lt ops ext gap empty policy hext
      (swFuelV L c.depth_lim (c.k + 1) depth) c depth hw.xj_lt hw.nxp_lt
    simpa [sinkParseValueAtModel] using this
  exact SinkFrame.preserves_width hfr hw hklt hxj

theorem sinkParseValueAtModel_wellFormed {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hw : SinkCtxWidth c L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel c.ep c.n L)
    (hL : L + 20 < 2 ^ 64) (hk1 : CursorBound L (c.k + 1)) :
    (sinkParseValueAtModel ops ext gap empty policy L c depth).2 ≠
        swWalkOutOfFuel ∧
      SinkCtxWidth (sinkParseValueAtModel ops ext gap empty policy L c depth).1 L :=
  ⟨sinkParseValueAtModel_no_exhaust ops ext gap empty policy L c depth hsent hL hk1,
    sinkParseValueAtModel_width ops ext gap empty policy L c depth hw hext hsent hL hk1⟩

theorem sinkWalkModel_cursor_bound {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ)
    (hsent : SinkSentinel a.ep a.n L) (hL : L + 20 < 2 ^ 64) :
    (sinkWalkModel ops ext gap empty policy L a).1.k ≤ L + 2 :=
  sinkWalkAux_cursor_bound ops ext gap empty policy L hL
    (swWalkFuel L a) a hsent

theorem sinkWalkModel_width {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ)
    (hw : SinkWalkWidth a L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel a.ep a.n L)
    (hL : L + 20 < 2 ^ 64) :
    SinkCtxWidth (sinkWalkModel ops ext gap empty policy L a).1 L := by
  have hfr := sinkWalkAux_frame ops ext gap empty policy (swWalkFuel L a) a
  have h0w := sinkWalkInitialCtx_width a hw
  have hcur := sinkWalkAux_cursor_bound ops ext gap empty policy L hL
    (swWalkFuel L a) a hsent
  have hklt : (sinkWalkModel ops ext gap empty policy L a).1.k < 2 ^ 64 := by
    have hb : (sinkWalkModel ops ext gap empty policy L a).1.k ≤ L + 2 := by
      simpa [sinkWalkModel] using hcur
    omega
  have hxj : (sinkWalkModel ops ext gap empty policy L a).1.xj < 2 ^ 64 := by
    have := sinkWalkAux_xj_lt ops ext gap empty policy hext (swWalkFuel L a) a
      (by simp [sinkWalkInitialCtx])
      (by simpa [sinkWalkInitialCtx] using hw.nxp_lt)
    simpa [sinkWalkModel] using this
  exact SinkFrame.preserves_width hfr h0w hklt hxj

theorem sinkWalkModel_source_wellFormed {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ)
    (hw : SinkWalkWidth a L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel a.ep a.n L)
    (hL : L + 20 < 2 ^ 64) :
    (sinkWalkModel ops ext gap empty policy L a).2 ≠ swWalkOutOfFuel ∧
      SinkCtxWidth (sinkWalkModel ops ext gap empty policy L a).1 L :=
  ⟨sinkWalkModel_no_exhaust ops ext gap empty policy L a hsent hL,
    sinkWalkModel_width ops ext gap empty policy L a hw hext hsent hL⟩

/-- Under the ordered source domain, an adjacent staged string body with
`close < n` has `quote < close`; this excludes the saturating `close - quote`
case and matches the source `u64` body length subtraction. -/
theorem sinkCtxWidth_body_quote_lt_close {σ : Type} {c : SinkCtx σ} {L : Nat}
    (hw : SinkCtxWidth c L) (hsent : SinkSentinel c.ep c.n L) {i : Nat}
    (hle : i + 1 ≤ L + 7) (hclose : c.ep (i + 1) < c.n) :
    c.ep i < c.ep (i + 1) := by
  have hi : i + 1 < L := lt_of_sentinel_lt hsent hle hclose
  exact hw.ep_order i hi

/-- The object-key body path takes `quote = ep k` and `close = ep (k+1)`;
under the ordered domain and `close < n` the source body length is defined. -/
theorem sinkObjectLoopAux_first_key_body_order {σ : Type}
    (ops : SinkOps σ) (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (c : SinkCtx σ) (depth : Nat) {L : Nat}
    (hw : SinkCtxWidth c L) (hsent : SinkSentinel c.ep c.n L)
    (hck : CursorBound L c.k) (hclose : c.ep (c.k + 1) < c.n) :
    c.ep c.k < c.ep (c.k + 1) :=
  sinkCtxWidth_body_quote_lt_close hw hsent
    (by unfold CursorBound at hck; omega) hclose

/-- A string-value body called with `p = ep (k-1)` and `close = ep k < n`
has the source ordering `p < close`. -/
theorem sinkValueAtTokenAux_string_body_order {σ : Type}
    (ops : SinkOps σ) (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (c : SinkCtx σ) (p depth k : Nat) {L : Nat}
    (hw : SinkCtxWidth c L) (hsent : SinkSentinel c.ep c.n L)
    (hk : CursorBound L k) (hkpos : 1 ≤ k)
    (hp : p = c.ep (k - 1)) (hclose : c.ep k < c.n) :
    p < c.ep k := by
  rw [hp]
  have hk1 : k - 1 + 1 < L := by
    have hkL : k < L :=
      lt_of_sentinel_lt hsent (by unfold CursorBound at hk; omega) hclose
    omega
  have hord := hw.ep_order (k - 1) hk1
  simpa [Nat.sub_add_cancel hkpos] using hord

/-! ## Non-vacuity witnesses -/

def wbBytes (xs : List UInt8) : Nat → UInt8 := fun i => xs.getD i 0

def wbEp (xs : List Nat) : Nat → Nat := fun i => xs.getD i 0

def wbCtx (b : Nat → UInt8) (ep : Nat → Nat) (n k depth_lim : Nat) :
    SinkCtx Nat :=
  { witnessCtx witnessSinkState with
    b := b, ep := ep, n := n, k := k, depth_lim := depth_lim }

def wbObjFailOps : SinkOps Nat :=
  { witnessOkOps with beginObject := fun s => (s, .error .noMemory) }

def wbArrFailOps : SinkOps Nat :=
  { witnessOkOps with beginArray := fun s => (s, .error .noMemory) }

def wbEndFailOps : SinkOps Nat :=
  { witnessOkOps with
    endObject := fun s => (s, .error .badTape)
    endArray := fun s => (s, .error .badTape) }

theorem witness_valueAtToken_ge_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2.2 = swWalkInvalid := by
  simp [sinkValueAtTokenAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedByte]

theorem witness_valueAtToken_object_limit :
    let c := wbCtx (wbBytes [0x7B]) (wbEp []) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 10 0).2.2 = swWalkLimit := by
  simp [sinkValueAtTokenAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkLimitModel,
    swWalkLimit, swReasonDepthExceeded]

theorem witness_valueAtToken_object_begin_fail :
    let c := wbCtx (wbBytes [0x7B]) (wbEp []) 10 0 10
    (sinkValueAtTokenAux wbObjFailOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2.2 = swWalkFailed := by
  simp [sinkValueAtTokenAux, wbObjFailOps, wbCtx, witnessCtx, wbBytes,
    wbEp, witnessOkOps, witnessPassExterns, witnessNoGap, sinkFailModel,
    swWalkFailed]

theorem witness_valueAtToken_object_loop_ok :
    let c := wbCtx (wbBytes [0x7B, 0x7D]) (wbEp [0, 1]) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      false false 2 c 0 0 1).2.2 = swWalkOk := by
  simp [sinkValueAtTokenAux, sinkObjectLoopAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    swWalkOk, swWalkInvalid, swReasonUnexpectedByte, sinkWalkInvalidModel]

theorem witness_valueAtToken_array_loop_ok :
    let c := wbCtx (wbBytes [0x5B, 0x5D]) (wbEp [0, 1]) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      false false 2 c 0 0 1).2.2 = swWalkOk := by
  simp [sinkValueAtTokenAux, sinkArrayLoopAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    swWalkOk, swWalkInvalid, swReasonUnexpectedByte, sinkWalkInvalidModel]

theorem witness_valueAtToken_string_ok :
    let c := wbCtx (wbBytes [0x22]) (wbEp [0, 2]) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 1).2.2 = swWalkOk := by
  simp [sinkValueAtTokenAux, sinkStringValueAtModel, sinkWalkBodyModel,
    sinkWalkBodyFirst, sinkWalkBodyPolicy, sinkWalkBodySink, wbCtx,
    witnessCtx, wbBytes, wbEp, witnessOkOps, witnessPassExterns,
    witnessNoGap, swWalkOk, swWalkInvalid, swReasonUnexpectedEnd,
    sinkWalkInvalidModel, swWithErr, swWithSinkK]

theorem witness_valueAtToken_object_loop_fail :
    let c := wbCtx (wbBytes [0x7B]) (wbEp [0, 10]) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 1).2.2 = swWalkInvalid := by
  simp [sinkValueAtTokenAux, sinkObjectLoopAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    swWalkOk, swWalkInvalid, swReasonUnexpectedByte, sinkWalkInvalidModel]

theorem witness_valueAtToken_array_limit :
    let c := wbCtx (wbBytes [0x5B]) (wbEp []) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 10 0).2.2 = swWalkLimit := by
  simp [sinkValueAtTokenAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkLimitModel,
    swWalkLimit, swReasonDepthExceeded]

theorem witness_valueAtToken_array_begin_fail :
    let c := wbCtx (wbBytes [0x5B]) (wbEp []) 10 0 10
    (sinkValueAtTokenAux wbArrFailOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2.2 = swWalkFailed := by
  simp [sinkValueAtTokenAux, wbArrFailOps, wbCtx, witnessCtx, wbBytes,
    wbEp, witnessOkOps, witnessPassExterns, witnessNoGap, sinkFailModel,
    swWalkFailed]

theorem witness_valueAtToken_array_loop_fail :
    let c := wbCtx (wbBytes [0x5B]) (wbEp [0, 10]) 10 0 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 1).2.2 = swWalkInvalid := by
  simp [sinkValueAtTokenAux, sinkArrayLoopAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    swWalkOk, swWalkInvalid, swReasonUnexpectedByte, sinkWalkInvalidModel]

theorem witness_valueAtToken_scalar :
    let c := wbCtx (wbBytes [0x78]) (wbEp [0, 1]) 10 1 10
    (sinkValueAtTokenAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 1).2.2 = swWalkInvalid := by
  simp [sinkValueAtTokenAux, sinkScalarAtModel, sinkScalarEe, sinkScanAux,
    wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps, witnessPassExterns,
    witnessNoGap, sinkNumberLead, sinkLiteralSelect, sinkIsWs,
    sinkWalkInvalidModel, swWalkInvalid, swReasonUnexpectedByte]

theorem witness_objectLoop_first_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid := by
  simp [sinkObjectLoopAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedByte]

theorem witness_objectLoop_first_close_ok :
    let c := wbCtx (wbBytes [0x7D]) (wbEp [0]) 10 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkOk := by
  simp [sinkObjectLoopAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, swWalkOk]

theorem witness_objectLoop_first_close_fail :
    let c := wbCtx (wbBytes [0x7D]) (wbEp [0]) 10 0 10
    (sinkObjectLoopAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkFailed := by
  simp [sinkObjectLoopAux, wbEndFailOps, wbCtx, witnessCtx, wbBytes,
    wbEp, witnessOkOps, witnessPassExterns, witnessNoGap, sinkFailModel,
    swWalkFailed]

theorem witness_objectLoop_first_bad_quote :
    let c := wbCtx (wbBytes [0x78]) (wbEp [0]) 10 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid := by
  simp [sinkObjectLoopAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedByte]

theorem witness_objectLoop_first_key :
    let c := wbCtx (wbBytes [0x22]) (wbEp [0, 10]) 10 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0).2 = swWalkInvalid := by
  simp [sinkObjectLoopAux, sinkObjectMemberAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkWalkInvalidModel, swWalkInvalid, swReasonUnexpectedEnd]

theorem witness_objectMember_close_ge :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedEnd]

theorem witness_objectMember_walkBody_fail :
    let c := wbCtx (wbBytes []) (wbEp [3]) 10 0 10
    (sinkObjectMemberAux witnessKeyFailOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkFailed := by
  simp [sinkObjectMemberAux, sinkWalkBodyModel, sinkWalkBodyFirst,
    sinkWalkBodyPolicy, sinkWalkBodySink, witnessKeyFailOps, wbCtx,
    witnessCtx, wbBytes, wbEp, witnessPassExterns, witnessNoGap,
    sinkFailModel, swWalkFailed]

theorem witness_objectMember_colon_ge :
    let c := wbCtx (wbBytes []) (wbEp [3, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkWalkBodyModel, sinkWalkBodyFirst,
    sinkWalkBodyPolicy, sinkWalkBodySink, wbCtx, witnessCtx, wbBytes,
    wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedColon]

theorem witness_objectMember_colon_byte :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0x78]) (wbEp [3, 4]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkWalkBodyModel, sinkWalkBodyFirst,
    sinkWalkBodyPolicy, sinkWalkBodySink, wbCtx, witnessCtx, wbBytes,
    wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkWalkInvalidModel, swWalkInvalid, swReasonExpectedColon]

theorem witness_objectMember_value_fail :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0x3A]) (wbEp [3, 4, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkWalkBodyModel,
    sinkWalkBodyFirst, sinkWalkBodyPolicy, sinkWalkBodySink, wbCtx,
    witnessCtx, wbBytes, wbEp, witnessOkOps, witnessPassExterns,
    witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedByte]

theorem witness_objectMember_after_ge :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22]) (wbEp [3, 4, 5, 7, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonExpectedComma]

theorem witness_objectMember_after_close_ok :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x7D])
      (wbEp [3, 4, 5, 7, 6]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkOk := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, swWalkOk]

theorem witness_objectMember_after_close_fail :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x7D])
      (wbEp [3, 4, 5, 7, 6]) 10 0 10
    (sinkObjectMemberAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkFailed := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbEndFailOps, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkFailModel,
    swWalkFailed]

theorem witness_objectMember_after_bad_comma :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x78])
      (wbEp [3, 4, 5, 7, 6]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonExpectedComma]

theorem witness_objectMember_next_key_refuse :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x2C])
      (wbEp [3, 4, 5, 7, 6, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedByte]

theorem witness_objectMember_next_key_bad_quote :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x2C, 0x78])
      (wbEp [3, 4, 5, 7, 6, 7]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedByte]

theorem witness_objectMember_next_key :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x2C, 0x22])
      (wbEp [3, 4, 5, 7, 6, 7, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 3 c 0 0 0).2 = swWalkInvalid := by
  simp [sinkObjectMemberAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedEnd]

theorem witness_arrayStep_value_fail :
    let c := wbCtx (wbBytes []) (wbEp [10]) 10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkInvalid := by
  simp [sinkArrayStepAux, sinkValueAtTokenAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkWalkInvalidModel, swWalkInvalid, swReasonUnexpectedByte]

theorem witness_arrayStep_after_ge :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22]) (wbEp [5, 7, 10])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkInvalid := by
  simp [sinkArrayStepAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonExpectedComma]

theorem witness_arrayStep_after_close_ok :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x5D]) (wbEp [5, 7, 6])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkOk := by
  simp [sinkArrayStepAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, swWalkOk]

theorem witness_arrayStep_after_close_fail :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x5D]) (wbEp [5, 7, 6])
      10 0 10
    (sinkArrayStepAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkFailed := by
  simp [sinkArrayStepAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbEndFailOps, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkFailModel,
    swWalkFailed]

theorem witness_arrayStep_after_bad_comma :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x78]) (wbEp [5, 7, 6])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkInvalid := by
  simp [sinkArrayStepAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonExpectedComma]

theorem witness_arrayStep_next :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x2C]) (wbEp [5, 7, 6, 10])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 3 c 0 0).2 = swWalkInvalid := by
  simp [sinkArrayStepAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedByte]

theorem witness_arrayLoop_first_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkArrayLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid := by
  simp [sinkArrayLoopAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedByte]

theorem witness_arrayLoop_first_close_ok :
    let c := wbCtx (wbBytes [0x5D]) (wbEp [0]) 10 0 10
    (sinkArrayLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkOk := by
  simp [sinkArrayLoopAux, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, swWalkOk]

theorem witness_arrayLoop_first_close_fail :
    let c := wbCtx (wbBytes [0x5D]) (wbEp [0]) 10 0 10
    (sinkArrayLoopAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkFailed := by
  simp [sinkArrayLoopAux, wbEndFailOps, wbCtx, witnessCtx, wbBytes,
    wbEp, witnessOkOps, witnessPassExterns, witnessNoGap, sinkFailModel,
    swWalkFailed]

theorem witness_arrayLoop_value :
    let c := wbCtx (wbBytes [0x78]) (wbEp [0, 1]) 10 0 10
    (sinkArrayLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 3 c 0).2 = swWalkInvalid := by
  simp [sinkArrayLoopAux, sinkArrayStepAux, sinkValueAtTokenAux,
    sinkScalarAtModel, sinkScalarEe, sinkScanAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkNumberLead, sinkLiteralSelect, sinkIsWs, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedByte]

theorem witness_parseValueAt_ge_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkParseValueAtAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid := by
  simp [sinkParseValueAtAux, sinkValueAtTokenAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkWalkInvalidModel, swWalkInvalid, swReasonUnexpectedByte]

theorem witness_parseValueAt_string_ok :
    let c := wbCtx (wbBytes [0x22]) (wbEp [0, 2]) 5 0 10
    (sinkParseValueAtAux witnessOkOps witnessPassExterns witnessNoGap
      true true 1 c 0).2 = swWalkOk := by
  simp [sinkParseValueAtAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp, witnessOkOps,
    witnessPassExterns, witnessNoGap, swWalkOk]

def wbArgs (win : Nat → UInt8) (n : Nat) (ep : Nat → Nat) :
    SinkWalkArgs Nat :=
  { win := win, n := n, ep := ep, xp := fun _ => 0, nxp := 0,
    any_hi := false, max_depth := 1024, sink := witnessSinkState,
    refuse_reason := 0, refuse_offset := 0, sink_error := none }

theorem witness_walk_parse_fail :
    let a := wbArgs (wbBytes []) 0 (wbEp [])
    (sinkWalkModel witnessOkOps witnessPassExterns witnessNoGap
      true false 3 a).2 = swWalkInvalid := by
  simp [sinkWalkModel, sinkWalkAux, swWalkFuel, sinkWalkInitialCtx,
    sinkParseValueAtAux, sinkValueAtTokenAux, swDepthLim, swFuelV,
    sinkWalkInvalidModel, wbArgs, wbBytes, wbEp, witnessSinkState,
    witnessOkOps, witnessPassExterns, witnessNoGap, swWalkInvalid,
    swReasonUnexpectedByte]

theorem witness_walk_trailing :
    let a := wbArgs (wbBytes [0x22]) 2 (wbEp [0, 1, 0])
    (sinkWalkModel witnessOkOps witnessPassExterns witnessNoGap
      true false 3 a).2 = swWalkInvalid := by
  simp [sinkWalkModel, sinkWalkAux, swWalkFuel, sinkWalkInitialCtx,
    sinkParseValueAtAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, swDepthLim, swFuelV, sinkWalkInvalidModel,
    wbArgs, wbBytes, wbEp, witnessSinkState, witnessOkOps,
    witnessPassExterns, witnessNoGap, swWalkInvalid, swWalkOk,
    swReasonTrailingData]

theorem witness_walk_ok :
    let a := wbArgs (wbBytes [0x22]) 2 (wbEp [0, 1, 2])
    (sinkWalkModel witnessOkOps witnessPassExterns witnessNoGap
      true false 3 a).2 = swWalkOk := by
  simp [sinkWalkModel, sinkWalkAux, swWalkFuel, sinkWalkInitialCtx,
    sinkParseValueAtAux, sinkValueAtTokenAux, sinkStringValueAtModel,
    sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, swDepthLim, swFuelV, wbArgs, wbBytes, wbEp,
    witnessSinkState, witnessOkOps, witnessPassExterns, witnessNoGap,
    swWalkOk, swWithErr]

/-! ## Axiom census -/

#print axioms sinkRecursiveClosurePins_count
#print axioms sinkRecursiveClosurePins_digests
#print axioms sinkValueAtTokenAux_ge_refuse
#print axioms sinkObjectLoopAux_first_refuse
#print axioms sinkObjectMember_close_ge
#print axioms sinkArrayLoopAux_first_refuse
#print axioms sinkArrayStepAux_value_fail
#print axioms sinkParseValueAtAux_eq
#print axioms sinkWalkAux_eq
#print axioms sinkAux_frame_mono
#print axioms sinkAux_no_exhaust
#print axioms sinkValueAtTokenModel_no_exhaust
#print axioms sinkObjectLoopModel_no_exhaust
#print axioms sinkArrayLoopModel_no_exhaust
#print axioms sinkParseValueAtModel_no_exhaust
#print axioms sinkWalkModel_no_exhaust
#print axioms sinkWalkModel_width
#print axioms sinkWalkModel_cursor_bound
#print axioms sinkWalkModel_source_wellFormed
#print axioms sinkValueAtTokenModel_frame
#print axioms sinkObjectLoopModel_frame
#print axioms sinkArrayLoopModel_frame
#print axioms sinkParseValueAtModel_frame
#print axioms sinkWalkModel_frame
#print axioms advanceXj_width
#print axioms sinkWalkBodyModel_xj_lt
#print axioms sinkStringValueAtModel_xj_lt
#print axioms sinkScalarAtModel_xj_lt
#print axioms sinkCtxWidth_body_quote_lt_close
#print axioms sinkObjectLoopAux_first_key_body_order
#print axioms sinkValueAtTokenAux_string_body_order
#print axioms witness_objectMember_next_key_bad_quote
#print axioms witness_valueAtToken_ge_refuse
#print axioms witness_objectLoop_first_close_ok
#print axioms witness_objectMember_next_key
#print axioms witness_arrayStep_next
#print axioms witness_walk_ok
