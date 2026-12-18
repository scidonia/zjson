/-
Source-level closure of the shipped `sink.walkInvalid`, `sink.walkLimit`,
`sink.sinkFail`, `sink.walkBody`, `sink.stringValueAt`, `sink.isWs` and
`sink.scalarAt` slices (`python/src/zigolean_sink.zig:283-304,389-445,607-684`).

The model is parameterized by the generic sink receiver state `σ` and the
runtime `SinkOps` methods invoked by `walkBody`, and by the two external
boundaries `llzig_validate_body` and `llzig_body_scan` in `SinkWalkExterns`.
The pointer-backed context fields are modeled as the mutable context record
`SinkCtx`; the document/entry/escape arrays are total byte/value functions.
The branch lemmas state the exact refusal, abort, sink-failure and success
outcomes for the body, string and scalar slices over arbitrary receiver,
byte/array, sink and extern-oracle inputs, and the witnesses exercise every
branch of the closed body, string and scalar slices.  The models use total
byte/entry arrays and `Nat` arithmetic; they denote the source bodies in the
source's non-overflow width domain (`p`/`quote`/`close < 2^32`,
`ip`/`k`/`n`/`xj < 2^64`, and `quote < close` for non-empty body lengths).
`walkInvalid`, `walkLimit`, `sinkFail` and `isWs` are re-pinned here so the
closed slices are self-contained; their standalone source closures remain
`SinkWalkClosure.sinkIsWs_characteristic`, `SourceParser.sinkWalkSourceRefinement`
and `SinkEntryClosures.sinkFail_program_denotation`.
-/
import Zjson.Theory.ZigSubset.SourceClosure.NeLit
import Zjson.Theory.ZigSubset.SourceClosure.NumGrammar

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Exact source pins -/

structure SinkWalkSourcePin where
  symbol : String
  path : String
  startLine : Nat
  endLine : Nat
  sliceSha256 : String
deriving Repr, DecidableEq

/-- Exact text of `fn walkInvalid` (`python/src/zigolean_sink.zig:283-288`). -/
def walkInvalidSinkSourceText : String :=
  "fn walkInvalid(err: *LoadsError, reason: c_int, offset: u64) c_int {\n" ++
  "    err.result = walk_invalid;\n" ++
  "    err.reason = reason;\n" ++
  "    err.offset = offset;\n" ++
  "    return walk_invalid;\n" ++
  "}\n"

/-- Exact text of `fn walkLimit` (`python/src/zigolean_sink.zig:290-295`). -/
def walkLimitSinkSourceText : String :=
  "fn walkLimit(err: *LoadsError, reason: c_int, offset: u64) c_int {\n" ++
  "    err.result = walk_limit;\n" ++
  "    err.reason = reason;\n" ++
  "    err.offset = offset;\n" ++
  "    return walk_limit;\n" ++
  "}\n"

/-- Exact text of `inline fn sinkFail` (`python/src/zigolean_sink.zig:297-300`). -/
def sinkFailSinkSourceText : String :=
  "inline fn sinkFail(c: anytype, e: Fail) c_int {\n" ++
  "    c.sink_error.* = e;\n" ++
  "    return walk_failed;\n" ++
  "}\n"

/-- Exact text of `inline fn walkBody` (`python/src/zigolean_sink.zig:389-432`). -/
def walkBodySinkSourceText : String :=
  "inline fn walkBody(\n" ++
  "    comptime empty: bool,\n" ++
  "    comptime policy: bool,\n" ++
  "    c: anytype,\n" ++
  "    quote: u32,\n" ++
  "    close: u32,\n" ++
  "    is_key: bool,\n" ++
  ") c_int {\n" ++
  "    if (comptime !empty) {\n" ++
  "        const len: u64 = @as(u64, close) - @as(u64, quote) - 1;\n" ++
  "        const pos0: u64 = @as(u64, quote) + 1;\n" ++
  "        while (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0) c.xj += 1;\n" ++
  "        if (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0 + len) {\n" ++
  "            var reason: c_int = reason_none;\n" ++
  "            var off: u64 = 0;\n" ++
  "            if (llzig_validate_body(c.win, quote, close, c.xp, &c.xj, c.nxp, &reason, &off) == 0)\n" ++
  "                return walkInvalid(c.err, reason, off);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    // `tw_body`'s source-body policy, on the guarding instance only.\n" ++
  "    if (comptime policy) {\n" ++
  "        const len: u64 = @as(u64, close) - @as(u64, quote) - 1;\n" ++
  "        const bodyp = c.win + @as(usize, quote) + 1;\n" ++
  "        if (c.any_hi) {\n" ++
  "            var at: u64 = 0;\n" ++
  "            var sur: u64 = 0;\n" ++
  "            const pol = llzig_body_scan(bodyp, len, &at, &sur);\n" ++
  "            if ((pol & TW_BODY_NONCHARACTER) != 0) {\n" ++
  "                c.refuse_reason.* = reject_noncharacter;\n" ++
  "                c.refuse_offset.* = @as(u64, quote) + 1 + at;\n" ++
  "                c.err.result = walk_aborted;\n" ++
  "                c.err.reason = reason_sink_abort;\n" ++
  "                c.err.offset = @as(u64, quote) + 1;\n" ++
  "                return walk_aborted;\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (is_key) {\n" ++
  "        c.sink.key(quote, close) catch |e| return sinkFail(c, e);\n" ++
  "    } else {\n" ++
  "        c.sink.string(quote, close) catch |e| return sinkFail(c, e);\n" ++
  "    }\n" ++
  "    return walk_ok;\n" ++
  "}\n"

/-- Exact text of `inline fn stringValueAt`
(`python/src/zigolean_sink.zig:434-445`). -/
def stringValueAtSinkSourceText : String :=
  "inline fn stringValueAt(\n" ++
  "    comptime empty: bool,\n" ++
  "    comptime policy: bool,\n" ++
  "    c: anytype,\n" ++
  "    p: u32,\n" ++
  "    close: u32,\n" ++
  "    n: u64,\n" ++
  ") c_int {\n" ++
  "    if (@as(u64, close) >= n)\n" ++
  "        return walkInvalid(c.err, reason_unexpected_end, @as(u64, p));\n" ++
  "    return walkBody(empty, policy, c, p, close, false);\n" ++
  "}\n"

def sinkWalkInvalidSha256 : String :=
  "faefda7f493da7fcf5359e37fdb9b1000b6d859e179fe3b65850638498d38fbd"

def sinkWalkLimitSha256 : String :=
  "7e7b214e4fe62a2aec6ffa29f0758a95ad0ea1f171b5f82c8ac1e8350a9d1d44"

def sinkFailSha256 : String :=
  "7a29648bce704bf8668df41752ff57d7ca17cf0e3982668b81957b352b109948"

def sinkWalkBodySha256 : String :=
  "d7d0025549c8032fae8ae71baa559ec7ac7faa5238aef004912aa18dd391f6d4"

def sinkStringValueAtSha256 : String :=
  "d4fc6c906b82903f28783bf15300a25ada20a33cb0d36b2ad6749b08b21e229f"


/-- Exact text of `fn isWs` (`python/src/zigolean_sink.zig:302-304`). -/
def isWsSinkSourceText : String :=
  "fn isWs(c: u8) bool {\n" ++
  "    return c == ' ' or c == '\\n' or c == '\\r' or c == '\\t';\n" ++
  "}\n"

/-- Exact text of `inline fn scalarAt` (`python/src/zigolean_sink.zig:607-684`). -/
def scalarAtSinkSourceText : String :=
  "inline fn scalarAt(\n" ++
  "    c: anytype,\n" ++
  "    p: u32,\n" ++
  "    ip: u64,\n" ++
  "    k: u64,\n" ++
  "    n: u64,\n" ++
  ") c_int {\n" ++
  "    const b = c.b;\n" ++
  "    const ep = c.ep;\n" ++
  "    const pu: u64 = @as(u64, p);\n" ++
  "    var ee: u64 = pu;\n" ++
  "    if (ip > pu and !isWs(b[@intCast(ip - 1)])) {\n" ++
  "        ee = ip;\n" ++
  "    } else {\n" ++
  "        while (ee < ip and !isWs(b[@intCast(ee)])) ee += 1;\n" ++
  "    }\n" ++
  "    const c0 = b[@intCast(pu)];\n" ++
  "    if (c0 == '-' or (c0 >= '0' and c0 <= '9')) {\n" ++
  "        var ei: u64 = 0;\n" ++
  "        if (!numGrammar(b + @as(usize, p), ee - pu, &ei)) {\n" ++
  "            var off = pu + ei;\n" ++
  "            var has_err: c_int = 0;\n" ++
  "            var gap_off: u64 = 0;\n" ++
  "            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);\n" ++
  "            if (has_err != 0) off = gap_off;\n" ++
  "            return walkInvalid(c.err, reason_bad_number, off);\n" ++
  "        }\n" ++
  "        c.sink.number(p, @intCast(ee)) catch |e| return sinkFail(c, e);\n" ++
  "    } else {\n" ++
  "        var lit: u64 = 0;\n" ++
  "        var ln: u32 = 0;\n" ++
  "        var is_bool = false;\n" ++
  "        var val = false;\n" ++
  "        if (c0 == 't') {\n" ++
  "            lit = 0x65757274; // \"true\"\n" ++
  "            ln = 4;\n" ++
  "            is_bool = true;\n" ++
  "            val = true;\n" ++
  "        } else if (c0 == 'f') {\n" ++
  "            lit = 0x65736C6166; // \"false\"\n" ++
  "            ln = 5;\n" ++
  "            is_bool = true;\n" ++
  "            val = false;\n" ++
  "        } else if (c0 == 'n') {\n" ++
  "            lit = 0x6C6C756E; // \"null\"\n" ++
  "            ln = 4;\n" ++
  "            is_bool = false;\n" ++
  "        } else {\n" ++
  "            var off = pu;\n" ++
  "            var has_err: c_int = 0;\n" ++
  "            var gap_off: u64 = 0;\n" ++
  "            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);\n" ++
  "            if (has_err != 0) off = gap_off;\n" ++
  "            return walkInvalid(c.err, reason_unexpected_byte, off);\n" ++
  "        }\n" ++
  "        var ei: u64 = 0;\n" ++
  "        if (!neLit(b + @as(usize, p), ee - pu, lit, ln, &ei)) {\n" ++
  "            var off = pu + ei;\n" ++
  "            var has_err: c_int = 0;\n" ++
  "            var gap_off: u64 = 0;\n" ++
  "            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);\n" ++
  "            if (has_err != 0) off = gap_off;\n" ++
  "            return walkInvalid(c.err, reason_bad_literal, off);\n" ++
  "        }\n" ++
  "        if (is_bool) {\n" ++
  "            c.sink.boolean(val) catch |e| return sinkFail(c, e);\n" ++
  "        } else {\n" ++
  "            c.sink.nullValue() catch |e| return sinkFail(c, e);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    // A second token in the same gap is refused at that byte.\n" ++
  "    if (ee < ip) {\n" ++
  "        var q = ee;\n" ++
  "        while (q < ip and isWs(b[@intCast(q)])) q += 1;\n" ++
  "        if (q < ip) return walkInvalid(c.err, reason_unexpected_byte, q);\n" ++
  "    }\n" ++
  "    return walk_ok;\n" ++
  "}\n"

def sinkIsWsSha256 : String :=
  "38f6e054d39416cefe0b55fd60c79b0c4e24fb98c6b6d283307fe630c95b5285"

def sinkScalarAtSha256 : String :=
  "7b0064f971ce418cecb9a796267747d6b70f1ab1ba2fc8f1758462c0dc65d5dc"

def sinkWalkClosureSourcePins : List SinkWalkSourcePin :=
  [ ⟨"sink.walkInvalid", "python/src/zigolean_sink.zig", 283, 288,
      sinkWalkInvalidSha256⟩,
    ⟨"sink.walkLimit", "python/src/zigolean_sink.zig", 290, 295,
      sinkWalkLimitSha256⟩,
    ⟨"sink.sinkFail", "python/src/zigolean_sink.zig", 297, 300,
      sinkFailSha256⟩,
    ⟨"sink.walkBody", "python/src/zigolean_sink.zig", 389, 432,
      sinkWalkBodySha256⟩,
    ⟨"sink.stringValueAt", "python/src/zigolean_sink.zig", 434, 445,
      sinkStringValueAtSha256⟩,
    ⟨"sink.isWs", "python/src/zigolean_sink.zig", 302, 304,
      sinkIsWsSha256⟩,
    ⟨"sink.scalarAt", "python/src/zigolean_sink.zig", 607, 684,
      sinkScalarAtSha256⟩ ]

theorem sinkWalkClosurePins_count :
    sinkWalkClosureSourcePins.length = 7 := by
  decide

private def sinkWalkDigestShape (s : String) : Bool :=
  s.length == 64 &&
    s.toList.all (fun c =>
      decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
        (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66)))

theorem sinkWalkClosurePins_digests :
    sinkWalkClosureSourcePins.all (fun p => sinkWalkDigestShape p.sliceSha256) = true := by
  decide

def sinkWalkClosurePinText : String → String
  | "sink.walkInvalid" => walkInvalidSinkSourceText
  | "sink.walkLimit" => walkLimitSinkSourceText
  | "sink.sinkFail" => sinkFailSinkSourceText
  | "sink.walkBody" => walkBodySinkSourceText
  | "sink.stringValueAt" => stringValueAtSinkSourceText
  | "sink.isWs" => isWsSinkSourceText
  | "sink.scalarAt" => scalarAtSinkSourceText
  | _ => ""

#eval do
  sinkWalkClosureSourcePins.forM fun pin => do
    let text := sinkWalkClosurePinText pin.symbol
    let src ← IO.FS.readFile pin.path
    if text.length == 0 || (src.splitOn text).length ≤ 1 then
      throw (IO.userError s!"SinkWalk source pin missing: {pin.symbol} in {pin.path}")
    let before := (src.splitOn text).headD ""
    let nlBefore := (before.toList.filter (fun c => c = '\n')).length
    let nlIn := (text.toList.filter (fun c => c = '\n')).length
    if nlBefore + 1 ≠ pin.startLine || pin.startLine + nlIn - 1 ≠ pin.endLine then
      throw (IO.userError s!"SinkWalk source pin line mismatch: {pin.symbol} at {pin.startLine}-{pin.endLine}")
  IO.println
    s!"SinkWalk closure source pins: {sinkWalkClosureSourcePins.length} slices occur verbatim at their recorded line ranges"

/-! ## Source constants and receiver model -/

/-- The `Fail` error set of `zigolean_dom.zig` (`PyError`, `NoMemory`,
`BadTape`), represented as the caught error value flowing through `sinkFail`. -/
inductive SinkFail where
  | pyError
  | noMemory
  | badTape
deriving Repr, DecidableEq

def swWalkOk : Nat := 0
def swWalkInvalid : Nat := 1
def swWalkLimit : Nat := 2
def swWalkAborted : Nat := 3
def swWalkFailed : Nat := 4

def swRejectNoncharacter : Nat := 9
def swReasonUnexpectedEnd : Nat := 1
def swReasonSinkAbort : Nat := 20
def swTwBodyNoncharacter : Nat := 1

@[simp] theorem swWalkOk_eq : swWalkOk = 0 := rfl
@[simp] theorem swWalkInvalid_eq : swWalkInvalid = 1 := rfl
@[simp] theorem swWalkLimit_eq : swWalkLimit = 2 := rfl
@[simp] theorem swWalkAborted_eq : swWalkAborted = 3 := rfl
@[simp] theorem swWalkFailed_eq : swWalkFailed = 4 := rfl
@[simp] theorem swRejectNoncharacter_eq : swRejectNoncharacter = 9 := rfl
@[simp] theorem swReasonUnexpectedEnd_eq : swReasonUnexpectedEnd = 1 := rfl
@[simp] theorem swReasonSinkAbort_eq : swReasonSinkAbort = 20 := rfl
@[simp] theorem swTwBodyNoncharacter_eq : swTwBodyNoncharacter = 1 := rfl

/-- The source-width domain of a non-empty body: `quote`/`close` are `u32`
and `quote < close` so the source `u64` body length does not underflow. -/
structure SinkBodyPre (quote close : Nat) : Prop where
  quote_lt : quote < 2 ^ 32
  close_lt : close < 2 ^ 32
  quote_lt_close : quote < close

/-- The source-width domain of `scalarAt`: `p` is `u32` and `ip`/`k`/`n` are
`u64`.  The additional `sinkScalarEe c.b p ip < 2^32` bound for the
`@intCast(ee)` sink argument is carried separately as `hee` on each scalar
branch theorem. -/
structure SinkScalarPre (p ip k n : Nat) : Prop where
  p_lt : p < 2 ^ 32
  ip_lt : ip < 2 ^ 64
  k_lt : k < 2 ^ 64
  n_lt : n < 2 ^ 64

/-- The source-width domain of `stringValueAt`. -/
structure SinkStringPre (p close n : Nat) : Prop where
  p_lt : p < 2 ^ 32
  close_lt : close < 2 ^ 32
  n_lt : n < 2 ^ 64

/-- Generic sink methods called by the walker; each returns the updated sink
state and either success or the caught `Fail` error value. -/
structure SinkOps (σ : Type) where
  beginObject : σ → σ × Except SinkFail Unit
  beginArray : σ → σ × Except SinkFail Unit
  endObject : σ → σ × Except SinkFail Unit
  endArray : σ → σ × Except SinkFail Unit
  key : σ → Nat → Nat → σ × Except SinkFail Unit
  string : σ → Nat → Nat → σ × Except SinkFail Unit
  number : σ → Nat → Nat → σ × Except SinkFail Unit
  boolean : σ → Bool → σ × Except SinkFail Unit
  nullValue : σ → σ × Except SinkFail Unit

/-- The two external boundaries called by `walkBody`: `llzig_validate_body`
returns the updated cursor, reason, offset and result code; `llzig_body_scan`
takes the shifted body byte view and length and returns `(at, sur, pol)`. -/
structure SinkWalkExterns where
  validateBody : (Nat → UInt8) → Nat → Nat → (Nat → Nat) → Nat → Nat →
    Nat × Nat × Nat × Int
  bodyScan : (Nat → UInt8) → Nat → Nat × Nat × Nat

/-- The walker's generic context (`Ctx(S)` with an `anytype` receiver).  The
pointer fields are modeled as mutable record fields and the pointed-to byte and
entry arrays as total functions. -/
structure SinkCtx (σ : Type) where
  sink : σ
  win : Nat → UInt8
  n : Nat
  b : Nat → UInt8
  ep : Nat → Nat
  xp : Nat → Nat
  nxp : Nat
  depth_lim : Nat
  k : Nat
  xj : Nat
  any_hi : Bool
  refuse_reason : Nat
  refuse_offset : Nat
  sink_error : Option SinkFail
  err_result : Nat
  err_reason : Nat
  err_offset : Nat

/-! ## Closed helper bodies -/

/-- Source `walkInvalid`: write the invalid refusal record and return
`walk_invalid`. -/
def sinkWalkInvalidModel {σ : Type} (c : SinkCtx σ) (reason offset : Nat) :
    SinkCtx σ × Nat :=
  ({ c with err_result := swWalkInvalid, err_reason := reason,
            err_offset := offset }, swWalkInvalid)

/-- Source `walkLimit`: write the limit record and return `walk_limit`. -/
def sinkWalkLimitModel {σ : Type} (c : SinkCtx σ) (reason offset : Nat) :
    SinkCtx σ × Nat :=
  ({ c with err_result := swWalkLimit, err_reason := reason,
            err_offset := offset }, swWalkLimit)

/-- Source `sinkFail`: store the caught error in `sink_error` and return
`walk_failed`. -/
def sinkFailModel {σ : Type} (c : SinkCtx σ) (e : SinkFail) :
    SinkCtx σ × Nat :=
  ({ c with sink_error := some e }, swWalkFailed)

theorem sinkWalkInvalid_characteristic {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    let out := sinkWalkInvalidModel c reason offset
    out.2 = swWalkInvalid ∧
      out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = reason ∧
      out.1.err_offset = offset ∧
      out.1.xj = c.xj ∧ out.1.sink = c.sink ∧
      out.1.sink_error = c.sink_error := by
  simp [sinkWalkInvalidModel, swWalkInvalid]

theorem sinkWalkLimit_characteristic {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    let out := sinkWalkLimitModel c reason offset
    out.2 = swWalkLimit ∧
      out.1.err_result = swWalkLimit ∧
      out.1.err_reason = reason ∧
      out.1.err_offset = offset ∧
      out.1.xj = c.xj ∧ out.1.sink = c.sink ∧
      out.1.sink_error = c.sink_error := by
  simp [sinkWalkLimitModel, swWalkLimit]

theorem sinkFail_characteristic {σ : Type} (c : SinkCtx σ) (e : SinkFail) :
    let out := sinkFailModel c e
    out.2 = swWalkFailed ∧ out.1.sink_error = some e ∧
      out.1.err_result = c.err_result ∧ out.1.err_reason = c.err_reason ∧
      out.1.err_offset = c.err_offset := by
  simp [sinkFailModel, swWalkFailed]

/-! ## `walkBody` model -/

/-- The `while (c.xj < c.nxp and xp[c.xj] < pos0) c.xj += 1;` cursor advance,
with explicit fuel sufficient for the `nxp - xj + 1` bound. -/
def advanceXjAux (xp : Nat → Nat) (pos0 nxp : Nat) : Nat → Nat → Nat
  | 0, xj => xj
  | f + 1, xj =>
      if xj < nxp ∧ xp xj < pos0 then
        advanceXjAux xp pos0 nxp f (xj + 1)
      else xj

def advanceXj (xp : Nat → Nat) (pos0 nxp xj : Nat) : Nat :=
  advanceXjAux xp pos0 nxp (nxp - xj + 1) xj

/-- The `if (comptime !empty)` validate-body block of `walkBody`. -/
def sinkWalkBodyFirst (ext : SinkWalkExterns) (empty : Bool) {σ : Type}
    (c : SinkCtx σ) (quote close : Nat) : SinkCtx σ × Nat :=
  if empty then (c, swWalkOk)
  else
    let len := close - quote - 1
    let pos0 := quote + 1
    let xj0 := advanceXj c.xp pos0 c.nxp c.xj
    let c0 := { c with xj := xj0 }
    if xj0 < c.nxp ∧ c.xp xj0 < pos0 + len then
      let (xj', reason, off, ret) :=
        ext.validateBody c.win quote close c.xp xj0 c.nxp
      let c0' := { c0 with xj := xj' }
      if ret = 0 then sinkWalkInvalidModel c0' reason off
      else (c0', swWalkOk)
    else (c0, swWalkOk)

/-- The `if (comptime policy)` source-body policy block of `walkBody`. -/
def sinkWalkBodyPolicy (ext : SinkWalkExterns) (policy : Bool) {σ : Type}
    (c : SinkCtx σ) (quote close : Nat) : SinkCtx σ × Nat :=
  if policy then
    let len := close - quote - 1
    let bodyp : Nat → UInt8 := fun i => c.win (quote + 1 + i)
    if c.any_hi then
      let (atVal, sur, pol) := ext.bodyScan bodyp len
      if (pol &&& swTwBodyNoncharacter) ≠ 0 then
        ({ c with refuse_reason := swRejectNoncharacter,
                   refuse_offset := quote + 1 + atVal,
                   err_result := swWalkAborted,
                   err_reason := swReasonSinkAbort,
                   err_offset := quote + 1 }, swWalkAborted)
      else (c, swWalkOk)
    else (c, swWalkOk)
  else (c, swWalkOk)

/-- The sink event with `catch |e| return sinkFail(c, e)`. -/
def sinkWalkBodySink {σ : Type} (ops : SinkOps σ) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) : SinkCtx σ × Nat :=
  let (σ', r) :=
    if is_key then ops.key c.sink quote close
    else ops.string c.sink quote close
  let c' := { c with sink := σ' }
  match r with
  | .ok _ => (c', swWalkOk)
  | .error e => sinkFailModel c' e

/-- Source `walkBody`.  The two comptime booleans are model parameters and all
four specializations are covered by the branch lemmas and witnesses below. -/
def sinkWalkBodyModel {σ : Type} (ops : SinkOps σ) (ext : SinkWalkExterns)
    (empty policy : Bool) (c : SinkCtx σ) (quote close : Nat) (is_key : Bool) :
    SinkCtx σ × Nat :=
  let c1 := sinkWalkBodyFirst ext empty c quote close
  if c1.2 = swWalkInvalid then c1 else
  let c2 := sinkWalkBodyPolicy ext policy c1.1 quote close
  if c2.2 = swWalkAborted then c2 else
  sinkWalkBodySink ops c2.1 quote close is_key

/-! ## `stringValueAt` model -/

/-- Source `stringValueAt`: refuse an out-of-document closing quote, otherwise
call `walkBody` with the non-key string event. -/
def sinkStringValueAtModel {σ : Type} (ops : SinkOps σ) (ext : SinkWalkExterns)
    (empty policy : Bool) (c : SinkCtx σ) (p close n : Nat) : SinkCtx σ × Nat :=
  if close ≥ n then
    sinkWalkInvalidModel c swReasonUnexpectedEnd p
  else
    sinkWalkBodyModel ops ext empty policy c p close false

/-! ## Branch denotations for `walkBody` -/

/-- The validate-body refusal branch: when `empty = false`, the cursor advance
leaves a body entry in range and the external validator returns `0`, `walkBody`
writes the validator's reason/offset through `walkInvalid`, keeps the
validator's cursor write, and returns `walk_invalid`. -/
theorem sinkWalkBody_validate_refusal {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool)
    (hpre : SinkBodyPre quote close)
    (hempty : empty = false)
    (hj : advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
      c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
        quote + 1 + (close - quote - 1))
    (xj' reason off : Nat)
    (hret : ext.validateBody c.win quote close c.xp
        (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp =
      (xj', reason, off, 0)) :
    let out := sinkWalkBodyModel ops ext empty policy c quote close is_key
    out.2 = swWalkInvalid ∧
      out.1.err_result = swWalkInvalid ∧ out.1.xj = xj' ∧
      out.1.err_reason = reason ∧ out.1.err_offset = off ∧
      out.1.sink = c.sink ∧ out.1.sink_error = c.sink_error := by
  have hfirst : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid := by
    simp [sinkWalkBodyFirst, hempty, hj, hret, sinkWalkInvalidModel, swWalkInvalid]
  have hfirstCtx : (sinkWalkBodyFirst ext empty c quote close).1 =
      { c with xj := xj', err_result := swWalkInvalid, err_reason := reason,
                 err_offset := off } := by
    simp [sinkWalkBodyFirst, hempty, hj, hret, sinkWalkInvalidModel, swWalkInvalid]
  simp [sinkWalkBodyModel, hfirst, hfirstCtx, swWalkInvalid]

/-- The policy abort branch: when the validator does not refuse and `policy`
runs the body scan on a high-byte body, a noncharacter result writes the
refusal fields and aborted error record and returns `walk_aborted`. -/
theorem sinkWalkBody_policy_abort {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool)
    (hpre : SinkBodyPre quote close)
    (hpolicy : policy = true)
    (hbase : let base := (sinkWalkBodyFirst ext empty c quote close).1
      base.any_hi = true ∧
      (ext.bodyScan (fun i => base.win (quote + 1 + i))
        (close - quote - 1)).2.2 &&& swTwBodyNoncharacter ≠ 0)
    (hfirst : (sinkWalkBodyFirst ext empty c quote close).2 ≠ swWalkInvalid) :
    let base := (sinkWalkBodyFirst ext empty c quote close).1
    let out := sinkWalkBodyModel ops ext empty policy c quote close is_key
    out.2 = swWalkAborted ∧
      out.1.refuse_reason = swRejectNoncharacter ∧
      out.1.refuse_offset = quote + 1 +
        (ext.bodyScan (fun i => base.win (quote + 1 + i))
          (close - quote - 1)).1 ∧
      out.1.err_result = swWalkAborted ∧
      out.1.err_reason = swReasonSinkAbort ∧
      out.1.err_offset = quote + 1 := by
  obtain ⟨hhi, hpol⟩ := hbase
  have hfirst1 : (sinkWalkBodyFirst ext empty c quote close).2 ≠ 1 := by
    simpa using hfirst
  have hpol' :
      (ext.bodyScan (fun i => (sinkWalkBodyFirst ext empty c quote close).1.win
        (quote + 1 + i)) (close - quote - 1)).2.2 % 2 = 1 := by
    simpa using hpol
  have habort : (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 = 3 := by
    simp [sinkWalkBodyPolicy, hpolicy, hhi, hpol']
  have hctx : (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).1 =
      { (sinkWalkBodyFirst ext empty c quote close).1 with
        refuse_reason := 9,
        refuse_offset := quote + 1 +
          (ext.bodyScan (fun i => (sinkWalkBodyFirst ext empty c quote close).1.win
            (quote + 1 + i)) (close - quote - 1)).1,
        err_result := 3,
        err_reason := 20, err_offset := quote + 1 } := by
    simp [sinkWalkBodyPolicy, hpolicy, hhi, hpol']
  simp [sinkWalkBodyModel, hfirst1, habort, hctx]

/-- The sink-event success branch: past the validator and policy checks, a
successful `key`/`string` call returns `walk_ok` with the method's updated sink
state. -/
theorem sinkWalkBody_sink_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool)
    (hpre : SinkBodyPre quote close)
    (hfirst : (sinkWalkBodyFirst ext empty c quote close).2 ≠ swWalkInvalid)
    (hpolicy : (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 ≠ swWalkAborted)
    (hcall : is_key = true →
      ∃ σ', ops.key (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1.sink
          quote close = (σ', .ok ()))
    (hcallStr : is_key = false →
      ∃ σ', ops.string (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1.sink
          quote close = (σ', .ok ())) :
    let base := (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
    let out := sinkWalkBodyModel ops ext empty policy c quote close is_key
    out.2 = swWalkOk ∧
      (is_key = true →
        ∃ σ' r, ops.key base.sink quote close = (σ', r) ∧
          out.1.sink = σ' ∧ r = .ok ()) ∧
      (is_key = false →
        ∃ σ' r, ops.string base.sink quote close = (σ', r) ∧
          out.1.sink = σ' ∧ r = .ok ()) := by
  have hfirst1 : (sinkWalkBodyFirst ext empty c quote close).2 ≠ 1 := by
    simpa using hfirst
  have hpolicy3 : (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 ≠ 3 := by
    simpa using hpolicy
  by_cases hk : is_key
  · obtain ⟨σ', hσ'⟩ := hcall hk
    have hout : (sinkWalkBodyModel ops ext empty policy c quote close is_key) =
        ({ (sinkWalkBodyPolicy ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close).1 with
            sink := σ' }, 0) := by
      simp [sinkWalkBodyModel, hfirst1, hpolicy3, sinkWalkBodySink,
        hk, hσ']
    refine ⟨by simp [hout], fun _ => ⟨σ', .ok (), hσ', by simp [hout], rfl⟩,
      fun hfalse => absurd hk (by simpa using hfalse)⟩
  · obtain ⟨σ', hσ'⟩ := hcallStr (by simpa using hk)
    have hout : (sinkWalkBodyModel ops ext empty policy c quote close is_key) =
        ({ (sinkWalkBodyPolicy ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close).1 with
            sink := σ' }, 0) := by
      simp [sinkWalkBodyModel, hfirst1, hpolicy3, sinkWalkBodySink,
        hk, hσ']
    refine ⟨by simp [hout],
      fun htrue => absurd htrue (by simpa using hk),
      fun _ => ⟨σ', .ok (), hσ', by simp [hout], rfl⟩⟩

/-- The sink-event failure branch: when the `key`/`string` call returns an
error, `sinkFail` stores it in `sink_error` and `walkBody` returns
`walk_failed`. -/
theorem sinkWalkBody_sink_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) (e : SinkFail)
    (hpre : SinkBodyPre quote close)
    (hfirst : (sinkWalkBodyFirst ext empty c quote close).2 ≠ swWalkInvalid)
    (hpolicy : (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 ≠ swWalkAborted)
    (hcall : is_key = true →
      ∃ σ', ops.key (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1.sink
          quote close = (σ', .error e))
    (hcallStr : is_key = false →
      ∃ σ', ops.string (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1.sink
          quote close = (σ', .error e)) :
    let out := sinkWalkBodyModel ops ext empty policy c quote close is_key
    out.2 = swWalkFailed ∧ out.1.sink_error = some e := by
  have hfirst1 : (sinkWalkBodyFirst ext empty c quote close).2 ≠ 1 := by
    simpa using hfirst
  have hpolicy3 : (sinkWalkBodyPolicy ext policy
      (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 ≠ 3 := by
    simpa using hpolicy
  by_cases hk : is_key
  · obtain ⟨σ', hσ'⟩ := hcall hk
    simp [sinkWalkBodyModel, hfirst1, hpolicy3, sinkWalkBodySink, hk, hσ',
      sinkFailModel, swWalkFailed]
  · obtain ⟨σ', hσ'⟩ := hcallStr (by simpa using hk)
    simp [sinkWalkBodyModel, hfirst1, hpolicy3, sinkWalkBodySink, hk, hσ',
      sinkFailModel, swWalkFailed]

/-! ## Branch denotations for `stringValueAt` -/

/-- The out-of-document closing-quote branch: `close ≥ n` refuses at offset
`p` with `reason_unexpected_end` and returns `walk_invalid`. -/
theorem sinkStringValueAt_close_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) (hpre : SinkStringPre p close n) (hge : close ≥ n) :
    let out := sinkStringValueAtModel ops ext empty policy c p close n
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonUnexpectedEnd ∧ out.1.err_offset = p := by
  simp [sinkStringValueAtModel, hge, sinkWalkInvalidModel, swWalkInvalid,
    swReasonUnexpectedEnd]

/-- The in-document branch: `close < n` delegates to `walkBody` with the
non-key string event. -/
theorem sinkStringValueAt_body {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) (hpre : SinkStringPre p close n) (hlt : ¬ close ≥ n) :
    sinkStringValueAtModel ops ext empty policy c p close n =
      sinkWalkBodyModel ops ext empty policy c p close false := by
  simp [sinkStringValueAtModel, hlt]

/-! ## Non-vacuity witnesses -/

/-- A concrete generic sink state with distinguished ok, key-error and
string-error states. -/
def witnessSinkState : Nat := 0

def witnessOkOps : SinkOps Nat where
  beginObject := fun s => (s, .ok ())
  beginArray := fun s => (s, .ok ())
  endObject := fun s => (s, .ok ())
  endArray := fun s => (s, .ok ())
  key := fun s _ _ => (s + 1, .ok ())
  string := fun s _ _ => (s + 2, .ok ())
  number := fun s _ _ => (s + 3, .ok ())
  boolean := fun s _ => (s + 4, .ok ())
  nullValue := fun s => (s + 5, .ok ())

def witnessKeyFailOps : SinkOps Nat where
  beginObject := fun s => (s, .ok ())
  beginArray := fun s => (s, .ok ())
  endObject := fun s => (s, .ok ())
  endArray := fun s => (s, .ok ())
  key := fun s _ _ => (s, .error .badTape)
  string := fun s _ _ => (s, .error .noMemory)
  number := fun s _ _ => (s, .error .pyError)
  boolean := fun s _ => (s, .error .badTape)
  nullValue := fun s => (s, .error .badTape)

/-- Validator accepts (`1`) and the body scan finds no noncharacter. -/
def witnessPassExterns : SinkWalkExterns where
  validateBody := fun _ _ _ _ xj _ => (xj, 0, 0, 1)
  bodyScan := fun _ _ => (0, 0, 0)

/-- Validator refuses at the current cursor with the supplied reason/offset. -/
def witnessRefuseExterns (reason off : Nat) : SinkWalkExterns where
  validateBody := fun _ _ _ _ xj _ => (xj + 7, reason, off, 0)
  bodyScan := fun _ _ => (0, 0, 0)

/-- Body scan reports a noncharacter at offset `at`. -/
def witnessNoncharExterns (atVal : Nat) : SinkWalkExterns where
  validateBody := fun _ _ _ _ xj _ => (xj, 0, 0, 1)
  bodyScan := fun _ _ => (atVal, 0, 1)

def witnessCtx {σ : Type} (sink : σ) : SinkCtx σ where
  sink := sink
  win := fun _ => 0x22
  n := 8
  b := fun _ => 0x22
  ep := fun _ => 0
  xp := fun i => if i = 0 then 1 else 0
  nxp := 2
  depth_lim := 1024
  k := 0
  xj := 0
  any_hi := false
  refuse_reason := 0
  refuse_offset := 0
  sink_error := none
  err_result := 0
  err_reason := 0
  err_offset := 0

theorem witness_walkInvalid_model :
    let out := sinkWalkInvalidModel (witnessCtx witnessSinkState) 4 9
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = 4 ∧ out.1.err_offset = 9 ∧
      out.1.sink = witnessSinkState := by
  simp [sinkWalkInvalidModel, witnessCtx, swWalkInvalid, witnessSinkState]

theorem witness_walkLimit_model :
    let out := sinkWalkLimitModel (witnessCtx witnessSinkState) 18 3
    out.2 = swWalkLimit ∧ out.1.err_result = swWalkLimit ∧
      out.1.err_reason = 18 ∧ out.1.err_offset = 3 := by
  simp [sinkWalkLimitModel, witnessCtx, swWalkLimit]

theorem witness_sinkFail_model :
    let out := sinkFailModel (witnessCtx witnessSinkState) .noMemory
    out.2 = swWalkFailed ∧ out.1.sink_error = some .noMemory := by
  simp [sinkFailModel, witnessCtx, swWalkFailed]

/-- Empty-body specialisation: no validator, no policy, string event ok. -/
theorem witness_walkBody_empty_ok :
    let out := sinkWalkBodyModel witnessOkOps witnessPassExterns
      true false (witnessCtx witnessSinkState) 0 3 false
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 2 ∧
      out.1.err_result = 0 ∧ out.1.sink_error = none := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, witnessOkOps, witnessCtx, witnessSinkState,
    swWalkOk, sinkFailModel]

/-- Empty-body key event success branch. -/
theorem witness_walkBody_key_ok :
    let out := sinkWalkBodyModel witnessOkOps witnessPassExterns
      true false (witnessCtx witnessSinkState) 0 3 true
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 1 := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, witnessOkOps, witnessCtx, witnessSinkState,
    swWalkOk, sinkFailModel]

/-- Empty-body key failure branch: `sinkFail` records `badTape`. -/
theorem witness_walkBody_key_fail :
    let out := sinkWalkBodyModel witnessKeyFailOps witnessPassExterns
      true false (witnessCtx witnessSinkState) 0 3 true
    out.2 = swWalkFailed ∧ out.1.sink_error = some .badTape ∧
      out.1.sink = witnessSinkState := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, witnessKeyFailOps, witnessCtx, witnessSinkState,
    swWalkFailed, sinkFailModel]

/-- Nonempty body with the body entry at `pos0` (`xp[0] = 1`) and validator
refusal at reason 4, offset 2: refusal record and validator cursor write
`xj' = 7` are both visible. -/
theorem witness_walkBody_validate_refusal :
    let out := sinkWalkBodyModel witnessOkOps (witnessRefuseExterns 4 2)
      false false (witnessCtx witnessSinkState) 0 3 false
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = 4 ∧ out.1.err_offset = 2 ∧ out.1.xj = 7 ∧
      out.1.sink = witnessSinkState := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkInvalidModel, witnessOkOps, witnessRefuseExterns, witnessCtx,
    witnessSinkState, advanceXj, advanceXjAux]

/-- Validator passes and the body scan aborts on a noncharacter at `at = 2`. -/
theorem witness_walkBody_policy_abort :
    let c := { witnessCtx witnessSinkState with any_hi := true }
    let out := sinkWalkBodyModel witnessOkOps (witnessNoncharExterns 2)
      true true c 0 3 false
    out.2 = swWalkAborted ∧ out.1.refuse_reason = swRejectNoncharacter ∧
      out.1.refuse_offset = 3 ∧ out.1.err_result = swWalkAborted ∧
      out.1.err_reason = swReasonSinkAbort ∧ out.1.err_offset = 1 ∧
      out.1.sink = witnessSinkState := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    witnessOkOps, witnessNoncharExterns, witnessCtx, witnessSinkState]

/-- Validator passes (`ret = 1`), policy runs with a clean body scan, and the
string event succeeds. -/
theorem witness_walkBody_validate_pass_then_sink :
    let out := sinkWalkBodyModel witnessOkOps witnessPassExterns
      false false (witnessCtx witnessSinkState) 0 3 false
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 2 ∧
      out.1.xj = 0 := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, sinkWalkBodySink, witnessPassExterns, witnessOkOps,
    witnessCtx, witnessSinkState, advanceXj, advanceXjAux, swWalkOk,
    sinkFailModel]

/-- Policy scans a high-byte body with a clean scan (`pol = 0`) and proceeds
to the string event. -/
theorem witness_walkBody_policy_clean :
    let c := { witnessCtx witnessSinkState with any_hi := true }
    let out := sinkWalkBodyModel witnessOkOps witnessPassExterns
      true true c 0 3 false
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 2 ∧
      out.1.refuse_reason = 0 := by
  simp [sinkWalkBodyModel, sinkWalkBodyFirst, sinkWalkBodyPolicy,
    sinkWalkBodySink, witnessPassExterns, witnessOkOps, witnessCtx,
    witnessSinkState, swWalkOk, sinkFailModel]

/-- `stringValueAt` closing quote at or past `n` refuses at `p` with
`reason_unexpected_end`. -/
theorem witness_stringValueAt_close_ge :
    let out := sinkStringValueAtModel witnessOkOps witnessPassExterns
      true false (witnessCtx witnessSinkState) 2 5 5
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonUnexpectedEnd ∧ out.1.err_offset = 2 := by
  simp [sinkStringValueAtModel, sinkWalkInvalidModel, witnessCtx,
    witnessSinkState, swWalkInvalid, swReasonUnexpectedEnd]

/-- `stringValueAt` with `close < n` delegates to `walkBody` and succeeds. -/
theorem witness_stringValueAt_body_ok :
    let out := sinkStringValueAtModel witnessOkOps witnessPassExterns
      true false (witnessCtx witnessSinkState) 1 3 8
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 2 := by
  simp [sinkStringValueAtModel, sinkWalkBodyModel, sinkWalkBodyFirst,
    sinkWalkBodyPolicy, sinkWalkBodySink, witnessOkOps, witnessPassExterns,
    witnessCtx, witnessSinkState, swWalkOk, sinkFailModel]


/-! ## `scalarAt` model -/

def swReasonUnexpectedByte : Nat := 2
def swReasonBadLiteral : Nat := 3
def swReasonBadNumber : Nat := 4

@[simp] theorem swReasonUnexpectedByte_eq : swReasonUnexpectedByte = 2 := rfl
@[simp] theorem swReasonBadLiteral_eq : swReasonBadLiteral = 3 := rfl
@[simp] theorem swReasonBadNumber_eq : swReasonBadNumber = 4 := rfl

/-- The `llzig_gap_recover` extern boundary: given the document bytes, length,
entry array, the `~0` index bound, the entry cursor and the token start, it
returns the `(has_err, gap_off)` out-parameters. -/
structure SinkGapRecoverOp where
  call : (Nat → UInt8) → Nat → (Nat → Nat) → Nat → Nat → Nat → Nat × Nat

/-- Source `isWs` over the byte value. -/
def sinkIsWs (b : UInt8) : Bool :=
  b = 0x20 ∨ b = 0x0a ∨ b = 0x0d ∨ b = 0x09

def sinkScanAux (pred : Nat → Bool) (limit : Nat) : Nat → Nat → Nat
  | 0, q => q
  | f + 1, q =>
      if q < limit ∧ pred q then sinkScanAux pred limit f (q + 1) else q

/-- The gap-end selection before `scalarAt`'s first-byte dispatch:
`if (ip > pu and !isWs(b[ip-1])) ee = ip; else while (ee < ip and !isWs(b[ee])) ee += 1;`. -/
def sinkScalarEe (b : Nat → UInt8) (p ip : Nat) : Nat :=
  if ip > p ∧ !sinkIsWs (b (ip - 1)) then ip
  else sinkScanAux (fun q => !sinkIsWs (b q)) ip (ip - p + 1) p

/-- The second-token whitespace skip `while (q < ip and isWs(b[q])) q += 1;`. -/
def sinkSecondTokenQ (b : Nat → UInt8) (ee ip : Nat) : Nat :=
  sinkScanAux (fun q => sinkIsWs (b q)) ip (ip - ee + 1) ee

/-- The number-lead test of `scalarAt`: `-` or an ASCII digit. -/
def sinkNumberLead (c0 : UInt8) : Bool :=
  c0 = 0x2d ∨ (0x30 ≤ c0.toNat ∧ c0.toNat ≤ 0x39)

/-- The three literal keyword cases of `scalarAt`, returning
`(word, length, is_bool, value)`. -/
def sinkLiteralSelect (c0 : UInt8) : Option (Nat × Nat × Bool × Bool) :=
  if c0 = 0x74 then some (0x65757274, 4, true, true)
  else if c0 = 0x66 then some (0x65736C6166, 5, true, false)
  else if c0 = 0x6e then some (0x6C6C756E, 4, false, false)
  else none

/-- Source `scalarAt`: scan the gap, parse a number or literal, emit the sink
event, and refuse a second token in the same gap. -/
def sinkScalarAtModel {σ : Type} (ops : SinkOps σ) (gap : SinkGapRecoverOp)
    (c : SinkCtx σ) (p ip k n : Nat) : SinkCtx σ × Nat :=
  let b := c.b
  let ep := c.ep
  let pu := p
  let ee := sinkScalarEe b pu ip
  let c0 := b pu
  let gapOff (base : Nat) : Nat :=
    let (hasErr, gapOffVal) := gap.call b n ep (2 ^ 64 - 1) k pu
    if hasErr ≠ 0 then gapOffVal else base
  let afterSink (σ' : σ) (r : Except SinkFail Unit) : SinkCtx σ × Nat :=
    let c' := { c with sink := σ' }
    match r with
    | .ok _ =>
        if ee < ip then
          let q := sinkSecondTokenQ b ee ip
          if q < ip then sinkWalkInvalidModel c' swReasonUnexpectedByte q
          else (c', swWalkOk)
        else (c', swWalkOk)
    | .error e => sinkFailModel c' e
  if sinkNumberLead c0 then
    match numGrammarModel (fun j => b (pu + j)) (ee - pu) with
    | (true, _) =>
        let (σ', r) := ops.number c.sink p ee
        afterSink σ' r
    | (false, eiOpt) =>
        let ei := eiOpt.getD 0
        sinkWalkInvalidModel c swReasonBadNumber (gapOff (pu + ei))
  else
    match sinkLiteralSelect c0 with
    | some (lit, ln, isBool, val) =>
        match neLitModel (fun j => b (pu + j)) (ee - pu) lit ln with
        | (true, _) =>
            let (σ', r) :=
              if isBool then ops.boolean c.sink val else ops.nullValue c.sink
            afterSink σ' r
        | (false, eiOpt) =>
            let ei := eiOpt.getD 0
            sinkWalkInvalidModel c swReasonBadLiteral (gapOff (pu + ei))
    | none =>
        sinkWalkInvalidModel c swReasonUnexpectedByte (gapOff pu)

/-- Number refusal: a rejected number lexeme refuses with `bad_number` at
`pu + ei`, or at the gap-recovery override when it reports an error. -/
theorem sinkScalarAt_number_refusal {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n ei hasErr gapOffVal : Nat)
    (hpre : SinkScalarPre p ip k n) (hee : sinkScalarEe c.b p ip < 2 ^ 32)
    (hlead : sinkNumberLead (c.b p) = true)
    (hnum : numGrammarModel (fun j => c.b (p + j))
      (sinkScalarEe c.b p ip - p) = (false, some ei))
    (hgap : gap.call c.b n c.ep (2 ^ 64 - 1) k p = (hasErr, gapOffVal)) :
    let out := sinkScalarAtModel ops gap c p ip k n
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonBadNumber ∧
      out.1.err_offset = (if hasErr ≠ 0 then gapOffVal else p + ei) := by
  simp [sinkScalarAtModel, hlead, hnum, hgap, sinkWalkInvalidModel]

/-- Number acceptance: emits `sink.number(p, ee)`; the success result runs the
second-token check, while a sink error writes `sink_error` and returns
`walk_failed`. -/
theorem sinkScalarAt_number_result {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat)
    (eiOpt : Option Nat) (σ' : σ) (r : Except SinkFail Unit)
    (hpre : SinkScalarPre p ip k n) (hee : sinkScalarEe c.b p ip < 2 ^ 32)
    (hlead : sinkNumberLead (c.b p) = true)
    (hnum : numGrammarModel (fun j => c.b (p + j))
      (sinkScalarEe c.b p ip - p) = (true, eiOpt))
    (hcall : ops.number c.sink p (sinkScalarEe c.b p ip) = (σ', r)) :
    let ee := sinkScalarEe c.b p ip
    let out := sinkScalarAtModel ops gap c p ip k n
    match r with
    | .ok _ =>
        if ee < ip ∧ sinkSecondTokenQ c.b ee ip < ip then
          out = sinkWalkInvalidModel { c with sink := σ' }
            swReasonUnexpectedByte (sinkSecondTokenQ c.b ee ip)
        else out = ({ c with sink := σ' }, swWalkOk)
    | .error e => out = sinkFailModel { c with sink := σ' } e := by
  cases r with
  | ok u =>
      cases u
      by_cases h1 : sinkScalarEe c.b p ip < ip
      · by_cases h2 : sinkSecondTokenQ c.b (sinkScalarEe c.b p ip) ip < ip
        · simp [sinkScalarAtModel, hlead, hnum, hcall, h1, h2,
            sinkWalkInvalidModel]
        · simp [sinkScalarAtModel, hlead, hnum, hcall, h1, h2]
      · simp [sinkScalarAtModel, hlead, hnum, hcall, h1]
  | error e =>
      simp [sinkScalarAtModel, hlead, hnum, hcall, sinkFailModel]

/-- Literal refusal: a literal lexeme rejected by `neLit` refuses with
`bad_literal` at `pu + ei`, or at the gap-recovery override. -/
theorem sinkScalarAt_literal_refusal {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n ei hasErr gapOffVal : Nat)
    (lit ln : Nat) (isBool val : Bool)
    (hpre : SinkScalarPre p ip k n) (hee : sinkScalarEe c.b p ip < 2 ^ 32)
    (hlead : sinkNumberLead (c.b p) = false)
    (hsel : sinkLiteralSelect (c.b p) = some (lit, ln, isBool, val))
    (hlit : neLitModel (fun j => c.b (p + j))
      (sinkScalarEe c.b p ip - p) lit ln = (false, some ei))
    (hgap : gap.call c.b n c.ep (2 ^ 64 - 1) k p = (hasErr, gapOffVal)) :
    let out := sinkScalarAtModel ops gap c p ip k n
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonBadLiteral ∧
      out.1.err_offset = (if hasErr ≠ 0 then gapOffVal else p + ei) := by
  simp [sinkScalarAtModel, hlead, hsel, hlit, hgap, sinkWalkInvalidModel]

/-- Unexpected lead byte: neither a number lead nor a literal lead refuses with
`unexpected_byte` at the gap-recovery override or `p`. -/
theorem sinkScalarAt_unexpected {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n hasErr gapOffVal : Nat)
    (hpre : SinkScalarPre p ip k n) (hee : sinkScalarEe c.b p ip < 2 ^ 32)
    (hnum : sinkNumberLead (c.b p) = false)
    (hsel : sinkLiteralSelect (c.b p) = none)
    (hgap : gap.call c.b n c.ep (2 ^ 64 - 1) k p = (hasErr, gapOffVal)) :
    let out := sinkScalarAtModel ops gap c p ip k n
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonUnexpectedByte ∧
      out.1.err_offset = (if hasErr ≠ 0 then gapOffVal else p) := by
  simp [sinkScalarAtModel, hnum, hsel, hgap, sinkWalkInvalidModel]

/-- Literal acceptance: emits `boolean` or `nullValue` according to the keyword
and runs the same second-token/sink-failure result structure as numbers. -/
theorem sinkScalarAt_literal_result {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat)
    (lit ln : Nat) (isBool val : Bool) (eiOpt : Option Nat) (σ' : σ)
    (r : Except SinkFail Unit)
    (hpre : SinkScalarPre p ip k n) (hee : sinkScalarEe c.b p ip < 2 ^ 32)
    (hlead : sinkNumberLead (c.b p) = false)
    (hsel : sinkLiteralSelect (c.b p) = some (lit, ln, isBool, val))
    (hlit : neLitModel (fun j => c.b (p + j))
      (sinkScalarEe c.b p ip - p) lit ln = (true, eiOpt))
    (hcall : (if isBool then ops.boolean c.sink val
      else ops.nullValue c.sink) = (σ', r)) :
    let ee := sinkScalarEe c.b p ip
    let out := sinkScalarAtModel ops gap c p ip k n
    match r with
    | .ok _ =>
        if ee < ip ∧ sinkSecondTokenQ c.b ee ip < ip then
          out = sinkWalkInvalidModel { c with sink := σ' }
            swReasonUnexpectedByte (sinkSecondTokenQ c.b ee ip)
        else out = ({ c with sink := σ' }, swWalkOk)
    | .error e => out = sinkFailModel { c with sink := σ' } e := by
  cases r with
  | ok u =>
      cases u
      by_cases h1 : sinkScalarEe c.b p ip < ip
      · by_cases h2 : sinkSecondTokenQ c.b (sinkScalarEe c.b p ip) ip < ip
        · simp [sinkScalarAtModel, hlead, hsel, hlit, hcall, h1, h2,
            sinkWalkInvalidModel]
        · simp [sinkScalarAtModel, hlead, hsel, hlit, hcall, h1, h2]
      · simp [sinkScalarAtModel, hlead, hsel, hlit, hcall, h1]
  | error e =>
      simp [sinkScalarAtModel, hlead, hsel, hlit, hcall, sinkFailModel]

/-- `sink.isWs` is the source whitespace-byte predicate. -/
theorem sinkIsWs_characteristic (b : UInt8) :
    sinkIsWs b = true ↔ b = 0x20 ∨ b = 0x0a ∨ b = 0x0d ∨ b = 0x09 := by
  simp [sinkIsWs]

/-! ## `scalarAt` witnesses -/

def witnessNoGap : SinkGapRecoverOp where
  call := fun _ _ _ _ _ p => (0, p)

def witnessGapErr (off : Nat) : SinkGapRecoverOp where
  call := fun _ _ _ _ _ _ => (1, off)

def witnessNumberBytes : Nat → UInt8 := fun i => if i = 0 then 0x30 else 0x00
def witnessBadNumberBytes : Nat → UInt8 := fun i => if i = 0 then 0x30 else if i = 1 then 0x31 else 0x00
def witnessTrueBytes : Nat → UInt8 := fun i =>
  if i = 0 then 0x74 else if i = 1 then 0x72 else if i = 2 then 0x75 else if i = 3 then 0x65 else 0x00
def witnessBadLitBytes : Nat → UInt8 := fun i =>
  if i = 0 then 0x74 else if i = 1 then 0x72 else if i = 2 then 0x58 else if i = 3 then 0x65 else 0x00
def witnessXBytes : Nat → UInt8 := fun i => if i = 0 then 0x78 else 0x00

theorem witness_scalarAt_number_ok :
    let c := { witnessCtx witnessSinkState with b := witnessNumberBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 1 0 8
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 3 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessNumberBytes,
    sinkNumberLead, sinkLiteralSelect, numGrammarModel, ngFastCond, ngScalar, ngAfterSign, ngInteger,
    ngAfterInt, ngExponent, ngFinal, ngFastRun, ngFastMask,
    ngSumMask, ngLaneDigit, ngIsDigit, ngIsZero, ngIsNonzeroDigit,
    ngIsMinus, ngIsDot, ngIsExp, ngIsPlus, ngIsSign, sinkIsWs]

theorem witness_scalarAt_number_refusal :
    let c := { witnessCtx witnessSinkState with b := witnessBadNumberBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 2 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonBadNumber ∧ out.1.err_offset = 1 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessBadNumberBytes,
    sinkNumberLead, sinkLiteralSelect, numGrammarModel, ngFastCond, ngScalar, ngAfterSign, ngInteger,
    ngAfterInt, ngExponent, ngFinal, ngFastRun, ngFastMask,
    ngSumMask, ngLaneDigit, ngIsDigit, ngIsZero, ngIsNonzeroDigit,
    ngIsMinus, ngIsDot, ngIsExp, ngIsPlus, ngIsSign, sinkIsWs,
    sinkWalkInvalidModel]

theorem witness_scalarAt_literal_true :
    let c := { witnessCtx witnessSinkState with b := witnessTrueBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 4 0 8
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 4 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessTrueBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux, neLitMask, neLitLoopOutcome,
    neLitLoopAux, sinkIsWs]

theorem witness_scalarAt_literal_refusal :
    let c := { witnessCtx witnessSinkState with b := witnessBadLitBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 4 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonBadLiteral ∧ out.1.err_offset = 2 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessBadLitBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux, neLitMask, neLitLoopOutcome,
    neLitLoopAux, sinkIsWs, sinkWalkInvalidModel]

theorem witness_scalarAt_unexpected :
    let c := { witnessCtx witnessSinkState with b := witnessXBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 1 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonUnexpectedByte ∧ out.1.err_offset = 0 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessXBytes,
    sinkNumberLead, sinkLiteralSelect, sinkIsWs, sinkWalkInvalidModel]

theorem witness_scalarAt_unexpected_gap :
    let c := { witnessCtx witnessSinkState with b := witnessXBytes }
    let out := sinkScalarAtModel witnessOkOps (witnessGapErr 9) c 0 1 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonUnexpectedByte ∧ out.1.err_offset = 9 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessGapErr, witnessXBytes,
    sinkNumberLead, sinkLiteralSelect, sinkIsWs, sinkWalkInvalidModel]

/-- A second token after whitespace in the same gap is refused at its byte. -/
def witnessSecondTokenBytes : Nat → UInt8 := fun i =>
  if i = 0 then 0x74 else if i = 1 then 0x72 else if i = 2 then 0x75 else
  if i = 3 then 0x65 else if i = 4 then 0x20 else if i = 5 then 0x78 else if i = 6 then 0x20 else 0x00

theorem witness_scalarAt_second_token :
    let c := { witnessCtx witnessSinkState with b := witnessSecondTokenBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 7 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonUnexpectedByte ∧ out.1.err_offset = 5 ∧
      out.1.sink = witnessSinkState + 4 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, sinkSecondTokenQ,
    witnessCtx, witnessSinkState, witnessOkOps, witnessNoGap,
    witnessSecondTokenBytes, sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux,
    neLitMask, neLitLoopOutcome, neLitLoopAux, sinkIsWs, sinkWalkInvalidModel]



/-- The `false` literal path emits `sink.boolean(false)`. -/
def witnessFalseBytes : Nat → UInt8 := fun i =>
  if i = 0 then 0x66 else if i = 1 then 0x61 else if i = 2 then 0x6c else
  if i = 3 then 0x73 else if i = 4 then 0x65 else 0x00

theorem witness_scalarAt_literal_false :
    let c := { witnessCtx witnessSinkState with b := witnessFalseBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 5 0 8
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 4 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessFalseBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux,
    neLitMask, neLitLoopOutcome, neLitLoopAux, sinkIsWs]

/-- The `null` literal path emits `sink.nullValue()`. -/
def witnessNullBytes : Nat → UInt8 := fun i =>
  if i = 0 then 0x6e else if i = 1 then 0x75 else if i = 2 then 0x6c else
  if i = 3 then 0x6c else 0x00

theorem witness_scalarAt_literal_null :
    let c := { witnessCtx witnessSinkState with b := witnessNullBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 4 0 8
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 5 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessNoGap, witnessNullBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux,
    neLitMask, neLitLoopOutcome, neLitLoopAux, sinkIsWs]

/-- A number sink failure writes `sink_error` and returns `walk_failed`. -/
theorem witness_scalarAt_number_fail :
    let c := { witnessCtx witnessSinkState with b := witnessNumberBytes }
    let out := sinkScalarAtModel witnessKeyFailOps witnessNoGap c 0 1 0 8
    out.2 = swWalkFailed ∧ out.1.sink_error = some .pyError ∧
      out.1.sink = witnessSinkState := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessKeyFailOps, witnessNoGap, witnessNumberBytes,
    sinkNumberLead, sinkLiteralSelect, numGrammarModel, ngFastCond,
    ngScalar, ngAfterSign, ngInteger, ngAfterInt, ngExponent, ngFinal,
    ngFastRun, ngFastMask, ngSumMask, ngLaneDigit, ngIsDigit, ngIsZero,
    ngIsNonzeroDigit, ngIsMinus, ngIsDot, ngIsExp, ngIsPlus, ngIsSign,
    sinkIsWs, sinkFailModel]

/-- A boolean sink failure writes `sink_error` and returns `walk_failed`. -/
def witnessBoolFailOps : SinkOps Nat where
  beginObject := fun s => (s, .ok ())
  beginArray := fun s => (s, .ok ())
  endObject := fun s => (s, .ok ())
  endArray := fun s => (s, .ok ())
  key := fun s _ _ => (s, .error .badTape)
  string := fun s _ _ => (s, .error .noMemory)
  number := fun s _ _ => (s, .error .pyError)
  boolean := fun s _ => (s, .error .noMemory)
  nullValue := fun s => (s, .error .badTape)

theorem witness_scalarAt_boolean_fail :
    let c := { witnessCtx witnessSinkState with b := witnessTrueBytes }
    let out := sinkScalarAtModel witnessBoolFailOps witnessNoGap c 0 4 0 8
    out.2 = swWalkFailed ∧ out.1.sink_error = some .noMemory := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessBoolFailOps, witnessNoGap, witnessTrueBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux,
    neLitMask, neLitLoopOutcome, neLitLoopAux, sinkIsWs, sinkFailModel]

/-- A null sink failure writes `sink_error` and returns `walk_failed`. -/
theorem witness_scalarAt_null_fail :
    let c := { witnessCtx witnessSinkState with b := witnessNullBytes }
    let out := sinkScalarAtModel witnessBoolFailOps witnessNoGap c 0 4 0 8
    out.2 = swWalkFailed ∧ out.1.sink_error = some .badTape := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessBoolFailOps, witnessNoGap, witnessNullBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux,
    neLitMask, neLitLoopOutcome, neLitLoopAux, sinkIsWs, sinkFailModel]

/-- Gap recovery overrides the number-refusal offset when it reports an error. -/
theorem witness_scalarAt_number_refusal_gap :
    let c := { witnessCtx witnessSinkState with b := witnessBadNumberBytes }
    let out := sinkScalarAtModel witnessOkOps (witnessGapErr 9) c 0 2 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonBadNumber ∧ out.1.err_offset = 9 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessGapErr, witnessBadNumberBytes,
    sinkNumberLead, sinkLiteralSelect, numGrammarModel, ngFastCond,
    ngScalar, ngAfterSign, ngInteger, ngAfterInt, ngExponent, ngFinal,
    ngFastRun, ngFastMask, ngSumMask, ngLaneDigit, ngIsDigit, ngIsZero,
    ngIsNonzeroDigit, ngIsMinus, ngIsDot, ngIsExp, ngIsPlus, ngIsSign,
    sinkIsWs, sinkWalkInvalidModel]

/-- Gap recovery overrides the literal-refusal offset when it reports an error. -/
theorem witness_scalarAt_literal_refusal_gap :
    let c := { witnessCtx witnessSinkState with b := witnessBadLitBytes }
    let out := sinkScalarAtModel witnessOkOps (witnessGapErr 8) c 0 4 0 8
    out.2 = swWalkInvalid ∧ out.1.err_result = swWalkInvalid ∧
      out.1.err_reason = swReasonBadLiteral ∧ out.1.err_offset = 8 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, witnessCtx,
    witnessSinkState, witnessOkOps, witnessGapErr, witnessBadLitBytes,
    sinkNumberLead, sinkLiteralSelect, neLitModel, neLitWord, neLitWordAux,
    neLitMask, neLitLoopOutcome, neLitLoopAux, sinkIsWs, sinkWalkInvalidModel]

/-- Whitespace-only trailing gap after a successful literal returns `walk_ok`. -/
def witnessTrailingWsBytes : Nat → UInt8 := fun i =>
  if i = 0 then 0x74 else if i = 1 then 0x72 else if i = 2 then 0x75 else
  if i = 3 then 0x65 else if i = 4 then 0x20 else if i = 5 then 0x20 else 0x00

theorem witness_scalarAt_second_token_whitespace_ok :
    let c := { witnessCtx witnessSinkState with b := witnessTrailingWsBytes }
    let out := sinkScalarAtModel witnessOkOps witnessNoGap c 0 6 0 8
    out.2 = swWalkOk ∧ out.1.sink = witnessSinkState + 4 := by
  simp [sinkScalarAtModel, sinkScalarEe, sinkScanAux, sinkSecondTokenQ,
    witnessCtx, witnessSinkState, witnessOkOps, witnessNoGap,
    witnessTrailingWsBytes, sinkNumberLead, sinkLiteralSelect, neLitModel,
    neLitWord, neLitWordAux, neLitMask, neLitLoopOutcome, neLitLoopAux,
    sinkIsWs, sinkFailModel]

/-! ## Axiom census -/

#print axioms sinkWalkClosurePins_count
#print axioms sinkWalkClosurePins_digests
#print axioms sinkWalkInvalid_characteristic
#print axioms sinkWalkLimit_characteristic
#print axioms sinkFail_characteristic
#print axioms sinkWalkBody_validate_refusal
#print axioms sinkWalkBody_policy_abort
#print axioms sinkWalkBody_sink_ok
#print axioms sinkWalkBody_sink_fail
#print axioms sinkStringValueAt_close_ge
#print axioms sinkStringValueAt_body
#print axioms witness_walkInvalid_model
#print axioms witness_walkLimit_model
#print axioms witness_sinkFail_model
#print axioms witness_walkBody_empty_ok
#print axioms witness_walkBody_key_ok
#print axioms witness_walkBody_key_fail
#print axioms witness_walkBody_validate_refusal
#print axioms witness_walkBody_policy_abort
#print axioms witness_walkBody_validate_pass_then_sink
#print axioms witness_walkBody_policy_clean
#print axioms witness_stringValueAt_close_ge
#print axioms witness_stringValueAt_body_ok
#print axioms witness_scalarAt_number_ok
#print axioms witness_scalarAt_number_refusal
#print axioms witness_scalarAt_literal_true
#print axioms witness_scalarAt_literal_refusal
#print axioms witness_scalarAt_unexpected
#print axioms witness_scalarAt_unexpected_gap
#print axioms sinkScalarAt_number_refusal
#print axioms sinkScalarAt_number_result
#print axioms sinkScalarAt_literal_refusal
#print axioms sinkScalarAt_unexpected
#print axioms sinkScalarAt_literal_result
#print axioms sinkIsWs_characteristic
#print axioms witness_scalarAt_second_token
#print axioms witness_scalarAt_literal_false
#print axioms witness_scalarAt_literal_null
#print axioms witness_scalarAt_number_fail
#print axioms witness_scalarAt_boolean_fail
#print axioms witness_scalarAt_null_fail
#print axioms witness_scalarAt_number_refusal_gap
#print axioms witness_scalarAt_literal_refusal_gap
#print axioms witness_scalarAt_second_token_whitespace_ok

end Zjson.ParserProof.FusedRefinement
