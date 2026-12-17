/-
# Parser phase inventory

The parser phases of `kernel/json/zig/walk.zig` at Lean-LLVM `89250da`, the
externs they call, the recorded call sites, and the support declarations. Every
span is an inclusive line range in the pinned file; the pinned file is
authoritative.

This module records data only. The per-phase contracts live in `Phases.lean`;
the one stated theorem is `PhaseContract.realized_seq` in `Compose.lean`.
-/

namespace Zjson.ParserProof.Core

/-! ## Line spans -/

/-- A source span in the pinned file: 1-based line numbers, inclusive at both
ends. It is a line range, not a byte-offset `Zjson.Core.Span`. -/
structure LineSpan where
  start : Nat
  stop  : Nat
deriving Repr, DecidableEq, Inhabited

/-- A line span is well formed when its start line does not exceed its stop
line. -/
def LineSpan.wf (s : LineSpan) : Bool := decide (s.start ≤ s.stop)

/-! ## Pin constants -/

/-- The Lean-LLVM commit whose `kernel/json/zig/walk.zig` is inventoried. -/
def pinCommit : String := "89250da2e85080b0c4aaa4a8da87fc96863eea6c"

/-- The pinned walk source, relative to the Lean-LLVM checkout. -/
def pinWalkPath : String := "kernel/json/zig/walk.zig"

/-- The pinned walk source's sha256 (`source-verification/SHA256SUMS`). -/
def pinWalkSha256 : String :=
  "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845"

/-- The sha256 of the pinned `pushRec` body, lines 425-428. -/
def pinPushRecSha256 : String :=
  "314555796ce2a3d5cc076d91bd88e3c12be93687cbf16be6be52e8255b079055"

/-! ## Configuration and identifiers -/

/-- The five `Config` booleans (`walk.zig:179-185`). -/
structure WalkConfig where
  validateOnly : Bool
  empty : Bool
  policy : Bool
  paddedBase : Bool
  fastNum : Bool
deriving Repr, DecidableEq

/-- The inventoried parser functions, in source order above `pushRec`. -/
inductive PhaseId where
  | isWs
  | walkInvalid
  | walkLimit
  | numGrammar
  | neLit
  | walkBody
  | parseValueAt
  | valueAtToken
  | stringValueAt
  | objectLoop
  | arrayLoop
  | scalarAt
  | walk
  | walkNopol
  | walkPol
deriving Repr, DecidableEq

/-- The role a phase plays in the walk. -/
inductive PhaseKind where
  | helper
  | error
  | number
  | literal
  | body
  | dispatch
  | container
  | scalar
  | entry
deriving Repr, DecidableEq

/-! ## Inventory records -/

/-- One parser phase: its pinned name and span, and the interface facts the
contracts in `Phases.lean` state over. -/
structure PhaseDecl where
  id : PhaseId
  name : String
  span : LineSpan
  kind : PhaseKind
  inputs : String
  tapeCount : String
  accept : String
  reject : String
  errors : String
  untouched : String
deriving Repr, DecidableEq

/-- One `extern fn` declaration. `args` pairs each argument name with its Zig
type; `definition` is the function's C definition site. -/
structure ExternDecl where
  name : String
  span : LineSpan
  resultType : String
  args : List (String × String)
  definition : String
  contract : String
deriving Repr, DecidableEq

/-- One recorded call: the pinned line, the calling phase, the callee. -/
structure CallSite where
  line : Nat
  caller : String
  callee : String
deriving Repr, DecidableEq

/-- A support declaration the walk relies on but that is not a phase. -/
structure SupportDecl where
  name : String
  span : LineSpan
  summary : String
deriving Repr, DecidableEq

/-- A record-emission site. `callSites` lists the pinned lines that call it. -/
structure EmitSite where
  name : String
  span : LineSpan
  callSites : List Nat
  note : String
deriving Repr, DecidableEq

/-! ## Tape tags, result codes, reasons, and limits -/

/-- `TapePacked.enc`'s kind for an open array (`walk.zig:71`). -/
def TAG_OPEN_ARRAY : Nat := 0
/-- The close-array kind. -/
def TAG_CLOSE_ARRAY : Nat := 1
/-- The open-object kind. -/
def TAG_OPEN_OBJECT : Nat := 2
/-- The close-object kind. -/
def TAG_CLOSE_OBJECT : Nat := 3
/-- The comma kind. -/
def TAG_COMMA : Nat := 4
/-- The colon kind. -/
def TAG_COLON : Nat := 5
/-- The null kind. -/
def TAG_NULL : Nat := 6
/-- The true kind. -/
def TAG_TRUE : Nat := 7
/-- The false kind. -/
def TAG_FALSE : Nat := 8
/-- The number kind. -/
def TAG_NUMBER : Nat := 9
/-- The string kind. -/
def TAG_STRING : Nat := 10

/-- The `loads_error.result` code for success. -/
def LOADS_OK : Nat := 0
/-- The `loads_error.result` code for an invalid document. -/
def LOADS_INVALID : Nat := 1
/-- The `loads_error.result` code for a resource limit. -/
def LOADS_LIMIT : Nat := 2
/-- The `loads_error.result` code for a tape refusal. -/
def LOADS_ABORTED : Nat := 3

/-- The `loads_error.reason` code for no reason. -/
def LOADS_REASON_NONE : Nat := 0
/-- The `loads_error.reason` code for an unexpected end. -/
def LOADS_REASON_UNEXPECTED_END : Nat := 1
/-- The `loads_error.reason` code for an unexpected byte. -/
def LOADS_REASON_UNEXPECTED_BYTE : Nat := 2
/-- The `loads_error.reason` code for a bad literal. -/
def LOADS_REASON_BAD_LITERAL : Nat := 3
/-- The `loads_error.reason` code for a bad number. -/
def LOADS_REASON_BAD_NUMBER : Nat := 4
/-- The `loads_error.reason` code for a bad escape. -/
def LOADS_REASON_BAD_ESCAPE : Nat := 6
/-- The `loads_error.reason` code for an unpaired surrogate. -/
def LOADS_REASON_UNPAIRED_SURROGATE : Nat := 8
/-- The `loads_error.reason` code for a control character. -/
def LOADS_REASON_CONTROL_CHARACTER : Nat := 9
/-- The `loads_error.reason` code for a missing colon. -/
def LOADS_REASON_EXPECTED_COLON : Nat := 10
/-- The `loads_error.reason` code for a missing comma. -/
def LOADS_REASON_EXPECTED_COMMA : Nat := 11
/-- The `loads_error.reason` code for trailing data. -/
def LOADS_REASON_TRAILING_DATA : Nat := 14
/-- The `loads_error.reason` code for a noncharacter. -/
def LOADS_REASON_NONCHARACTER : Nat := 16
/-- The `loads_error.reason` code for an exceeded depth. -/
def LOADS_REASON_DEPTH_EXCEEDED : Nat := 18
/-- The `loads_error.reason` code for a tape refusal. -/
def LOADS_REASON_SINK_ABORT : Nat := 20

/-- The tape's refusal reason for a decoded noncharacter (`walk.zig:65`). -/
def TAPE_REJECT_NONCHARACTER : Nat := 9

/-- `stage2.c`'s `MAXD`, the depth bound (`walk.zig:88`). -/
def maxDepthBound : Nat := 520

/-- The literal word for `true` (`walk.zig:83`). -/
def LIT_TRUE : Nat := 0x65757274
/-- The literal word for `false`. -/
def LIT_FALSE : Nat := 0x65736C6166
/-- The literal word for `null`. -/
def LIT_NULL : Nat := 0x6C6C756E

/-! ## The phase table -/

/-- The fifteen parser functions above `pushRec`. -/
def phases : List PhaseDecl :=
  [ { id := .isWs, name := "isWs", span := ⟨187, 189⟩, kind := .helper
      inputs := "c : u8"
      tapeCount := "unchanged"
      accept := "true when c is space, newline, carriage return, or tab"
      reject := "false otherwise"
      errors := "none"
      untouched := "every field" },
    { id := .walkInvalid, name := "walkInvalid", span := ⟨191, 196⟩, kind := .error
      inputs := "err : *loads_error, reason : c_int, offset : u64"
      tapeCount := "unchanged"
      accept := "never; writes result invalid, the reason, and the offset"
      reject := "returns LOADS_INVALID (1)"
      errors := "result 1 with the caller's reason and offset"
      untouched := "tape, count, capacity, anyHi, refusal, scratch, doc, win" },
    { id := .walkLimit, name := "walkLimit", span := ⟨198, 203⟩, kind := .error
      inputs := "err : *loads_error, reason : c_int, offset : u64"
      tapeCount := "unchanged"
      accept := "never; writes result limit, the reason, and the offset"
      reject := "returns LOADS_LIMIT (2)"
      errors := "result 2 with the caller's reason and offset"
      untouched := "tape, count, capacity, anyHi, refusal, scratch, doc, win" },
    { id := .numGrammar, name := "numGrammar", span := ⟨209, 260⟩, kind := .number
      inputs := "fast_num : bool, p : [*]const u8, n : u64, errp : *u64"
      tapeCount := "unchanged"
      accept := "true when the lexeme is a JSON number"
      reject := "false with errp the first offending index in 0..n"
      errors := "none; index only"
      untouched := "every field" },
    { id := .neLit, name := "neLit", span := ⟨264, 288⟩, kind := .literal
      inputs := "padded_base : bool, q : [*]const u8, n : u64, lit : u64, ln : u32, ei : *u64"
      tapeCount := "unchanged"
      accept := "true when the n bytes are the literal"
      reject := "false with ei the first differing or missing byte"
      errors := "none; index only"
      untouched := "every field" },
    { id := .walkBody, name := "walkBody", span := ⟨292, 408⟩, kind := .body
      inputs := "cfg : Config, policy : bool, c : *Ctx, quote : u32, close : u32, is_key : bool"
      tapeCount := "accept appends one tag-10 record and advances count; reject/abort preserve the prefix"
      accept := "ok with a TAG_STRING record (quote, close+1)"
      reject := "invalid with a body reason and an offset inside the body; aborted/sinkAbort with the tape refusal pair"
      errors := "invalid: badEscape, controlCharacter, unpairedSurrogate, noncharacter, or the validator's reason; aborted: sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch may be written; xj may advance" },
    { id := .parseValueAt, name := "parseValueAt", span := ⟨413, 422⟩, kind := .dispatch
      inputs := "cfg : Config, policy : bool, c : *Ctx, depth : u64"
      tapeCount := "inherited from valueAtToken; ep[k] is consumed once"
      accept := "ok with valueAtToken's records"
      reject := "invalid with valueAtToken's invalid reason and offset; limit depthExceeded; aborted/sinkAbort"
      errors := "inherited from valueAtToken: every invalid reason, limit depthExceeded, abort sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch only through the body path" },
    { id := .valueAtToken, name := "valueAtToken", span := ⟨435, 484⟩, kind := .dispatch
      inputs := "cfg : Config, policy : bool, c : *Ctx, p : u32, depth : u64, k, count : *u64, rec, b, n, ep"
      tapeCount := "container opens push before the nested call; nested failures may leave the extension"
      accept := "ok with the open-object/array record, the tag-10 body record, or the scalar record"
      reject := "invalid with unexpectedByte or a nested/body/scalar reason; limit depthExceeded at the depth bound or propagated; aborted/sinkAbort propagated"
      errors := "unexpectedByte; objectLoop, arrayLoop, stringValueAt/walkBody, and scalarAt invalid reasons; depthExceeded; abort sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch only through the string path" },
    { id := .stringValueAt, name := "stringValueAt", span := ⟨488, 492⟩, kind := .body
      inputs := "cfg : Config, policy : bool, c : *Ctx, p : u32, close : u32, n : u64"
      tapeCount := "as walkBody; nothing is pushed when the close is outside the input"
      accept := "ok with the body's TAG_STRING record"
      reject := "invalid unexpectedEnd at p when close >= n; otherwise walkBody's invalid reason and offset; aborted/sinkAbort from walkBody"
      errors := "unexpectedEnd; walkBody's invalid reasons (badEscape, controlCharacter, unpairedSurrogate, noncharacter, or the validator's reason); abort sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch only through walkBody" },
    { id := .objectLoop, name := "objectLoop", span := ⟨497, 568⟩, kind := .container
      inputs := "cfg : Config, policy : bool, c : *Ctx, depth : u64"
      tapeCount := "every emitted record is a push; nested failures preserve the prefix and count the extra"
      accept := "ok with close-object, colon, comma, close-after-value, and nested records"
      reject := "invalid with a local or propagated reason; limit depthExceeded propagated from the nested value; aborted/sinkAbort propagated"
      errors := "local: unexpectedByte, unexpectedEnd, expectedColon, expectedComma; propagated: walkBody's and valueAtToken's invalid reasons (body, scalar, deeper container), limit depthExceeded, abort sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch only through the body path" },
    { id := .arrayLoop, name := "arrayLoop", span := ⟨573, 676⟩, kind := .container
      inputs := "cfg : Config, policy : bool, c : *Ctx, depth : u64"
      tapeCount := "every emitted record is a push; nested arrays are counted by sp"
      accept := "ok with close-array, comma, nested open-object/array, and nested records"
      reject := "invalid with a local or propagated reason; limit depthExceeded at the depth bound or propagated; aborted/sinkAbort propagated"
      errors := "local: unexpectedByte, expectedComma; propagated: objectLoop's, stringValueAt's, and scalarAt's invalid reasons, limit depthExceeded, abort sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch only through the body path" },
    { id := .scalarAt, name := "scalarAt", span := ⟨681, 765⟩, kind := .scalar
      inputs := "cfg : Config, c : *Ctx, p : u32, ip : u64, k : u64, count : *u64, rec, b, n, ep"
      tapeCount := "one record on accept; none on reject"
      accept := "ok with a TAG_NUMBER, TAG_TRUE, TAG_FALSE, or TAG_NULL record"
      reject := "invalid with badNumber, unexpectedByte, or badLiteral"
      errors := "badNumber, unexpectedByte, badLiteral"
      untouched := "doc, win, capacity, anyHi, scratch, refusal" },
    { id := .walk, name := "walk", span := ⟨767, 831⟩, kind := .entry
      inputs := "cfg : Config (comptime) -> EntryInput.cfg; policy : bool (comptime) -> no EntryInput field (the contract is policy-polymorphic); doc : [*]const u8 -> s.doc; win : [*]const u8 -> s.win; n : u64 -> base.n; ep : [*]const u32 -> base.ep; xp : [*]const u32 -> base.xp; nxp : u64 -> base.nxp; any_hi : c_int -> s.anyHi (true iff nonzero); scratch : [*]u8 -> s.scratch (s.capacity is the caller's room, not a parameter); lim : *const loads_limits -> base.depthLimit (min of lim.max_depth and max_depth_bound); rec : [*]u64 -> s.tape (the tape backing array; the abstract tape starts empty); count : *u64 -> s.count (the cell written on success; the initial count is 0, not read); refuse_reason : *u64, refuse_offset : *u64 -> s.refusal (the refusal pair, written on success); err : *loads_error -> s.error (reset to ok/none/0 before the parse)"
      tapeCount := "the parse extends the tape; the count is written to the caller's cell"
      accept := "ok after the root's records and the trailing-data check"
      reject := "invalid trailingData at the sentinel-below-n position or a propagated reason; limit depthExceeded propagated; aborted/sinkAbort propagated with the refusal cells written"
      errors := "trailingData (14) at nxt; propagated: every parseValueAt invalid reason, limit depthExceeded, abort sinkAbort (20) with refusal reason 9"
      untouched := "doc, win, capacity, anyHi; scratch only through the body path" },
    { id := .walkNopol, name := "walkNopol", span := ⟨839, 856⟩, kind := .entry
      inputs := "callconv(.c); cfg : Config (comptime Instance parameter) -> EntryInput.cfg; policy = false (the pinned walk call's second argument); doc : [*]const u8 -> s.doc; win : [*]const u8 -> s.win; n : u64 -> base.n; ep : [*]const u32 -> base.ep; xp : [*]const u32 -> base.xp; nxp : u64 -> base.nxp; any_hi : c_int -> s.anyHi (true iff nonzero); scratch : [*]u8 -> s.scratch (s.capacity is the caller's room, not a parameter); lim : *const loads_limits -> base.depthLimit (min of lim.max_depth and max_depth_bound); rec : [*]u64 -> s.tape (the tape backing array; the abstract tape starts empty); count : *u64 -> s.count (the cell written on success; the initial count is 0, not read); refuse_reason : *u64, refuse_offset : *u64 -> s.refusal (the refusal pair, written on success); err : *loads_error -> s.error (reset to ok/none/0 before the parse)"
      tapeCount := "as walk"
      accept := "as walk with policy false"
      reject := "as walk with policy false"
      errors := "as walk"
      untouched := "as walk" },
    { id := .walkPol, name := "walkPol", span := ⟨858, 875⟩, kind := .entry
      inputs := "callconv(.c); cfg : Config (comptime Instance parameter) -> EntryInput.cfg; policy = cfg.policy (the pinned walk call's second argument); doc : [*]const u8 -> s.doc; win : [*]const u8 -> s.win; n : u64 -> base.n; ep : [*]const u32 -> base.ep; xp : [*]const u32 -> base.xp; nxp : u64 -> base.nxp; any_hi : c_int -> s.anyHi (true iff nonzero); scratch : [*]u8 -> s.scratch (s.capacity is the caller's room, not a parameter); lim : *const loads_limits -> base.depthLimit (min of lim.max_depth and max_depth_bound); rec : [*]u64 -> s.tape (the tape backing array; the abstract tape starts empty); count : *u64 -> s.count (the cell written on success; the initial count is 0, not read); refuse_reason : *u64, refuse_offset : *u64 -> s.refusal (the refusal pair, written on success); err : *loads_error -> s.error (reset to ok/none/0 before the parse)"
      tapeCount := "as walk"
      accept := "as walk with the configuration's policy"
      reject := "as walk with the configuration's policy"
      errors := "as walk"
      untouched := "as walk" } ]

/-! ## The extern table -/

/-- The five externs `walkBody` and `scalarAt` call, with T3's contract names. -/
def externs : List ExternDecl :=
  [ { name := "llzig_string_body", span := ⟨110, 121⟩, resultType := "c_int"
      args := [("base", "[*]const u8"), ("n", "u64"), ("p", "[*]const u8"),
               ("len", "u64"), ("dst", "[*]u8"), ("outn", "*u64"),
               ("xp", "[*]const u32"), ("xj", "*u64"), ("nxp", "u64"),
               ("err_off", "*u64")]
      definition := "c_helpers.c:37"
      contract := "Zjson.Externs.StringBody.contract" },
    { name := "llzig_gap_recover", span := ⟨122, 131⟩, resultType := "void"
      args := [("b", "[*]const u8"), ("n", "u64"), ("ix", "[*]const u32"),
               ("nix", "u64"), ("k", "u64"), ("pos", "u64"),
               ("has_err", "*c_int"), ("err_off", "*u64")]
      definition := "c_helpers.c:65"
      contract := "Zjson.Externs.GapRecover.contract" },
    { name := "llzig_body_scan", span := ⟨132, 132⟩, resultType := "c_uint"
      args := [("p", "[*]const u8"), ("n", "u64"), ("nc", "*u64"), ("sur", "*u64")]
      definition := "c_helpers.c:93"
      contract := "Zjson.Externs.BodyScan.contract" },
    { name := "llzig_source_offset", span := ⟨133, 133⟩, resultType := "u64"
      args := [("b", "[*]const u8"), ("quote", "u64"), ("close", "u64"), ("d", "u64")]
      definition := "c_helpers.c:103"
      contract := "Zjson.Externs.SourceOffset.contract" },
    { name := "llzig_validate_body", span := ⟨134, 143⟩, resultType := "c_int"
      args := [("win", "[*]const u8"), ("quote", "u32"), ("close", "u32"),
               ("xp", "[*]const u32"), ("xj", "*u64"), ("nxp", "u64"),
               ("reason", "*c_int"), ("off", "*u64")]
      definition := "c_helpers.c:143"
      contract := "Zjson.Externs.ValidateBody.contract" } ]

/-! ## Recorded call sites -/

/-- The phase, helper, emit-site, and extern calls the pinned file records. -/
def callSites : List CallSite :=
  [ ⟨418, "parseValueAt", "valueAtToken"⟩,
    ⟨456, "valueAtToken", "objectLoop"⟩,
    ⟨467, "valueAtToken", "arrayLoop"⟩,
    ⟨479, "valueAtToken", "stringValueAt"⟩,
    ⟨483, "valueAtToken", "scalarAt"⟩,
    ⟨491, "stringValueAt", "walkBody"⟩,
    ⟨528, "objectLoop", "walkBody"⟩,
    ⟨543, "objectLoop", "valueAtToken"⟩,
    ⟨627, "arrayLoop", "objectLoop"⟩,
    ⟨643, "arrayLoop", "stringValueAt"⟩,
    ⟨648, "arrayLoop", "scalarAt"⟩,
    ⟨695, "scalarAt", "isWs"⟩,
    ⟨698, "scalarAt", "isWs"⟩,
    ⟨761, "scalarAt", "isWs"⟩,
    ⟨703, "scalarAt", "numGrammar"⟩,
    ⟨740, "scalarAt", "neLit"⟩,
    ⟨816, "walk", "parseValueAt"⟩,
    ⟨855, "walkNopol", "walk"⟩,
    ⟨874, "walkPol", "walk"⟩,
    ⟨309, "walkBody", "walkInvalid"⟩,
    ⟨358, "walkBody", "walkInvalid"⟩,
    ⟨368, "walkBody", "walkInvalid"⟩,
    ⟨373, "walkBody", "walkInvalid"⟩,
    ⟨449, "valueAtToken", "walkInvalid"⟩,
    ⟨490, "stringValueAt", "walkInvalid"⟩,
    ⟨508, "objectLoop", "walkInvalid"⟩,
    ⟨516, "objectLoop", "walkInvalid"⟩,
    ⟨525, "objectLoop", "walkInvalid"⟩,
    ⟨536, "objectLoop", "walkInvalid"⟩,
    ⟨537, "objectLoop", "walkInvalid"⟩,
    ⟨550, "objectLoop", "walkInvalid"⟩,
    ⟨558, "objectLoop", "walkInvalid"⟩,
    ⟨563, "objectLoop", "walkInvalid"⟩,
    ⟨564, "objectLoop", "walkInvalid"⟩,
    ⟨600, "arrayLoop", "walkInvalid"⟩,
    ⟨619, "arrayLoop", "walkInvalid"⟩,
    ⟨659, "arrayLoop", "walkInvalid"⟩,
    ⟨671, "arrayLoop", "walkInvalid"⟩,
    ⟨709, "scalarAt", "walkInvalid"⟩,
    ⟨737, "scalarAt", "walkInvalid"⟩,
    ⟨746, "scalarAt", "walkInvalid"⟩,
    ⟨762, "scalarAt", "walkInvalid"⟩,
    ⟨822, "walk", "walkInvalid"⟩,
    ⟨452, "valueAtToken", "walkLimit"⟩,
    ⟨463, "valueAtToken", "walkLimit"⟩,
    ⟨623, "arrayLoop", "walkLimit"⟩,
    ⟨633, "arrayLoop", "walkLimit"⟩,
    ⟨308, "walkBody", "llzig_validate_body"⟩,
    ⟨319, "walkBody", "llzig_body_scan"⟩,
    ⟨347, "walkBody", "llzig_string_body"⟩,
    ⟨366, "walkBody", "llzig_body_scan"⟩,
    ⟨373, "walkBody", "llzig_source_offset"⟩,
    ⟨391, "walkBody", "llzig_body_scan"⟩,
    ⟨707, "scalarAt", "llzig_gap_recover"⟩,
    ⟨735, "scalarAt", "llzig_gap_recover"⟩,
    ⟨744, "scalarAt", "llzig_gap_recover"⟩,
    ⟨332, "walkBody", "Writer.push"⟩,
    ⟨406, "walkBody", "Writer.push"⟩,
    ⟨453, "valueAtToken", "pushRec"⟩,
    ⟨464, "valueAtToken", "pushRec"⟩,
    ⟨511, "objectLoop", "pushRec"⟩,
    ⟨538, "objectLoop", "pushRec"⟩,
    ⟨553, "objectLoop", "pushRec"⟩,
    ⟨559, "objectLoop", "pushRec"⟩,
    ⟨603, "arrayLoop", "pushRec"⟩,
    ⟨624, "arrayLoop", "pushRec"⟩,
    ⟨634, "arrayLoop", "pushRec"⟩,
    ⟨662, "arrayLoop", "pushRec"⟩,
    ⟨672, "arrayLoop", "pushRec"⟩,
    ⟨711, "scalarAt", "pushRec"⟩,
    ⟨750, "scalarAt", "pushRec"⟩,
    ⟨752, "scalarAt", "pushRec"⟩,
    ⟨755, "scalarAt", "pushRec"⟩ ]

/-! ## Support declarations and emit sites -/

/-- The declarations the walk relies on that are not phases. -/
def supportDecls : List SupportDecl :=
  [ { name := "loads_limits", span := ⟨90, 94⟩
      summary := "max_input_bytes, max_depth, max_tokens" },
    { name := "loads_error", span := ⟨97, 101⟩
      summary := "result, reason, offset; size 16 with offset at 8" },
    { name := "Writer", span := ⟨145, 157⟩
      summary := "rec, count, any_hi, refuse_reason, refuse_offset" },
    { name := "Ctx", span := ⟨162, 177⟩
      summary := "the walk's mutable state; recursion replaces the C frame stack" },
    { name := "Config", span := ⟨179, 185⟩
      summary := "validate_only, empty, policy, padded_base, fast_num" },
    { name := "Instance", span := ⟨835, 877⟩
      summary := "the per-configuration container exposing walkNopol and walkPol" } ]

/-- The two record-emission sites. `pushRec` and `Writer.push` are never
unfolded by a phase contract. -/
def emitSites : List EmitSite :=
  [ { name := "pushRec", span := ⟨425, 428⟩
      callSites := [453, 464, 511, 538, 553, 559, 603, 624, 634, 662, 672, 711, 750, 752, 755]
      note := "S3's PushRecPost; TapePush records the same count and prefix effect" },
    { name := "Writer.push", span := ⟨153, 156⟩
      callSites := [332, 406]
      note := "same packed-word/count effect; walkBodyContract uses AcceptPushBody" } ]

/-- The exported roots of `Instance`. -/
def rootEntries : List PhaseId := [.walkNopol, .walkPol]

/-! ## Structural guards -/

#guard phases.length == 15
#guard externs.length == 5
#guard phases.all (fun p => p.span.wf)
#guard TAPE_REJECT_NONCHARACTER == 9

end Zjson.ParserProof.Core
