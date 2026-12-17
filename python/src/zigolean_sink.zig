// zigolean_sink.zig -- the Python fast lane: the whole-document staging pass
// and the validate-only walk with a typed-DOM sink in place of the packed
// record writer.
//
// The staging is `Zigolean/ReleaseFast/Export/tape_flat.zig`'s and the walk is
// `python/src/zigolean_walk.zig` (the Python lane's copy of the pinned
// `json-surface/checks/kernel/json/zig/walk.zig`, with the 1024-container
// depth bound) at the validate-only configurations `zigolean_walk_matched.zig`
// exports.  Both are transcribed here because that walk's only output is the
// packed tape; the transcription keeps every refusal reason, offset and
// dispatch choice identical and replaces `pushRec` with `zigolean_dom.Sink`
// events.  The sink records spans into the caller's document, so the staging
// window may be freed before the Python tree is built.
//
// This module is imported by `zigolean_json_ext.zig` and compiled through it;
// it is not a build root and not a `SOURCES` entry.

const std = @import("std");
const dom = @import("zigolean_dom.zig");
const Sink = dom.Sink;

const PyObject = dom.PyObject;
const Fail = dom.Fail;

// ---------------------------------------------------------------------------
// ABI vocabulary shared with the pinned producer.
// ---------------------------------------------------------------------------

/// `s1_block.h`'s carry and mask words.
const S1Carry = extern struct {
    esc_open: u64,
    esc_ppar: u64,
    im_carry: u64,
};

const S1Masks = extern struct {
    quote: u64,
    delim: u64,
    in_string: u64,
    ws: u64,
    backslash: u64,
    ctl: u64,
};

/// `tape_sink.h`'s limits and error.
const LoadsLimits = extern struct {
    max_input_bytes: u64,
    max_depth: u64,
    max_tokens: u64,
};

const LoadsError = extern struct {
    result: c_int,
    reason: c_int,
    offset: u64,
};

/// `TAPE_INPUT_BOUND`: a record holds 30-bit offsets.
const input_bound: u64 = (1 << 30) - 1;

/// The only document-length bound is the record's 30-bit span: a document
/// longer than `input_bound` cannot be named in an `ep` word, and the walk's
/// staging has no other reason to refuse one.
pub const max_input: u64 = input_bound;
pub const max_depth: u64 = 1024;
/// A token consumes at least one input byte, so `n` tokens fit in `n` bytes;
/// the token bound is the same representational bound and cannot fire for a
/// document the input bound admits.
const max_tokens: u64 = input_bound;

/// The extension's `tape_outcome` statuses.
pub const status_ok: u64 = 0;
pub const status_invalid: u64 = 1;
pub const status_input_too_long: u64 = 2;
pub const status_depth_exceeded: u64 = 3;
const status_out_of_capacity: u64 = 4;

const reject_none: u64 = 0;
const reject_unexpected_byte: u64 = 2;
const reject_bad_literal: u64 = 3;
const reject_noncharacter: u64 = 9;
pub const reject_byte_order_mark: u64 = 16;

/// `loads_reason`, `tape_sink.h`.  The numbers are not the `tape_reject_of`
/// image: the mapping is by name, so both sets are spelled out.
const reason_none: c_int = 0;
pub const reason_unexpected_end: c_int = 1;
pub const reason_unexpected_byte: c_int = 2;
pub const reason_bad_literal: c_int = 3;
pub const reason_bad_number: c_int = 4;
const reason_unterminated_string: c_int = 5;
pub const reason_bad_escape: c_int = 6;
pub const reason_bad_utf8: c_int = 7;
pub const reason_unpaired_surrogate: c_int = 8;
pub const reason_control_character: c_int = 9;
pub const reason_expected_colon: c_int = 10;
pub const reason_expected_comma: c_int = 11;
const reason_expected_close_bracket: c_int = 12;
const reason_expected_close_brace: c_int = 13;
pub const reason_trailing_data: c_int = 14;
pub const reason_byte_order_mark: c_int = 15;
pub const reason_noncharacter: c_int = 16;
pub const reason_depth_exceeded: c_int = 18;
const reason_sink_abort: c_int = 20;

/// Walk return codes, `walk.zig`'s four plus an out-of-band sink failure.
const walk_ok: c_int = 0;
const walk_invalid: c_int = 1;
const walk_limit: c_int = 2;
const walk_aborted: c_int = 3;
const walk_failed: c_int = 4;

/// `stage2.c`'s decoder slack: the expander's run copies write at most this
/// far past the decoded extent.
const us_slack: u64 = 64;

const pad_before: u64 = 3;
const pad_after: u64 = 128;

/// Sentinels past the counted stream: the walk reads at most two consecutive
/// slots after its last real entry, `entry_b8` reserves seven past its own
/// count, so eight are inside `ep`'s slack.
const flat_sentinels: u64 = 8;

/// The walk's own cap on the caller's depth limit.  The walk recurses, so the
/// bound only has to stay inside the thread stack; the sink's depth limit is
/// the one a document sees.
const max_depth_bound: u64 = 1024;

extern fn leanllvm_json_s1_masks(p: [*]const u8, carry: *S1Carry, out: *S1Masks) void;
extern fn leanllvm_json_escape_list(
    bs: u64,
    ctl: u64,
    im: u64,
    blk0: u64,
    xp: [*]u32,
    xn: *u64,
    carry: [*]u64,
) void;
extern fn leanllvm_json_utf8(b: [*]const u8, n: u64, ungated: c_int) u64;
extern fn leanllvm_json_entry_auto(ent: [*]const u64, blk0: u64, nblk: u64, out: [*]u32, k: u64) u64;
extern fn leanllvm_json_entry_table(dst: [*]u32) void;

extern fn llzig_validate_body(
    win: [*]const u8,
    quote: u32,
    close: u32,
    xp: [*]const u32,
    xj: *u64,
    nxp: u64,
    reason: *c_int,
    off: *u64,
) c_int;
extern fn llzig_body_scan(p: [*]const u8, n: u64, nc: *u64, sur: *u64) c_uint;
extern fn llzig_gap_recover(
    b: [*]const u8,
    n: u64,
    ix: [*]const u32,
    nix: u64,
    k: u64,
    pos: u64,
    has_err: *c_int,
    err_off: *u64,
) void;

extern fn malloc(size: usize) ?*anyopaque;
extern fn free(ptr: ?*anyopaque) void;

const TW_BODY_NONCHARACTER: c_uint = 1;

/// `flat_pos8_tab`/`flat_pos8_ready`: `entry_auto` reads the entry unit's
/// static table, which only `entry_table` fills, so it runs once here through
/// a caller buffer this unit never reads again.
var entry_table_ready: bool = false;
var entry_table_fill: [256 * 8]u32 = undefined;

fn ensureEntryTable() void {
    if (!@atomicLoad(bool, &entry_table_ready, .acquire)) {
        leanllvm_json_entry_table(&entry_table_fill);
        @atomicStore(bool, &entry_table_ready, true, .release);
    }
}

/// `tape_native.c`'s check: the document's final character is complete; the
/// block scan accepted, so the bytes before the final lead are valid.
pub fn utf8TailComplete(b: [*]const u8, n: u64) bool {
    if (n == 0) return true;
    var i = n - 1;
    var cont: u64 = 0;
    while (i > 0 and (b[@intCast(i)] & 0xC0) == 0x80 and cont < 3) {
        i -= 1;
        cont += 1;
    }
    const c = b[@intCast(i)];
    const need: u64 = if (c < 0x80)
        1
    else if (c >= 0xC2 and c <= 0xDF)
        2
    else if (c >= 0xE0 and c <= 0xEF)
        3
    else if (c >= 0xF0 and c <= 0xF4)
        4
    else
        return false;
    return (n - i) == need;
}

/// `tw_has_nonchar_byte`: every noncharacter's UTF-8 encoding holds 0xB7 or
/// 0xBF, and a document without either byte needs no per-body policy scan.
pub fn hasNoncharByte(p: [*]const u8, n: u64) bool {
    var i: u64 = 0;
    while (i + 32 <= n) : (i += 32) {
        const v = @as(*align(1) const @Vector(32, u8), @ptrCast(p + @as(usize, @intCast(i)))).*;
        const eq = (v == @as(@Vector(32, u8), @splat(0xB7))) |
            (v == @as(@Vector(32, u8), @splat(0xBF)));
        const bits: u32 = @bitCast(eq);
        if (bits != 0) return true;
    }
    while (i < n) : (i += 1) {
        if (p[@intCast(i)] == 0xB7 or p[@intCast(i)] == 0xBF) return true;
    }
    return false;
}

/// `tape_reject_of`: the walk's reason as `Reject`'s constructor number.
pub fn rejectOf(r: c_int) u64 {
    return switch (r) {
        reason_unexpected_end => 1,
        reason_unexpected_byte => reject_unexpected_byte,
        reason_bad_literal => reject_bad_literal,
        reason_bad_number => 4,
        reason_unterminated_string => 5,
        reason_bad_escape => 6,
        reason_bad_utf8 => 7,
        reason_unpaired_surrogate => 8,
        reason_noncharacter => reject_noncharacter,
        reason_control_character => 10,
        reason_expected_colon => 11,
        reason_expected_comma => 12,
        reason_expected_close_bracket => 13,
        reason_expected_close_brace => 14,
        reason_trailing_data => 15,
        reason_byte_order_mark => reject_byte_order_mark,
        else => reject_none,
    };
}

/// The extension's refusal fields, filled before `materialize` returns null.
/// Crosses the extension-to-fused-object boundary, so it keeps the C layout.
pub const Outcome = extern struct {
    status: u64,
    reason: u64,
    offset: u64,
};

// ---------------------------------------------------------------------------
// The validate-only walk.  `walk.zig` with `validate_only`, `padded_base` and
// `fast_num` fixed on, and `empty`/`policy` selected per instance.  Every
// refusal reason, offset, cursor movement and recursion point is the pinned
// walk's; the record writer's `pushRec` calls are the sink events.
// ---------------------------------------------------------------------------

fn Ctx(comptime S: type) type {
    return struct {
        sink: *S,
        win: [*]const u8,
        n: u64,
        b: [*]const u8,
        ep: [*]const u32,
        xp: [*]const u32,
        nxp: u64,
        depth_lim: u64,
        k: u64,
        xj: u64,
        any_hi: bool,
        refuse_reason: *u64,
        refuse_offset: *u64,
        sink_error: *?Fail,
        err: *LoadsError,
    };
}

fn walkInvalid(err: *LoadsError, reason: c_int, offset: u64) c_int {
    err.result = walk_invalid;
    err.reason = reason;
    err.offset = offset;
    return walk_invalid;
}

fn walkLimit(err: *LoadsError, reason: c_int, offset: u64) c_int {
    err.result = walk_limit;
    err.reason = reason;
    err.offset = offset;
    return walk_limit;
}

inline fn sinkFail(c: anytype, e: Fail) c_int {
    c.sink_error.* = e;
    return walk_failed;
}

fn isWs(c: u8) bool {
    return c == ' ' or c == '\n' or c == '\r' or c == '\t';
}

/// `num_grammar` with `FLAT_FAST_NUM`: the scalar number grammar and the first
/// offending index inside the lexeme.
inline fn numGrammar(p: [*]const u8, n: u64, errp: *u64) bool {
    var i: u64 = 0;
    if (n > 0 and p[0] == '-') i = 1;
    if (i < n and p[@intCast(i)] == '0' and i + 1 == n) return true;
    if (i < n and p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {
        const at: [*]const u8 = p + @as(usize, @intCast(i));
        const v: @Vector(16, u8) = @as(*align(1) const @Vector(16, u8), @ptrCast(at)).*;
        const ge_bits: u16 = @bitCast(v >= @as(@Vector(16, u8), @splat('0')));
        const le_bits: u16 = @bitCast(v <= @as(@Vector(16, u8), @splat('9')));
        const m: u16 = ge_bits & le_bits;
        const run: u64 = if (m == 0xFFFF) 16 else @as(u64, @ctz(~m & 0xFFFF));
        if (i + run == n) return true;
    }
    i = 0;
    if (i < n and p[@intCast(i)] == '-') i += 1;
    if (i >= n) {
        errp.* = i;
        return false;
    }
    if (p[@intCast(i)] == '0') {
        i += 1;
    } else if (p[@intCast(i)] >= '1' and p[@intCast(i)] <= '9') {
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    } else {
        errp.* = i;
        return false;
    }
    if (i < n and p[@intCast(i)] == '.') {
        i += 1;
        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {
            errp.* = i;
            return false;
        }
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    }
    if (i < n and (p[@intCast(i)] == 'e' or p[@intCast(i)] == 'E')) {
        i += 1;
        if (i < n and (p[@intCast(i)] == '+' or p[@intCast(i)] == '-')) i += 1;
        if (i >= n or p[@intCast(i)] < '0' or p[@intCast(i)] > '9') {
            errp.* = i;
            return false;
        }
        while (i < n and p[@intCast(i)] >= '0' and p[@intCast(i)] <= '9') i += 1;
    }
    if (i != n) {
        errp.* = i;
        return false;
    }
    return true;
}

/// `ne_lit` with `FLAT_PADDED_BASE`: compare the whole literal as one word
/// first; the byte loop remains the refusal path that names the differing
/// offset.
inline fn neLit(q: [*]const u8, n: u64, lit: u64, ln: u32, ei: *u64) bool {
    if (n == ln) {
        const w: u64 = @as(*align(1) const u64, @ptrCast(q)).*;
        const mask: u64 = (@as(u64, 1) << @as(u6, @intCast(8 * ln))) - 1;
        if ((w & mask) == lit) return true;
    }
    var i: u32 = 0;
    while (i < ln) : (i += 1) {
        if (@as(u64, i) >= n) {
            ei.* = i;
            return false;
        }
        if (q[@intCast(i)] != @as(u8, @truncate(lit >> @as(u6, @intCast(8 * i))))) {
            ei.* = i;
            return false;
        }
    }
    if (n != @as(u64, ln)) {
        ei.* = ln;
        return false;
    }
    return true;
}

/// `walk_body` at the validate-only configurations: the escape list's cursor
/// advanced to this body and the body's verdict, then the source-body policy
/// on the guarding instance, then the sink event.
inline fn walkBody(
    comptime empty: bool,
    comptime policy: bool,
    c: anytype,
    quote: u32,
    close: u32,
    is_key: bool,
) c_int {
    if (comptime !empty) {
        const len: u64 = @as(u64, close) - @as(u64, quote) - 1;
        const pos0: u64 = @as(u64, quote) + 1;
        while (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0) c.xj += 1;
        if (c.xj < c.nxp and @as(u64, c.xp[@intCast(c.xj)]) < pos0 + len) {
            var reason: c_int = reason_none;
            var off: u64 = 0;
            if (llzig_validate_body(c.win, quote, close, c.xp, &c.xj, c.nxp, &reason, &off) == 0)
                return walkInvalid(c.err, reason, off);
        }
    }
    // `tw_body`'s source-body policy, on the guarding instance only.
    if (comptime policy) {
        const len: u64 = @as(u64, close) - @as(u64, quote) - 1;
        const bodyp = c.win + @as(usize, quote) + 1;
        if (c.any_hi) {
            var at: u64 = 0;
            var sur: u64 = 0;
            const pol = llzig_body_scan(bodyp, len, &at, &sur);
            if ((pol & TW_BODY_NONCHARACTER) != 0) {
                c.refuse_reason.* = reject_noncharacter;
                c.refuse_offset.* = @as(u64, quote) + 1 + at;
                c.err.result = walk_aborted;
                c.err.reason = reason_sink_abort;
                c.err.offset = @as(u64, quote) + 1;
                return walk_aborted;
            }
        }
    }
    if (is_key) {
        c.sink.key(quote, close) catch |e| return sinkFail(c, e);
    } else {
        c.sink.string(quote, close) catch |e| return sinkFail(c, e);
    }
    return walk_ok;
}

inline fn stringValueAt(
    comptime empty: bool,
    comptime policy: bool,
    c: anytype,
    p: u32,
    close: u32,
    n: u64,
) c_int {
    if (@as(u64, close) >= n)
        return walkInvalid(c.err, reason_unexpected_end, @as(u64, p));
    return walkBody(empty, policy, c, p, close, false);
}

/// `value`: consume `ep[k++]`, then dispatch on the first byte.
fn parseValueAt(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {
    const p: u32 = c.ep[@intCast(c.k)];
    c.k += 1;
    var k: u64 = c.k;
    const r = valueAtToken(empty, policy, c, p, depth, &k);
    c.k = k;
    return r;
}

/// The first-byte dispatch of `value`, after its position has been consumed.
inline fn valueAtToken(
    comptime empty: bool,
    comptime policy: bool,
    c: anytype,
    p: u32,
    depth: u64,
    k: *u64,
) c_int {
    const pu: u64 = @as(u64, p);
    if (pu >= c.n) return walkInvalid(c.err, reason_unexpected_byte, pu);
    const c0 = c.b[@intCast(pu)];
    if (c0 == '{') {
        if (depth >= c.depth_lim) return walkLimit(c.err, reason_depth_exceeded, pu);
        c.sink.beginObject() catch |e| return sinkFail(c, e);
        c.k = k.*;
        const r = objectLoop(empty, policy, c, depth + 1);
        if (r != walk_ok) return r;
        k.* = c.k;
        return walk_ok;
    }
    if (c0 == '[') {
        if (depth >= c.depth_lim) return walkLimit(c.err, reason_depth_exceeded, pu);
        c.sink.beginArray() catch |e| return sinkFail(c, e);
        c.k = k.*;
        const r = arrayLoop(empty, policy, c, depth + 1);
        if (r != walk_ok) return r;
        k.* = c.k;
        return walk_ok;
    }
    if (c0 == '"') {
        const close: u32 = c.ep[@intCast(k.*)];
        k.* += 1;
        return stringValueAt(empty, policy, c, p, close, c.n);
    }
    return scalarAt(c, p, c.ep[@intCast(k.*)], k.*, c.n);
}

/// `{` member* `}`: the opening sink event is already emitted and `depth`
/// counts this container.
fn objectLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {
    var k: u64 = c.k;
    const b = c.b;
    const n = c.n;
    const ep = c.ep;

    // obj_first / obj_key: peek the key's or close brace's position.
    var p_raw: u32 = ep[@intCast(k)];
    var pu: u64 = @as(u64, p_raw);
    if (pu >= n) return walkInvalid(c.err, reason_unexpected_byte, pu);
    if (b[@intCast(pu)] == '}') {
        k += 1;
        c.sink.endObject() catch |e| return sinkFail(c, e);
        c.k = k;
        return walk_ok;
    }
    if (b[@intCast(pu)] != '"') return walkInvalid(c.err, reason_unexpected_byte, pu);
    k += 1;
    var quote: u32 = p_raw;

    while (true) {
        // key_body
        const close: u32 = ep[@intCast(k)];
        k += 1;
        if (@as(u64, close) >= n)
            return walkInvalid(c.err, reason_unexpected_end, @as(u64, quote));
        {
            const r = walkBody(empty, policy, c, quote, close, true);
            if (r != walk_ok) return r;
        }
        // expect_colon
        p_raw = ep[@intCast(k)];
        k += 1;
        pu = @as(u64, p_raw);
        if (pu >= n) return walkInvalid(c.err, reason_expected_colon, pu);
        if (b[@intCast(pu)] != ':') return walkInvalid(c.err, reason_expected_colon, pu);
        // value
        {
            const vp: u32 = ep[@intCast(k)];
            k += 1;
            const r = valueAtToken(empty, policy, c, vp, depth, &k);
            if (r != walk_ok) return r;
        }
        // after_value, object frame
        p_raw = ep[@intCast(k)];
        k += 1;
        pu = @as(u64, p_raw);
        if (pu >= n) return walkInvalid(c.err, reason_expected_comma, pu);
        const c1 = b[@intCast(pu)];
        if (c1 == '}') {
            c.sink.endObject() catch |e| return sinkFail(c, e);
            c.k = k;
            return walk_ok;
        }
        if (c1 != ',') return walkInvalid(c.err, reason_expected_comma, pu);
        // obj_key
        p_raw = ep[@intCast(k)];
        pu = @as(u64, p_raw);
        if (pu >= n) return walkInvalid(c.err, reason_unexpected_byte, pu);
        if (b[@intCast(pu)] != '"') return walkInvalid(c.err, reason_unexpected_byte, pu);
        k += 1;
        quote = p_raw;
    }
}

/// `[` value* `]`: the opening sink event is already emitted and `depth`
/// counts this container.
fn arrayLoop(comptime empty: bool, comptime policy: bool, c: anytype, depth: u64) c_int {
    var k: u64 = c.k;
    const b = c.b;
    const n = c.n;
    const ep = c.ep;

    // arr_first: peek the close bracket's or the value's position.
    const p_raw: u32 = ep[@intCast(k)];
    const pu: u64 = @as(u64, p_raw);
    if (pu >= n) return walkInvalid(c.err, reason_unexpected_byte, pu);
    if (b[@intCast(pu)] == ']') {
        k += 1;
        c.sink.endArray() catch |e| return sinkFail(c, e);
        c.k = k;
        return walk_ok;
    }

    while (true) {
        // value
        {
            const vp: u32 = ep[@intCast(k)];
            k += 1;
            const r = valueAtToken(empty, policy, c, vp, depth, &k);
            if (r != walk_ok) return r;
        }
        // after_value, array frame
        const np: u32 = ep[@intCast(k)];
        k += 1;
        const nu: u64 = @as(u64, np);
        if (nu >= n) return walkInvalid(c.err, reason_expected_comma, nu);
        const c1 = b[@intCast(nu)];
        if (c1 == ']') {
            c.sink.endArray() catch |e| return sinkFail(c, e);
            c.k = k;
            return walk_ok;
        }
        if (c1 != ',') return walkInvalid(c.err, reason_expected_comma, nu);
        // value
    }
}

/// `scalar`: the number or literal at `p`, then the second-token check in the
/// same gap.
inline fn scalarAt(
    c: anytype,
    p: u32,
    ip: u64,
    k: u64,
    n: u64,
) c_int {
    const b = c.b;
    const ep = c.ep;
    const pu: u64 = @as(u64, p);
    var ee: u64 = pu;
    if (ip > pu and !isWs(b[@intCast(ip - 1)])) {
        ee = ip;
    } else {
        while (ee < ip and !isWs(b[@intCast(ee)])) ee += 1;
    }
    const c0 = b[@intCast(pu)];
    if (c0 == '-' or (c0 >= '0' and c0 <= '9')) {
        var ei: u64 = 0;
        if (!numGrammar(b + @as(usize, p), ee - pu, &ei)) {
            var off = pu + ei;
            var has_err: c_int = 0;
            var gap_off: u64 = 0;
            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
            if (has_err != 0) off = gap_off;
            return walkInvalid(c.err, reason_bad_number, off);
        }
        c.sink.number(p, @intCast(ee)) catch |e| return sinkFail(c, e);
    } else {
        var lit: u64 = 0;
        var ln: u32 = 0;
        var is_bool = false;
        var val = false;
        if (c0 == 't') {
            lit = 0x65757274; // "true"
            ln = 4;
            is_bool = true;
            val = true;
        } else if (c0 == 'f') {
            lit = 0x65736C6166; // "false"
            ln = 5;
            is_bool = true;
            val = false;
        } else if (c0 == 'n') {
            lit = 0x6C6C756E; // "null"
            ln = 4;
            is_bool = false;
        } else {
            var off = pu;
            var has_err: c_int = 0;
            var gap_off: u64 = 0;
            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
            if (has_err != 0) off = gap_off;
            return walkInvalid(c.err, reason_unexpected_byte, off);
        }
        var ei: u64 = 0;
        if (!neLit(b + @as(usize, p), ee - pu, lit, ln, &ei)) {
            var off = pu + ei;
            var has_err: c_int = 0;
            var gap_off: u64 = 0;
            llzig_gap_recover(b, n, ep, ~@as(u64, 0), k, pu, &has_err, &gap_off);
            if (has_err != 0) off = gap_off;
            return walkInvalid(c.err, reason_bad_literal, off);
        }
        if (is_bool) {
            c.sink.boolean(val) catch |e| return sinkFail(c, e);
        } else {
            c.sink.nullValue() catch |e| return sinkFail(c, e);
        }
    }
    // A second token in the same gap is refused at that byte.
    if (ee < ip) {
        var q = ee;
        while (q < ip and isWs(b[@intCast(q)])) q += 1;
        if (q < ip) return walkInvalid(c.err, reason_unexpected_byte, q);
    }
    return walk_ok;
}

fn walk(
    comptime S: type,
    comptime empty: bool,
    comptime policy: bool,
    win: [*]const u8,
    n: u64,
    ep: [*]const u32,
    xp: [*]const u32,
    nxp: u64,
    any_hi: bool,
    lim: *const LoadsLimits,
    sink: *S,
    refuse_reason: *u64,
    refuse_offset: *u64,
    sink_error: *?Fail,
    err: *LoadsError,
) c_int {
    var c = Ctx(S){
        .sink = sink,
        .win = win,
        .n = n,
        .b = win,
        .ep = ep,
        .xp = xp,
        .nxp = nxp,
        .depth_lim = if (lim.max_depth < max_depth_bound) lim.max_depth else max_depth_bound,
        .k = 0,
        .xj = 0,
        .any_hi = any_hi,
        .refuse_reason = refuse_reason,
        .refuse_offset = refuse_offset,
        .sink_error = sink_error,
        .err = err,
    };

    err.result = walk_ok;
    err.reason = reason_none;
    err.offset = 0;

    const r = parseValueAt(empty, policy, &c, 0);
    if (r != walk_ok) return r;

    // after_value at the root: the sentinel is `n`; any entry below it is
    // trailing data.
    const nxt: u64 = c.ep[@intCast(c.k)];
    if (nxt < n) return walkInvalid(err, reason_trailing_data, nxt);
    err.result = walk_ok;
    err.reason = reason_none;
    err.offset = 0;
    return walk_ok;
}

// ---------------------------------------------------------------------------
// Staged entry: one allocation for `ent`, `ep`, `xp`, the walk's scratch and
// the padded window, then the sink walk, then the refusal mapping.
// ---------------------------------------------------------------------------

pub fn materialize(doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {
    return materializeWith(Sink, doc, n, out);
}

/// Failure kinds the fused entry point reports through `Outcome.status` for
/// errors that are not a document refusal.
pub const fail_no_memory: u64 = 100;
pub const fail_bad_tape: u64 = 101;
pub const fail_py_error: u64 = 102;

/// The staged parse and walk, generic in the sink; the direct path is its
/// one instantiation.  The fused construction path in `zigolean_fused_ext.zig`
/// is a separate parser and no longer instantiates this walk.
pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {
    out.status = status_ok;
    out.reason = reject_none;
    out.offset = 0;

    if (n > max_input or n > input_bound) {
        out.status = status_input_too_long;
        out.offset = n;
        return null;
    }

    if (n >= 3 and doc[0] == 0xEF and doc[1] == 0xBB and doc[2] == 0xBF) {
        out.status = status_invalid;
        out.reason = reject_byte_order_mark;
        return null;
    }

    const nblk = (n + 63) >> 6;
    const ep_words = nblk * 64 + 8;
    const xp_words = nblk * 64 + 72;
    const ent_words = nblk + 8;
    const scratch_bytes = n + us_slack;
    const window_bytes = pad_before + n + pad_after;
    const bytes = (ep_words + xp_words) * 4 + ent_words * 8 + scratch_bytes + window_bytes + 32;
    if (bytes > @as(u64, std.math.maxInt(usize))) return error.NoMemory;

    const raw = malloc(@intCast(bytes)) orelse return error.NoMemory;
    defer free(raw);
    const mem: [*]u8 = @ptrCast(raw);

    // One allocation, each region sixteen-byte aligned, `ent` `ep` `xp`
    // scratch window in that order; the `+32` above is the alignment slop.
    var at: usize = (@intFromPtr(mem) + 15) & ~@as(usize, 15);
    const ent: [*]u64 = @ptrFromInt(at);
    at += @intCast(ent_words * 8);
    at = (at + 15) & ~@as(usize, 15);
    const ep: [*]u32 = @ptrFromInt(at);
    at += @intCast(ep_words * 4);
    at = (at + 15) & ~@as(usize, 15);
    const xp: [*]u32 = @ptrFromInt(at);
    at += @intCast(xp_words * 4);
    // The walk's scratch region sits between `xp` and the window; the
    // validate-only walk never writes it, but the geometry matches the
    // pinned staging pass.
    at += @intCast(scratch_bytes);
    const window: [*]u8 = @ptrFromInt(at);
    const win: [*]const u8 = window + pad_before;

    @memset(window[0..pad_before], 0);
    @memset(window[@intCast(pad_before + n)..@intCast(pad_before + n + pad_after)], 0);
    @memcpy(window[@intCast(pad_before)..@intCast(pad_before + n)], doc[0..@intCast(n)]);

    var sc = S1Carry{ .esc_open = 0, .esc_ppar = 0, .im_carry = 0 };
    var prev_s: u64 = 0;
    var xcarry = [2]u64{ 0, 0 };
    var nxp: u64 = 0;
    var ascii_or: @Vector(32, u8) = @splat(0);

    var i: u64 = 0;
    while (i < nblk) : (i += 1) {
        const p = win + @as(usize, @intCast(i << 6));
        const v0 = @as(*align(1) const @Vector(32, u8), @ptrCast(p)).*;
        const v1 = @as(*align(1) const @Vector(32, u8), @ptrCast(p + 32)).*;
        ascii_or |= v0 | v1;

        var m: S1Masks = undefined;
        leanllvm_json_s1_masks(p, &sc, &m);

        const s = ~(m.quote | m.delim | m.in_string | m.ws);
        var e = m.quote | (m.delim & ~m.in_string);
        e |= s & ~((s << 1) | prev_s);
        prev_s = s >> 63;
        const lim64 = n - (i << 6);
        if (lim64 < 64) e &= (@as(u64, 1) << @intCast(lim64)) - 1;
        ent[@intCast(i)] = e;

        // A block with neither a control byte nor a backslash cannot add a
        // position, and the list's carries fall to zero on the same
        // condition; the call is then pure overhead.
        if ((m.backslash | m.ctl) != 0) {
            leanllvm_json_escape_list(
                m.backslash,
                m.ctl,
                m.in_string,
                i,
                xp,
                &nxp,
                &xcarry,
            );
        } else {
            xcarry[0] = 0;
            xcarry[1] = 0;
        }
    }

    ensureEntryTable();
    const k = leanllvm_json_entry_auto(ent, 0, nblk, ep, 0);

    // The inline classifier's OR of every loaded lane: an all-ASCII document
    // is a valid UTF-8 prefix by construction.
    const or_byte: u8 = @reduce(.Or, ascii_or);
    const ascii_doc = (or_byte & 0x80) == 0;

    if (!ascii_doc) {
        if (leanllvm_json_utf8(win, n, 0) != 0 or !utf8TailComplete(win, n)) {
            out.status = status_invalid;
            out.reason = reason_bad_utf8;
            out.offset = n;
            return null;
        }
    }

    // The stream's end is a byte, not an empty array: every slot the walk can
    // still read past the last entry names the document's zero padding.
    var s: u64 = 0;
    while (s < flat_sentinels) : (s += 1) ep[@intCast(k + s)] = @as(u32, @truncate(n));

    const lim = LoadsLimits{
        .max_input_bytes = max_input,
        .max_depth = max_depth,
        .max_tokens = max_tokens,
    };
    // 0xB7 and 0xBF are high bytes, so an all-ASCII document cannot hold one
    // and the document scan is not needed.
    const any_hi = !ascii_doc and hasNoncharByte(doc, n);

    var snk = S.init(doc, n);
    defer snk.deinit();

    var err: LoadsError = undefined;
    var refuse_reason: u64 = 0;
    var refuse_offset: u64 = 0;
    var sink_error: ?Fail = null;
    var r: c_int = undefined;
    // The empty list is the whole condition for the body work: when stage 1
    // added no position, no body holds a byte the expander treats specially.
    // It is built policy-free, so a document the noncharacter scan must see
    // takes the guarding walk.
    if (nxp == 0 and !any_hi) {
        r = walk(S, true, false, win, n, ep, xp, nxp, false, &lim, &snk, &refuse_reason, &refuse_offset, &sink_error, &err);
    } else if (any_hi) {
        r = walk(S, false, true, win, n, ep, xp, nxp, true, &lim, &snk, &refuse_reason, &refuse_offset, &sink_error, &err);
    } else {
        r = walk(S, false, false, win, n, ep, xp, nxp, false, &lim, &snk, &refuse_reason, &refuse_offset, &sink_error, &err);
    }

    if (r == walk_ok) {
        return try snk.finishValue();
    }
    if (r == walk_invalid) {
        out.status = status_invalid;
        out.reason = rejectOf(err.reason);
        out.offset = err.offset;
        return null;
    }
    if (r == walk_limit) {
        if (err.reason == reason_depth_exceeded) {
            out.status = status_depth_exceeded;
            out.offset = err.offset;
        } else {
            out.status = status_out_of_capacity;
            out.offset = err.offset;
        }
        return null;
    }
    if (r == walk_aborted) {
        if (refuse_reason != 0) {
            out.status = status_invalid;
            out.reason = refuse_reason;
            out.offset = refuse_offset;
        } else {
            out.status = status_out_of_capacity;
            out.offset = err.offset;
        }
        return null;
    }
    if (r == walk_failed) return sink_error orelse error.NoMemory;
    return error.NoMemory;
}

comptime {
    // The C headers' layouts are the ABI; a change here is a change at the
    // walk's boundary, not a local detail.
    if (@sizeOf(S1Carry) != 24) @compileError("s1_carry layout");
    if (@sizeOf(S1Masks) != 48) @compileError("s1_masks layout");
    if (@sizeOf(LoadsLimits) != 24) @compileError("loads_limits layout");
    if (@sizeOf(LoadsError) != 16) @compileError("loads_error layout");
    if (@offsetOf(LoadsError, "offset") != 8) @compileError("loads_error offset");
    if (@sizeOf(u32) != 4 or @sizeOf(u64) != 8) @compileError("record width");
}
